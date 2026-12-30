import Fib16.ShortData
import Fib16.Windows

/-!
# Mixed-width short rows

The certificate checked in ShortData uses only constant-size integers.
This file proves that its successful checks apply to the actual operation
at every width 5 * 2^k with k ≥ 6.
-/

namespace Fib16.Short
open Laver

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {D j d m a b x r n y z : Nat} {t s : Store} {v : List Nat}

theorem val_code (hj : j ≤ 5) (hr : r < 64) :
    val D (code j r) = if j = 5 ∧ r = 0 then 0 else j*D-r := by
  have eq : 5 - code j r / 64 = j := by unfold code; omega
  have mod : code j r % 64 = r := by unfold code; omega
  have iff : code j r = 0 ↔ j = 5 ∧ r = 0 := by unfold code; omega
  unfold val
  simp only [eq, mod, iff]

theorem val_code_pos (hj : j ≤ 5) (hr : r < 64) (hp : 0 < r) :
    val D (code j r) = j*D-r := by
  rw [val_code hj hr, ite_eq_right (by omega)]

theorem val_code_mod (hD : 64 ≤ D) (h5 : j ≤ 5) (hr : r < 64) :
    val D (code j r) = (j*D-r) % (5*D) := by
  rw [val_code h5 hr]
  split
  · obtain ⟨rfl, rfl⟩ := ‹j = 5 ∧ r = 0›
    simp
  · apply (Nat.mod_eq_of_lt _).symm
    by_cases h : j = 5
    · subst j; omega
    · have := Nat.mul_le_mul_right D (show j ≤ 4 by omega)
      omega

/-- A certified finite segment of a row, followed by a zero. -/
def Segment (D u : Nat) : Nat → List Nat → Prop
  | k, [] => op (5*D) u k = 0
  | k, w::ws => op (5*D) u k = val D w ∧ Segment D u (k+1) ws

theorem Segment.last {u k : Nat} (h : Segment D u k v) :
    op (5*D) u (k+v.length) = 0 := by
  induction v generalizing k with
  | nil => exact h
  | cons w ws ih =>
    rw [Segment] at h
    rw [List.length_cons, show k + (ws.length+1) = k+1+ws.length by omega]
    exact ih h.2

theorem Segment.index {u k : Nat} (h : Segment D u k v) {i : Nat} (hi : i < v.length) :
    op (5*D) u (k+i) = val D (v[i]?.getD 320) := by
  induction v generalizing i k with
  | nil => simp at hi
  | cons w ws ih =>
    rw [Segment] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      simp only [List.length_cons] at hi
      rw [show k + (i+1) = k+1+i by omega]
      exact ih h.2 (i := i) (by omega)

def Sound (D : Nat) (t : Store) : Prop :=
  ∀ c, 0 < (t c).length →
    val D c < 5*D ∧ Segment D (val D c) 0 (t c)

theorem Sound.empty : Sound D (fun _ => []) := by
  intro _ h
  simp at h

theorem Sound.add (ht : Sound D t) (hx : val D x < 5*D)
    (hv : Segment D (val D x) 0 v) : Sound D (store t x v) := by
  intro c
  unfold store
  split
  · subst c; exact fun _ => ⟨hx, hv⟩
  · exact ht c

theorem Sound.read (ht : Sound D t) (hv : rd t x y n < 320) (z : Nat) :
    op (5*D) (val D x) (y+n*z) = val D (rd t x y n) := by
  simp only [rd] at hv ⊢
  split at hv
  · rename_i e
    rw [ite_eq_left e]
    obtain ⟨lt, cert⟩ := ht x e.1
    have hz : op (5*D) (val D x) (t x).length = 0 := by simpa using cert.last
    have heq : (y+n*z) % (t x).length = y % (t x).length := by
      rw [Nat.add_mod, Nat.mul_mod, e.2]
      simp
    rw [← reduce lt hz, heq]
    simpa using cert.index (Nat.mod_lt y e.1)
  · omega

/-- A single block uses a fixed representative d for D, and only
the endpoint windows of earlier or equal blocks. -/
structure Rules (D j d m a b : Nat) : Prop where
  size : 64 ≤ D
  pos : 1 ≤ j
  top : j ≤ 5
  small : 64 ≤ d
  congr : ∃ z, D = d + m*z
  ends : ∀ i, j ≤ i → i ≤ 4 → ∀ s, s ≤ 47 →
    op (5*D) (i*D) (j*D-s) = val D (code (answer j a b i) s)

theorem Rules.congr_col (hs : Rules D j d m a b) (hr : r ≤ 48) :
    ∃ z, j*D-r = j*d-r + j*m*z := by
  obtain ⟨z, hz⟩ := hs.congr
  have : 64 ≤ j*d := Nat.le_trans hs.small (by simpa using Nat.mul_le_mul_right d hs.pos)
  refine ⟨z, ?_⟩
  rw [hz, Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem Rules.step (hs : Rules D j d m a b) (ht : Sound D t) (hr : r ≤ 48)
    (hp : 1 ≤ r) (hx : 0 < x) (hlt : x < 320)
    (hnext : next t j d m a b r x < 320) :
    op (5*D) (val D x) (j*D-r+1) = val D (next t j d m a b r x) := by
  have hD : 64 ≤ j*D := Nat.le_trans hs.size (by simpa using Nat.mul_le_mul_right D hs.pos)
  unfold next at hnext ⊢
  by_cases hx0 : x % 64 = 0
  · simp only [hx0, ite_true] at hnext ⊢
    split at hnext
    · rename_i f
      rw [ite_eq_left f, val, ite_eq_right (by omega), hx0, Nat.sub_zero]
      rw [show j*D-r+1 = j*D-(r-1) by omega]
      exact hs.ends _ f.1 f.2 _ (by omega)
    · omega
  · rw [ite_eq_right hx0] at hnext ⊢
    obtain ⟨z, hz⟩ := hs.congr_col hr
    have : 64 ≤ j*d := Nat.le_trans hs.small (by simpa using Nat.mul_le_mul_right d hs.pos)
    rw [show j*D-r+1 = j*d+1-r+j*m*z by omega]
    exact ht.read hnext z

theorem climb_lt {f : Nat → Nat} (h : climb f n x = some v) : x < 320 := by
  cases n <;> rw [climb] at h <;> split at h
  · omega
  · contradiction
  · omega
  · split at h <;> first | assumption | contradiction

theorem Rules.tail (hs : Rules D j d m a b) (ht : Sound D t) (hr : r ≤ 48)
    (hp : 1 ≤ r) (h : climb (next t j d m a b r) n x = some v)
    (hy : op (5*D) (j*D-r) y = val D x) : Segment D (j*D-r) y v := by
  have h5 := Nat.mul_le_mul_right D hs.top
  have hD := hs.size
  induction n generalizing x y v with
  | zero =>
    rw [climb] at h
    split at h
    · subst x; cases h; exact hy
    · contradiction
  | succ n ih =>
    rw [climb] at h
    split at h
    · subst x; cases h; exact hy
    split at h
    · obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [Segment]
      refine ⟨hy, ih hw ?_⟩
      rw [op_step (by omega : j*D-r < 5*D), hy]
      exact hs.step ht hr hp (by omega) (by omega) (climb_lt hw)
    · contradiction

theorem Rules.built (hs : Rules D j d m a b) (ht : Sound D t) (hn : n ≤ 48)
    (hv : build t j d m a b n = some s) : Sound D s := by
  induction n generalizing s with
  | zero =>
    rw [build] at hv
    cases hv; exact ht
  | succ n ih =>
    rw [build] at hv
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hv
    obtain ⟨u, hu, ws, hw, rfl⟩ := hv
    have hlt := Nat.mul_le_mul_right D hs.top
    have hlo : 64 ≤ j*D := Nat.le_trans hs.size (by simpa using Nat.mul_le_mul_right D hs.pos)
    have hu' := ih (by omega) hu
    apply hu'.add
    · rw [val_code_pos hs.top (by omega) (by omega)]; omega
    rw [val_code_pos hs.top (by omega) (by omega), Segment]
    refine ⟨op_col_zero _ _, hs.tail hu' hn (by omega) hw ?_⟩
    rw [op_one (by omega : j*D-(n+1) < 5*D),
        show code j (n+1)-1 = code j n by unfold code; omega,
        val_code_mod hs.size hs.top (by omega)]
    rw [show j*D-(n+1)+1 = j*D-n by omega]

/-- Representatives for the two residue classes of D. -/
theorem representatives {k : Nat} (hk : D = 2^k) (hk6 : 6 ≤ k) :
    ∃ d, (d = 64 ∨ d = 128) ∧ ∃ z, D = d + 192*z := by
  subst D
  induction hk6 with
  | refl => exact ⟨64, Or.inl rfl, 0, rfl⟩
  | @step k _ ih =>
    obtain ⟨d, h, z, hz⟩ := ih
    rw [Nat.pow_succ]
    rcases h with rfl|rfl
    · exact ⟨128, Or.inr rfl, 2*z, by omega⟩
    · exact ⟨64, Or.inl rfl, 2*z+1, by omega⟩

theorem upperFour {k : Nat} (hk : D = 2^k) (hD : 64 ≤ D)
    (hj : 1 ≤ j) (hr : r ≤ 47) :
    op (5*D) (4*D) (j*D-r) = val D (code 5 r) := by
  have eq : j*D-r = D-r + D*(j-1) := by
    rw [Nat.mul_comm D, Nat.sub_mul, Nat.one_mul]
    have lo := Nat.mul_le_mul_right D hj
    omega
  rw [endFour hk, eq, Nat.add_mul_mod_self_left, val_code (by decide) (by omega)]
  by_cases hz : r = 0
  · subst r; simp
  · rw [Nat.mod_eq_of_lt (by omega : D-r < D), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

theorem upperThree {k : Nat} (hk : D = 2^k) (hD : 64 ≤ D)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (hr : r ≤ 47) :
    op (5*D) (3*D) (j*D-r) = val D (code (if j%2=0 then 5 else 4) r) := by
  rw [endThree hk]
  by_cases he : j = 2
  · subst j
    rw [ite_eq_left (by decide : 2%2=0), val_code (by decide) (by omega)]
    by_cases hz : r = 0
    · subst r; simp
    · rw [Nat.mod_eq_of_lt (by omega : 2*D-r < 2*D), ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  have eq : (j*D-r)%(2*D) = D-r := by
    rcases (by omega : j = 1 ∨ j = 3) with rfl|rfl
    · rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    · rw [show 3*D-r = D-r+2*D by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [eq, ite_eq_right (by omega : j%2≠0), val_code (by decide) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem Sound.square (ht : Sound D t) (hj : j ≤ 5)
    (hr : ∃ z, j*D-25 = j*d-25 + j*m*z) (h : selfTest t j d m = true) :
    op (5*D) (j*D-25) (j*D-25) = 5*D-8 := by
  obtain ⟨z, hz⟩ := hr
  simp only [selfTest, beq_iff_eq] at h
  have e := ht.read (by rw [h]; decide : rd t (code j 25) (j*d-25) (j*m) < 320) z
  rw [← hz, h, val_code_pos hj (by decide) (by decide)] at e
  exact e


private theorem Sound.useRead (ht : Sound D t) {w : Nat}
    (h : rd t x y n = w) (hw : w < 320) (z : Nat) :
    op (5*D) (val D x) (y+n*z) = val D w := by
  rw [← h]
  exact ht.read (by omega) z

private theorem Sound.lastSteps (ht : Sound D t) (h : tiny t = true)
    (hz : ∃ z, D = 64 + 64*z) (hj : 1 ≤ j) (h5 : j ≤ 5)
    (eq : op (5*D) (j*D-25) (j*D-25) = 5*D-8) :
    op (5*D) (op (5*D) (op (5*D) (j*D-26) 6) 3) 2 = 0 := by
  obtain ⟨n, hD⟩ := hz
  have dlo : D ≤ j*D := by simpa using Nat.mul_le_mul_right D hj
  have dhi := Nat.mul_le_mul_right D h5
  have col : ∃ z, j*D-25 = 7+8*z := by
    have hw : 8 ∣ D := ⟨8+8*n, by omega⟩
    have : 8 ∣ j*D := Nat.dvd_trans hw (Nat.dvd_mul_left _ _)
    exact ⟨(j*D-32)/8, by omega⟩
  obtain ⟨u, hu⟩ := col
  simp only [tiny, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨e,f⟩,g⟩,i⟩ := h
  have c8 : op (5*D) (5*D-8) (j*D-25) = 5*D-1 := by
    rw [hu]; exact ht.useRead e (by decide) u
  have c3 : op (5*D) (5*D-8) 3 = 5*D-5 := ht.useRead f (by decide) 0
  have c1 : op (5*D) (5*D-1) (j*D-25) = 0 := by
    simpa using (show op (5*D) (5*D-1) (0+1*(j*D-25)) = 0 from
      ht.useRead g (by decide) (j*D-25))
  have c2 : op (5*D) (5*D-5) 2 = 0 := ht.useRead i (by decide) 0
  have hl : j*D-26 < 5*D := by omega
  have inc : j*D-26+1 = j*D-25 := by omega
  have step : op (5*D) (j*D-26) 2 = 5*D-8 := by
    rw [op_step hl 1, op_one hl, inc, Nat.mod_eq_of_lt (by omega), eq]
  have reset : op (5*D) (j*D-26) 4 = 0 := by
    rw [op_step hl 3, op_step hl 2, step, inc, c8, c1]
  rw [restart hl reset 2, step, c3, c2]

private theorem rulesUpper {k : Nat} (hk : D = 2^k)
    (hz : ∃ z, D = 64 + 64*z) (hj : 2 ≤ j) (hj' : j ≤ 5)
    (hw : j = 2 → Win D 2 2 5) : Rules D j 64 64 0 0 := by
  have hd : 64 ≤ D := by obtain ⟨_, he⟩ := hz; omega
  refine ⟨hd, by omega, hj', by decide, hz, ?_⟩
  intro i hi hi' r hr
  rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl
  · have : j = 2 := by omega
    subst j
    rw [show answer 2 0 0 2 = 5 by rfl, val_code_mod hd (by decide) (by omega)]
    exact hw rfl r hr
  · exact upperThree hk hd (by omega) hi hr
  · exact upperFour hk hd (by omega) hr

private theorem rulesLower {k : Nat} (hk : D = 2^k)
    (hd : 64 ≤ d) (hz : ∃ z, D = d + 192*z)
    (ha : a ≤ 5) (hb : b ≤ 5) (wa : Win D 1 1 a) (wb : Win D 2 1 b) :
    Rules D 1 d 192 a b := by
  have hD : 64 ≤ D := by obtain ⟨_, he⟩ := hz; omega
  refine ⟨hD, by decide, by decide, hd, hz, ?_⟩
  intro i hi hi' r hr
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl|rfl|rfl|rfl
  · rw [show answer 1 a b 1 = a by rfl, val_code_mod hD ha (by omega)]
    exact wa r hr
  · rw [show answer 1 a b 2 = b by rfl, val_code_mod hD hb (by omega)]
    exact wb r hr
  · exact upperThree hk hD (by omega) hi hr
  · exact upperFour hk hD (by omega) hr

private theorem Sound.inc (ht : Sound D t) (hj : j ≤ 5)
    (h : incTest t j = true) : Inc D j := by
  intro r hp hr
  rw [incTest, List.all_eq_true] at h
  have he := h (r-1) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, show r-1+1=r by omega] at he
  have e := ht.useRead he (by decide) 0
  rw [val_code_pos hj (by omega) hp] at e
  exact e

private theorem Sound.jump (ht : Sound D t)
    (hd : d = 64 ∨ d = 128) (hz : ∃ z, D = d + 192*z)
    (h : jumpTest t = true) : S D := by
  intro j hj
  simp only [jumpTest, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨z, he⟩ := hz
  have h33 (u : Nat) : op (5*D) (3*D-48) (33+96*u) = 4*D-47 :=
    ht.useRead h.1 (by decide) u
  have h65 (u : Nat) : op (5*D) (3*D-48) (65+96*u) = 5*D-47 :=
    ht.useRead h.2 (by decide) u
  rcases hj with rfl|rfl <;> rcases hd with rfl|rfl
  · refine ⟨5, by decide, ?_⟩
    rw [show 1*D+1=65+96*(2*z) by omega, h65]
  · refine ⟨4, by decide, ?_⟩
    rw [show 1*D+1=33+96*(2*z+1) by omega, h33]
  · refine ⟨4, by decide, ?_⟩
    rw [show 2*D+1=33+96*(4*z+1) by omega, h33]
  · refine ⟨5, by decide, ?_⟩
    rw [show 2*D+1=65+96*(4*z+2) by omega, h65]

private theorem lowerSquare (ht : Sound D t) (ha : a = 2 ∨ a = 4 ∨ a = 5)
    (hb : b = 4 ∨ b = 5) (hd : d = 64 ∨ d = 128)
    (hs : Rules D 1 d 192 a b) (h : lowAll t = true) :
    op (5*D) (1*D-25) (1*D-25) = 5*D-8 := by
  simp only [lowAll, List.all_eq_true] at h
  have low := h d (by simp [hd]) a (by simp [ha]) b (by simp [hb])
  rw [lower, Option.any_eq_true] at low
  obtain ⟨s, hv, hc⟩ := low
  exact (hs.built ht (by decide) hv).square hs.top (hs.congr_col (by decide : 25 ≤ 48)) hc

private theorem oneOfFive {h : Nat} (hD : 64 ≤ D) (lt : h < 5*D)
    (res : h % D = D-26) : ∃ j, 1 ≤ j ∧ j ≤ 5 ∧ h = j*D-26 := by
  have qlt : h / D < 5 := (Nat.div_lt_iff_lt_mul (by omega)).mpr lt
  refine ⟨h/D+1, Nat.succ_pos _, qlt, ?_⟩
  have he := Nat.mod_add_div h D
  rw [res, Nat.mul_comm D] at he
  rw [Nat.succ_mul]
  omega

/-- Every lift of the projected accumulator D−26 vanishes on 6,3,2. -/
theorem vanish {D k h : Nat} (hk : D = 2^k) (hk6 : 6 ≤ k) (lt : h < 5*D)
    (res : h % D = D-26) :
    op (5*D) (op (5*D) (op (5*D) h 6) 3) 2 = 0 := by
  obtain ⟨d, hd, hz⟩ := representatives hk hk6
  have h64 : ∃ z, D = 64 + 64*z := by
    obtain ⟨z, he⟩ := hz
    rcases hd with rfl|rfl
    · exact ⟨3*z, by omega⟩
    · exact ⟨3*z+1, by omega⟩
  have hD : 64 ≤ D := by obtain ⟨_, he⟩ := h64; omega
  have hcheck := checked
  simp only [checks, Option.any_eq_true, Bool.and_eq_true] at hcheck
  obtain ⟨t5, b5, t4, b4, t3, b3, ⟨⟨c5,c4⟩,cj⟩, t2, b2,
    ⟨⟨⟨⟨⟨c2,ct⟩,u5⟩,u4⟩,u3⟩,u2⟩,cl⟩ := hcheck
  have r5 := rulesUpper (j:=5) hk h64 (by decide) (by decide) (by intro; contradiction)
  have r4 := rulesUpper (j:=4) hk h64 (by decide) (by decide) (by intro; contradiction)
  have r3 := rulesUpper (j:=3) hk h64 (by decide) (by decide) (by intro; contradiction)
  have s5 : Sound D t5 := r5.built Sound.empty (n:=48) (by decide) b5
  have s4 : Sound D t4 := r4.built s5 (n:=48) (by decide) b4
  have s3 : Sound D t3 := r3.built s4 (n:=48) (by decide) b3
  have jmp := s3.jump hd hz cj
  have i4 := s3.inc (by decide : 4 ≤ 5) c4
  have i5 := s3.inc (by decide : 5 ≤ 5) c5
  obtain ⟨w22, b, hb, wb⟩ := twoWindow hk hk6 jmp i4 i5
  have r2 := rulesUpper (j:=2) hk h64 (by decide) (by decide) (fun _ => w22)
  have s2 : Sound D t2 := r2.built s3 (n:=48) (by decide) b2
  obtain ⟨a, ha, wa⟩ := oneWindow hk hk6 jmp (s2.inc (by decide : 2 ≤ 5) c2) i4 i5
  have r1 := rulesLower hk (by omega) hz (by omega) (by omega) wa wb
  obtain ⟨j,hj,hj',rfl⟩ := oneOfFive hD lt res
  apply s2.lastSteps ct h64 hj hj'
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl|rfl|rfl|rfl|rfl
  · exact lowerSquare s2 ha hb hd r1 cl
  · exact s2.square r2.top (r2.congr_col (by decide : 25 ≤ 48)) u2
  · exact s2.square r3.top (r3.congr_col (by decide : 25 ≤ 48)) u3
  · exact s2.square r4.top (r4.congr_col (by decide : 25 ≤ 48)) u4
  · exact s2.square r5.top (r5.congr_col (by decide : 25 ≤ 48)) u5

#print axioms vanish

end Fib16.Short
