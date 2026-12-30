import Fib16.Tape

/-! Literal export #227683 and timed paths in the two-stream semantics. -/
set_option autoImplicit false
namespace Fib16
open Rad Tape Hist

def machine (q : Fin 16) (b : Bool) : Act 16 :=
  match q.val with
  | 0 => if b then ⟨true, .R, some 5⟩ else ⟨true, .R, some 9⟩
  | 1 => if b then ⟨true, .L, some 10⟩ else ⟨true, .L, some 4⟩
  | 2 => if b then ⟨true, .L, some 2⟩ else ⟨false, .L, some 10⟩
  | 3 => if b then ⟨true, .R, some 5⟩ else ⟨true, .R, some 11⟩
  | 4 => if b then ⟨true, .L, some 7⟩ else ⟨true, .R, some 4⟩
  | 5 => if b then ⟨true, .R, some 0⟩ else ⟨false, .R, some 3⟩
  | 6 => if b then ⟨false, .L, some 10⟩ else ⟨true, .R, some 13⟩
  | 7 => if b then ⟨false, .R, some 5⟩ else ⟨false, .L, some 4⟩
  | 8 => if b then ⟨true, .L, some 12⟩ else ⟨true, .L, some 14⟩
  | 9 => if b then ⟨false, .R, some 0⟩ else ⟨true, .L, some 8⟩
  | 10 => if b then ⟨true, .L, some 1⟩ else ⟨true, .L, some 6⟩
  | 11 => if b then ⟨false, .L, some 2⟩ else ⟨false, .L, some 15⟩
  | 12 => if b then ⟨true, .L, some 8⟩ else ⟨false, .R, some 6⟩
  | 13 => if b then ⟨false, .R, some 12⟩ else ⟨true, .L, some 13⟩
  | 14 => if b then ⟨false, .R, none⟩ else ⟨false, .L, some 11⟩
  | _ => if b then ⟨false, .L, some 11⟩ else ⟨false, .R, some 1⟩

theorem transcription : Rad.compact machine =
    "1RJ1RF_1LE1LK_0LK1LC_1RL1RF_1RE1LH_0RD1RA_1RN0LK_0LE0RF_1LO1LM_1LI0RA_1LG1LB_0LP0LC_0RG1LI_1LN0RM_0LL0R-_0RB0LL" := by
  decide +kernel

/- Working names before swapping start state C with A for the export. -/
abbrev qA : Fin 16 := 2
abbrev qB : Fin 16 := 1
abbrev qC : Fin 16 := 0
abbrev qD : Fin 16 := 3
abbrev qE : Fin 16 := 4
abbrev qF : Fin 16 := 5
abbrev qG : Fin 16 := 6
abbrev qH : Fin 16 := 7
abbrev qI : Fin 16 := 8
abbrev qJ : Fin 16 := 9
abbrev qK : Fin 16 := 10
abbrev qL : Fin 16 := 11
abbrev qM : Fin 16 := 12
abbrev qN : Fin 16 := 13
abbrev qO : Fin 16 := 14
abbrev qP : Fin 16 := 15

def cfgW (u : List Bool) := atL qP (std.left u (U.L blank)) blank
def stage (W : Nat) (xs : List Nat) := cfgW (word W xs)
def packets : Nat → Side
  | 0 => blank
  | j+1 => O (O (I (I (packets j))))
def setup (n j : Nat) := atR qA blank (O (ones n (O (O (packets j)))))
def passCfg (W a b : Nat) (xs : List Nat) :=
  atR qA (std.left (bars (b-a-1) ++ true :: word a xs) (U.L blank))
    (V.R (V.R (packets (W-b))))

variable {n : Nat}
def BPath (M : Table n) (c : Cfg n) (lo hi : Nat) (d : Cfg n) : Prop :=
  ∃ t, lo ≤ t ∧ t ≤ hi ∧ run M t c = d

namespace BPath
variable {M : Table n} {c d e : Cfg n} {l h l' h' t : Nat}

theorem refl (M : Table n) (c : Cfg n) : BPath M c 0 0 c := ⟨0,by omega,by omega,rfl⟩
theorem exact (a : run M t c = d) : BPath M c t t d := ⟨t,by omega,by omega,a⟩
theorem path (a : BPath M c l h d) : Path M c l d :=
  let ⟨u,hu,_,eq⟩ := a
  ⟨u,hu,eq⟩
theorem trans (a : BPath M c l h d) (b : BPath M d l' h' e) :
    BPath M c (l+l') (h+h') e := by
  obtain ⟨u,lu,hu,r⟩ := a
  obtain ⟨v,lv,hv,s⟩ := b
  exact ⟨u+v,Nat.add_le_add lu lv,Nat.add_le_add hu hv,by rw [run_add,r,s]⟩
theorem weaken (a : BPath M c l h d) (lo : l' ≤ l) (hi : h ≤ h') :
    BPath M c l' h' d :=
  let ⟨u,lu,hu,eq⟩ := a
  ⟨u,Nat.le_trans lo lu,Nat.le_trans hu hi,eq⟩

end BPath
end Fib16
