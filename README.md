# Fib16 · A 16-state Fibonacci Turing machine

We exhibit a 16-state 2-symbol Turing machine that, starting in State A
on an all-zero tape, first halts after $T$ steps with

$$
\boxed{q^{\circ 3}(16) < T < q^{\circ 3}(17)}
$$

**The only assumption is that $q^{\circ 3}(17)$ exists.** The proof also
establishes that $q^{\circ 3}(16)$ exists, so the same assumption gives
$BB(16)>q^{\circ 3}(16)$.

The transition table is given below:

```text
1RJ1RF_1LE1LK_0LK1LC_1RL1RF_1RE1LH_0RD1RA_1RN0LK_0LE0RF_1LO1LM_1LI0RA_1LG1LB_0LP0LC_0RG1LI_1LN0RM_0LL0R-_0RB0LL
```

The rows are A through P. Each row gives the actions on 0 and 1, in that
order. For example, `1RJ` writes 1, moves right and enters J. The dash
in `0R-` means halt. The final transition counts as a step. The early
behaviour can be viewed [here](https://bbchallenge.org/1RJ1RF_1LE1LK_0LK1LC_1RL1RF_1RE1LH_0RD1RA_1RN0LK_0LE0RF_1LO1LM_1LI0RA_1LG1LB_0LP0LC_0RG1LI_1LN0RM_0LL0R-_0RB0LL)
on the bbchallenge simulator.

**Beren’s [Rush16](https://discord.com/channels/960643023006490684/1587253080695509295/1587356142751973417)
inspired this machine.** Both machines encode a stack using pairs of
bits, reduce the stack, and double the width when it empties. Rush16
refills with a repeating pattern. Fib16 uses Fibonacci run lengths. The
same copying routine that evaluates the stack also builds those runs.

Here $q(b)$ is the least positive order $s$ at which row 1 of the
classical Laver table of size $2^s$ has period at least $2^b$.
The superscript means iteration, so $q^{\circ 3}(17)=q(q(q(17)))$.

The Lean proof and writeup were by GPT-6.3 Astra.

[Read the paper (PDF)](Paper/Fib16.pdf) · [LaTeX source](Paper/Fib16.tex) · [Lean theorem](Fib16/Main.lean) · [Transition table](Fib16/Machine.lean) · [How to verify](#how-to-verify)

## The first refills

Read the tape **left to right** in pairs of cells, with `X = 01` and
`Y = 11`. Read `Y^3 X^7` as three copies of `Y`
followed by seven copies of `X`. Double spaces separate blocks.
These are the words ready for evaluation, immediately after the
machine trims one final `Y`. Append a `Y` to each line to see the tape
at the end of the refill, before that trim.

```text
Width   Tape
   10   Y X  Y X  Y^3 X^3  Y^3 X^7
   20   Y X  Y X  Y^3 X^3  Y^3 X^6  Y^6 X^10  Y^4
   40   Y X  Y X  Y^3 X^3  Y^3 X^6  Y^6 X^9  Y^9 X^15  Y^15 X^25
   80   Y X  Y X  Y^3 X^3  Y^3 X^6  Y^6 X^9  Y^9 X^15  Y^15 X^24  Y^24 X^40  Y^16
  160   Y X  Y X  Y^3 X^3  Y^3 X^6  Y^6 X^9  Y^9 X^15  Y^15 X^24  Y^24 X^39  Y^39 X^64  Y^57
  320   Y X  Y X  Y^3 X^3  Y^3 X^6  Y^6 X^9  Y^9 X^15  Y^15 X^24  Y^24 X^39  Y^39 X^63  Y^63 X^102  Y^102 X^166  Y^52
```

To see the Fibonacci rule, start with `Y X  Y X`. The regular blocks use
consecutive terms of $3,3,6,9,15,24,39,63,102,165,\ldots$.

```text
Y^3 X^3  Y^3 X^6  Y^6 X^9  Y^9 X^15  Y^15 X^24  Y^24 X^39  Y^39 X^63  ...
```

At width $W$ there is room for exactly $W-2$ copies of `Y`, including
the first two. Take as many whole blocks as fit, add **one extra `X`**
to the last block, then fill the remaining space with `Y`s.
For instance, at width 20 the first three blocks fit. The extra `X`
turns `Y^6 X^9` into `Y^6 X^10`, and four `Y`s remain.

[Lean checks all six words](Fib16/Examples.lean) against the
[refill rule](Fib16/Seed.lean). From blank, the machine reaches six
consecutive ones at step 399. It finishes the first refill at step 1,193
and starts evaluating the width-10 word at step 1,196.

## What the machine does with a word

Each `X` stands for a number, **one plus the number of `Y`s to its left**.
The rightmost `X` is the top of the stack. For example, the first trial is

```text
Tape      Y X  Y X  Y^3 X^3  Y^3 X^7
Labels      2    3    6 6 6    9 9 9 9 9 9 9
```

The machine repeatedly takes the two rightmost labels $a,b$ in that
order and replaces them by $a$ copies of $b+1$. If $b+1=W$, it erases
the pair instead. At width 10 the first four reductions remove all
seven 9s and one 6. The stack is now `2 3 6 6`. The next reduction
replaces the last two 6s with six 7s.

Every trial eventually reaches one of two outcomes.

* **Empty stack.** Only `Y`s remain. The machine uses the surviving
  $2(W-2)$ marks to build the next word at twice the width.
* **One label.** The machine detects the single remaining `X` and halts.

The proof counts all of these moves, including the startup, refills
and unsuccessful trials.

## Why Laver tables enter the proof

Read the labels from right to left. Start with zero and multiply by
each label in turn, using the row rule

$$
a\star(b+1)=(a\star b)\star(a+1),\qquad a\star0=0,\qquad 0\star b=b\bmod W.
$$

This gives a reason for the copying rule. Starting from zero, multiplying
by $b+1$ exactly $a$ times gives $b\star a$. That is also the product
of the two labels the machine removed. Each reduction therefore preserves
the answer. Zero means retry, and a nonzero answer is the surviving label.

At width $W=5\cdot2^k$, reducing the answer modulo $2^k$ gives the
same calculation in the ordinary Laver table of order $k$. A large
part of the Fibonacci word can then be discarded. In the range needed
for the proof, from $k=7$ onwards, the projected calculation uses just
these labels, in evaluation order.

```text
15 15 15 15 15   9 9 9 9 9 9   6 6 6   3 2
```

A nonzero projection guarantees success. A zero projection can hide a
nonzero multiple of $2^k$. To exclude an early halt, the proof checks
all five possibilities for the intermediate value just before the last
three labels. A separate estimate bounds the number of individual
Turing machine steps.

## Reading the paper

The [paper](Paper/Fib16.pdf) follows the first trial from the bits on
the tape to the table calculation. Sections 1–7 give the main argument.
Appendices A and B trace the tape sweeps, F checks the five possible
values, and H bounds the running time. The tape appendices exchange
the names A and C. The program on the first page starts in A.

The PDF is included. To rebuild it from the [LaTeX source](Paper/Fib16.tex)
with a full TeX Live installation, run `cd Paper && latexmk -pdf Fib16.tex`
from the repository root. The Lean build is independent of LaTeX.

## How to verify

The only dependency is **Lean 4.37.1** with its bundled standard
library and Lake. The [toolchain file](lean-toolchain) pins the version.
With that toolchain installed, run these commands at the repository root.

```sh
lake build
lake env leanchecker --fresh -v Fib16
```

The first command checks the proofs from source. The second replays all
declarations in a fresh kernel environment. On a POSIX system `./verify`
runs both. The printed axiom lists for the main results contain only
`propext`, `Classical.choice` and `Quot.sound`.

The [main theorem](Fib16/Main.lean) uses `Third n s` to say that
$q(q(q(n)))$ exists and equals $s$. The predicate `Rad.First` requires
a halt at step `t` and a live machine at every earlier step.

```lean
theorem fromThird {s : Nat} (upperHit : Third 17 s) :
    ∃ l t, Third 16 l ∧ Rad.First machine (Rad.start (by decide)) t ∧ l < t ∧ t < s
```

The optional command `lake env lean --run Checks.lean` compares the
transition string and six refill words on this page with the Lean
definitions. It also regenerates the six mixed-width tables and the
ordinary table of order nine, then checks the 4,022 short-row entries.
The proofs do not depend on this command.

On Linux with Bubblewrap installed, `lake check` runs a sandboxed
build and checks the exported proof and its axioms. The bundled
`lake comparator` can also compare named theorems against a separate
challenge supplied by a verifier. See `lake help comparator` for its
configuration.

## Discovery

The machine was discovered by a multi-strategy search seeded from Beren's
Rush16 and Sweep16 machines. This made heavy use of Armin Biere's
[CaDiCaL](https://github.com/arminbiere/cadical) and its IPASIR-UP
functionality for custom propagators.

The [search history](Discovery.md) traces the Fibonacci refill to a
two-instruction change in a machine that still ran the ordinary Rush
trial. Testing every possible start state then revealed the sequence
of widths $10,20,40,\ldots$ from a blank tape.

## Credits

Fib16 takes its two-bit stack representation and the idea of doubling
the width after each failed trial from Beren’s Rush16. The
proof draws on the work of Beren and AstraMath on finite row actions,
binary digits and growth estimates. See the [tape model](Fib16/Tape.lean),
[digit argument](Fib16/Tables/Digits.lean) and [four self-powers](Fib16/Tables/Powers.lean).

The [finite-table definitions](Fib16/FiniteTable.lean) and
[canonical construction](Fib16/Canonical.lean) draw on hzyhhzy’s
*Laver Table Results*.
The [bridge proof](Fib16/Tables/Basic.lean) identifies the machine’s row
operation at width $2^s$ with the canonical Laver table of order $s$.
The [congruence proof](Fib16/Tables/Congruence.lean) uses Randall
Dougherty and Thomas Jech’s *Finite left-distributive algebras and
embedding algebras*, §3. The [growth estimate](Fib16/Tables/Growth.lean)
uses Dougherty’s *Critical Points in an Algebra of Elementary Embeddings,
II*, Lemma 7.1.

## Licence

Fib16’s original code and documentation are available under the [MIT licence](LICENSE).
