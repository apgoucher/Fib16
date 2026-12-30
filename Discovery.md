# How the search found Fib16

The decisive change took just **two instructions**. A machine that
evaluated the ordinary Rush stack was already capable of making a
Fibonacci stack. Changing how it wrote a packet and how it turned
around at the end of the refill brought that behaviour out.

Machine numbers below identify search records. The search named the
stack evaluator’s entry state A. In these names **C starts on blank
tape**. The [published table](README.md) exchanges A and C everywhere.
An instruction such as N0 means the action in state N on reading 0.

## What came from Beren

The search began with Beren’s [Rush16](https://discord.com/channels/960643023006490684/1587253080695509295/1587356142751973417)
and Sweep16. They share the representation of a stack by pairs of
bits and the operation on its last two entries. They differ in how
they clean up the tape after copying. This suggested checking the
tape at the end of each operation and leaving the intermediate
steps free.

The first search varied both tables, combined compatible routines and
used SAT to change several instructions together. One useful discovery
was that a scan across a pair of ones could alternate between two
states. It returned to the same state at each pair boundary, leaving
the two states free to take different actions on zero.

A search for a smaller evaluator fixed 14 instructions shared by the
two originals and three from the alternating scan. A depth-first search
filled seven more instructions by testing short pieces of tape. This
gave a **13-state evaluator with 24 defined instructions**. Fib16 still
has 22 of those instructions after renaming. The other two changed
when the return scan also began alternating between states.

## How a regular refill became Fibonacci

The search could rearrange the states used by successful execution
traces, transfer a useful set of edits to another table, and briefly
grow a machine to 17 states. An early result, 102464, already used a
Fibonacci refill with different initial labels. A later branch returned
to an ordinary Rush stack.

On this branch a repair search produced two 17-state tables with
identical rows M and Q. Merging those rows gave two 16-state machines,
166413 and 166414. A second search imported both, explored small edits
by depth-first search and combined the results into its entry 554.
At width $W$, that machine produced the labels

$$
4,5,\ldots,W-1,W-1,W-1.
$$

The last two entries cancel immediately. This is the ordinary Rush
calculation.

The SAT search reopened nine instructions in 554. It recovered two
machines that changed only the following entries.

| Instruction | 554 | 171537 | 171538 |
|---|---|---|---|
| N0 | `1LM` | `0LM` | `0LM` |
| P0 | `0RE` | `1LE` | `1RC` |

The refill now wrote `0011` in place of `0111`. The copy routine
could consume both initial zeros of a packet, leaving `11` as one
more Y. The right turn could start another copy pass. Each pass
appended $a$ copies of label $b$ and changed $(a,b)$ to $(b,a+b)$,
starting at $(3,6)$ after the prefix $2,3$. Appendix B of the
[paper](Paper/Fib16.pdf) explains why this works.

The solver had no Fibonacci target. It tested examples of stack
reduction, halting on a singleton, and refilling to exactly twice
the width. For each test refill it decoded the resulting labels and
required their evaluation to be zero. When a simulation failed, the
solver could rule out every completion agreeing on the instructions
responsible for that failure.

## Why 227683

The most likely reconstruction is that a change to I0, N1 and O0
found on 171538 was transferred to its sibling 171537. This gives
187959. The final SAT search reopened N0, N1, O0 and P0 in that table.

| Instruction | 187959 | 227683 |
|---|---|---|
| N0 | `0LM` | `1LN` |
| N1 | `0RM` | `0RM` |
| O0 | `0LP` | `0LL` |
| P0 | `1LE` | `0RB` |

This kept the Fibonacci calculation and made the refill slower.
For example, processing $n$ remaining marks in one shortening step
went from $6n+11$ to $6n+13$ transitions. The fixed turn at the end
of the refill went from 72 to 77 transitions.

All ten variants of this calculation initially failed the search’s
blank-start test. It looked for the launch at width 16. Replaying all
160 possible starts found 138 short halts and 12 cases of endless
drift. The remaining ten, **C on each table**, reached empty width 5
and then tried widths $10,20,40,\ldots$. Of the ten, 227683 runs
longest. It reaches empty width 5 in 399 steps and the first trial
in 1,196.

## How certain is the history?

The journals identify the search method and the resulting tables.
The earlier search also recorded explicit parent numbers. The later
parallel search reused donor slots and omitted the source tables of
transferred edits. Comparing the records and rerunning the solver
reproduces the steps above, including the two solutions from 554 in
order. Some earlier links, particularly the input traces for 102464
and the exact parents of transfers, remain uncertain. The
[Lean proof](Fib16/Main.lean) starts from the published table and
uses none of these historical inferences.
