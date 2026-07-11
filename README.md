# A machine-checked verification of the core of the OpenAI proof of the Cycle Double Cover Conjecture

On 2026-07-10, OpenAI announced a proof of the Cycle Double Cover Conjecture (CDC), stating
that the mathematics is due to its GPT-5.6 Sol Ultra system
([proof PDF](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_proof.pdf),
[prompt PDF](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_prompt.pdf)).

This repository contains two **independent verification artifacts for the proof's novel
content**, both produced within twenty-four hours of the announcement, plus a short note
describing them:

1. **A Lean 4 / Mathlib formalization** ([`lean/CDCCore.lean`](lean/CDCCore.lean)) of the
   entire novel reduction — the construction of the two-element label sets and the
   solvability of the consistency system (the paper's Lemma 2.2) — machine-checked down to
   the Lean kernel. The two finite combinatorial lemmas at the heart of the argument (the
   vertex parity identity and the local covering count) are discharged by kernel-level
   `decide`: truth-table evaluations with no tactic layer to trust. All seven theorems
   report axioms `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no custom
   axioms, no `native_decide`.
2. **An executable exact-arithmetic implementation** ([`python/cdc_stress.py`](python/cdc_stress.py))
   of the construction, verified end-to-end on the canonical hard instances — the Petersen
   graph, the flower snarks J5 and J7, the first Blanusa snark, parallel-edge multigraphs,
   and random cubic bridgeless graphs — producing **verified cycle double covers in 270 of
   270 runs** (exact F2 arithmetic throughout; deterministic seed).

The note ([`paper/paper.pdf`](paper/paper.pdf)) states precisely what is and is not
established.

## Scope (read this before quoting)

**Verified here:** the announced proof's novel content — that any nowhere-zero F2^3
vertex-flow on a loopless cubic multigraph can be turned into an edge-consistent assignment
of two-element subsets of F2^3 in which every element appears zero or twice at each vertex
(hence: even-subgraph classes covering every edge exactly twice).

**Not formalized here (classical inputs, consumed as named hypotheses, exactly as the
OpenAI paper cites them):**
- the reduction of CDC to loopless cubic multigraphs (Jaeger's survey, Prop. 4);
- the 8-flow theorem (Kilpatrick 1975; Jaeger 1976);
- the decomposition of a degree-0/2 edge set into edge-disjoint cycles.

All three are classical and long-published. Conditional on them, CDC is a theorem.

## Reproducing the Lean check

The file is self-contained against Mathlib (pinned toolchain `leanprover/lean4:v4.30.0`,
Mathlib `v4.30.0`, manifest rev `c5ea00351c28e24afc9f0f84379aa41082b1188f`). The `lean/`
directory is a minimal Lake project:

```
cd lean
lake exe cache get     # fetch Mathlib build cache (recommended)
lake build             # builds CDCCore; the two decide lemmas take ~10-60 s of kernel time
```

Then check the axioms of the main theorems:

```
lake env lean check_axioms.lean
```

Expected output: every `CDCCore.*` theorem depends on `propext, Classical.choice,
Quot.sound` only.

## Reproducing the computational battery

Python 3 (standard library only):

```
cd python
python cdc_stress.py
```

Expected output ends with `TOTAL: 270 runs, 0 failures`. The battery: 40 independently
sampled nowhere-zero F2^3-flows on each of {theta (3 parallel edges), K4, Petersen, flower
snarks J5 and J7, Blanusa-1}, plus 30 random cubic bridgeless graphs; for each run it
solves the consistency system by Gaussian elimination over F2, builds the two-element sets,
and re-verifies from scratch: the 0-or-2 condition, the even degrees of every class M_s,
and exact double coverage of every edge.

## Contents

```
paper/    paper.pdf, paper.md, paper.tex    -- the note
lean/     CDCCore.lean + Lake project pins  -- the formalization
python/   cdc_stress.py                     -- the exact-arithmetic battery
NOTES.md                                    -- verification working notes
LICENSE                                     -- MIT
```

## Relation to OpenAI's own formalization

OpenAI has published its own Lean formalization, written by GPT-5.6:
[openai/cdc-lean](https://github.com/openai/cdc-lean) — whose second pass is
**unconditional** (it formalizes the Kilpatrick–Jaeger 8-flow theorem via
Nash-Williams + Tutte; endpoint `CDCLean.cycleDoubleCover_of_bridgeless`, Lean v4.31.0).
This repository is an **independent** verification: a different AI system, a different
encoding (darts + a loopless involution), a scope-precise conditional core, and an
executable exact-arithmetic battery that a formalization does not provide. Two independent
formalizations of the same announced proof cross-validate each other; readers wanting the
unconditional statement should check both.

## Comparator / trust surface

Following the community practice ([comparator](https://comparator.live.lean-lang.org/),
[lean-eval](https://github.com/leanprover/lean-eval)): the entire claim is readable in ONE
file, [`lean/Challenge.lean`](lean/Challenge.lean) (the two theorem statements with `sorry`,
plus their ~30-line vocabulary); [`lean/Solution.lean`](lean/Solution.lean) bridges them to
the proofs in `CDCCore.lean`; [`lean/config.json`](lean/config.json) lists the theorem names
and the permitted axioms (`propext, Classical.choice, Quot.sound`). Machine-readable
metadata: [`formalization.yaml`](formalization.yaml). You trust the statement by reading
one file and the proof by running one command — no need to run any other code from this
repository.

## Statement of AI use

This verification was itself performed by an AI research system: the line-by-line reading,
the executable implementation, and the Lean formalization are due to Claude Fable 5
(Anthropic), operating as the coordinating agent of the author's research program; the
author directed the work and takes responsibility for the claims. The evidence offered is
deliberately independent of any AI's judgment: a Lean kernel check and an exact-arithmetic
battery that anyone can re-run.

## Citation

> J. Kokkonen, *A machine-checked verification of the core of the OpenAI proof of the Cycle
> Double Cover Conjecture*, 2026. (This repository.)
