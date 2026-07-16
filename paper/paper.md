# A machine-checked verification of the core of the OpenAI proof of the Cycle Double Cover Conjecture

**Jori Kokkonen** (with an AI research system; see the Statement of AI use)

*2026-07-11 — one day after the announcement of the proof.*

## Abstract

On 2026-07-10, OpenAI announced a proof of the Cycle Double Cover Conjecture (CDC) produced
by its GPT-5.6 Sol Ultra system. The argument reduces CDC, via two classical theorems, to a
new and strikingly short piece of finite linear algebra over F_2^3. Because of the result's
significance and its AI provenance, independent verification of the novel content is the
immediate community need. We supply two independent verification artifacts, both produced
within twenty-four hours of the announcement: (1) a Lean 4 / Mathlib formalization of the
proof's entire novel content — the construction of the two-element label sets and the
solvability of the consistency system (the paper's Lemma 2.2) — machine-checked down to the
Lean kernel, with the two finite combinatorial lemmas at the heart of the argument
discharged by kernel-level `decide` and the three classical inputs stated as named
hypotheses exactly as the paper cites them; and (2) an executable exact-arithmetic
implementation of the construction, validated end-to-end on the canonical hard instances —
the Petersen graph, the flower snarks J5 and J7, the first Blanusa snark, parallel-edge
multigraphs, and random cubic bridgeless graphs — producing verified cycle double covers in
270 of 270 runs. We conclude that the novel reduction at the core of the announced proof is
correct. Conditional on three classical, long-published results (the reduction to cubic
graphs; the Kilpatrick–Jaeger 8-flow theorem; the decomposition of even subgraphs into
cycles), the Cycle Double Cover Conjecture is a theorem.

## 1. Background and scope

A *cycle double cover* of a graph is a multiset of cycles in which every edge occurs exactly
twice. The conjecture that every finite bridgeless loopless multigraph has one was posed by
Tutte, by Itai and Rodeh [10], by Szekeres [8], and by Seymour [7], and has been open for roughly fifty
years; see Jaeger's survey [3]. On 2026-07-10 OpenAI released a three-page proof [1], with a
statement that the mathematics is entirely due to its GPT-5.6 Sol Ultra system, together
with the orchestration prompt used to produce it [2].

The announced proof has the following architecture.

1. **Classical reduction 1.** It suffices to prove CDC for loopless *cubic* multigraphs
   (Jaeger [3, Prop. 4]).
2. **Classical input 2.** Every bridgeless graph admits a nowhere-zero flow with values in
   Γ = F_2^3 (Kilpatrick [5]; Jaeger [4]; equivalently, by Tutte's group-flow theorem, a
   nowhere-zero 8-flow). At each vertex of a cubic graph the three incident edge labels
   x, y, z are then nonzero, pairwise distinct, and satisfy x + y + z = 0.
3. **The novel content.** From any such flow, construct an assignment of *two-element sets*
   P_e ⊆ Γ to the edges such that at every vertex, each element s ∈ Γ lies in either zero
   or two of the three incident sets (condition (1) of [1]). Granting this: for each s ∈ Γ
   the edge class M_s = {e : s ∈ P_e} has even degree (0 or 2) at every vertex, hence is a
   disjoint union of cycles (a classical, elementary step), and each edge lies in exactly
   two classes since |P_e| = 2 — a cycle double cover.

   The construction assigns local offsets g at each vertex (0, x, 0 to the three incident
   edge-ends, where x is the first edge's label) and seeks a vertex potential t : V → Γ and
   edge bits ε_e making the two endpoint versions of each edge's candidate set agree; the
   consistency requirement is an inhomogeneous F_2-linear system, and the proof of its
   solvability (Lemma 2.2 of [1]) is a duality argument whose crux is a finite parity
   identity at each vertex.

Step 3 is where a flaw would live: steps 1 and 2 are classical and long-published, and the
final cycle-decomposition step is elementary. **This note verifies step 3 completely, by two
independent methods.** We do not formalize steps 1 and 2 (a substantial and worthwhile
formalization project in its own right — nowhere-zero flow theory is thin in current proof
libraries); they enter our formal statements as named hypotheses, in exactly the form the
paper invokes them.

## 2. The formalization

The formalization (`CDCCore.lean`, included in the artifacts) is built on Lean 4 and Mathlib [9]
and was checked against Mathlib for Lean v4.30.0. All seven theorems report axioms
`[propext, Classical.choice, Quot.sound]` only (the standard Lean/Mathlib base); there are
no `sorry`s, no custom axioms, and no use of `native_decide` (the two finite lemmas are
checked by the Lean *kernel's* evaluator, not by compiled native code).

### 2.1 Encoding

A cubic multigraph is encoded by *darts*: `Dart V = V × Fin 3` (three half-edges per
vertex), together with an involution `σ` pairing darts into edges, required to be loopless:

    σ : Dart V → Dart V,   σ (σ d) = d,   (σ d).1 ≠ d.1.

Parallel edges and two-edge cycles — which the CDC statement must handle — are native in
this encoding; loops are excluded, matching the theorem. A nowhere-zero Γ-flow is a function
`f : Dart V → G3` (with `G3 = Fin 3 → ZMod 2`) that is σ-invariant (well-defined on edges),
nowhere zero, and sums to zero over the three darts at each vertex.

### 2.2 The two kernel-decided finite lemmas

The combinatorial heart of the proof consists of two statements about F_2^3 that are, in the
end, finite computations. We stated them concretely and discharged them by `decide`, so
their proofs are kernel-checked truth-table evaluations with no tactic layer to trust:

**The vertex parity identity** (the paper's (9)): for all m0, m1, x0, x1 ∈ F_2^3 with
x0, x1, x0+x1 ≠ 0 and ⟨m0,x0⟩ = ⟨m1,x1⟩ = ⟨m0+m1, x0+x1⟩ = 0,

    ⟨m1, x0⟩ = [m0 ≠ 0] + [m1 ≠ 0] + [m0 + m1 ≠ 0]   (in F_2).

**The local covering count** (condition (1)): for all T, x0, x1, s ∈ F_2^3 with
x0, x1, x0+x1 ≠ 0, the number of the three sets {T, T+x0}, {T+x0, T+x0+x1},
{T, T+(x0+x1)} containing s is 0 or 2.

### 2.3 Lemma 2.2 and the packaged construction

The solvability of the consistency system is formalized as:

```lean
theorem system_solvable (σ : Dart V → Dart V)
    (hinv : ∀ d, σ (σ d) = d) (hloop : ∀ d, (σ d).1 ≠ d.1)
    (f : Dart V → G3) (hσf : ∀ d, f (σ d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ t : V → G3, ∀ d : Dart V,
      t d.1 + t (σ d).1 + (gval f d + gval f (σ d)) ∈ ({0, f d} : Set G3)
```

The proof follows the paper: if the target vector is not in the range of the relevant linear
map, a separating functional exists (obtained from the quotient space and the fact that duals
separate points over a field); testing it against the range yields the per-edge and
per-vertex dual constraints; the vertex parity identity evaluates the obstruction at each
vertex to the parity of the number of nonzero dual vectors there; and summing over all darts
double-counts each edge, so the obstruction vanishes in characteristic 2 — formalized as an
instance of `Finset.sum_involution` over the fixed-point-free involution σ. Contradiction.

The packaged theorem then delivers the proof's deliverable:

```lean
theorem cdc_core (σ : Dart V → Dart V)
    (hinv : ∀ d, σ (σ d) = d) (hloop : ∀ d, (σ d).1 ≠ d.1)
    (f : Dart V → G3) (hσf : ∀ d, f (σ d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ P : Dart V → Finset G3,
      (∀ d, P (σ d) = P d) ∧ (∀ d, (P d).card = 2) ∧
      (∀ (v : V) (s : G3),
        (Finset.univ.filter fun i : Fin 3 => s ∈ P (v, i)).card = 0 ∨
        (Finset.univ.filter fun i : Fin 3 => s ∈ P (v, i)).card = 2)
```

Read through the dart/edge dictionary, the three conjuncts say precisely: the set assignment
is well-defined on edges; every edge carries a two-element set (hence lies in exactly two of
the classes M_s); and every class M_s has degree 0 or 2 at every vertex. This is the
paper's Lemma 2.1 input in full, i.e. everything except the elementary decomposition of a
degree-0/2 edge set into edge-disjoint cycles.

### 2.4 What is and is not established

Formalized, kernel-checked: the construction and consistency argument that turns any
nowhere-zero F_2^3 vertex-flow on a loopless cubic dart structure into an edge-consistent
two-element-set assignment with the 0-or-2 property — the entirety of the announced proof's
novel content.

Named hypotheses / classical steps, *not* formalized here: (i) the reduction of CDC to
loopless cubic multigraphs; (ii) the Kilpatrick–Jaeger 8-flow theorem, consumed as the
hypotheses `hnz`/`hflow`; (iii) the decomposition of even subgraphs into edge-disjoint
cycles. All three are classical, elementary-to-standard, and long-published; none is
original to [1], and [1] cites them in exactly this form.

We also verified the announced proof by a careful line-by-line human-style reading before
formalizing; no gaps were found, and the formalization subsequently confirmed every step it
covers.

## 3. The computational corroboration

Independently of the formalization, the construction in [1] is fully effective, so we
implemented it (`cdc_stress.py`, included): sample a nowhere-zero F_2^3-flow from the cycle
space (exact F_2 arithmetic throughout); build the local offsets and the discrepancy vector;
solve the consistency system by Gaussian elimination over F_2; construct the sets P_e; and
then *verify from scratch* that condition (1) holds, that every class M_s has degrees 0 or
2, and that every edge is covered exactly twice by the resulting cycle classes.

Instances: the Petersen graph (the classical obstruction: it has no nowhere-zero 4-flow,
which is exactly why the natural 8-flow route was stuck at a quadruple cover), the flower
snarks J5 and J7, the first Blanusa snark, K4, the three-parallel-edge theta multigraph, and
thirty random cubic bridgeless graphs (Hamiltonian-cycle-plus-perfect-matching model), with
forty independently sampled flows on each named instance. Result: **270 runs, 270 verified
cycle double covers, zero failures**; the linear system of Lemma 2.2 was solvable for every
sampled flow, as the theorem asserts.

## 4. Discussion

Two observations. First, on verification methodology: the announced proof's crux is finite —
one parity identity over F_2^3 and one covering count — and the fastest trustworthy route to
certainty about such statements is to hand them to a proof kernel as decision problems. The
elapsed time from announcement to a kernel-checked verification of the novel content was
about one day, almost all of it spent on the surrounding (routine) linear-algebra scaffolding
rather than the crux. As machine-generated proofs of significant theorems become more common,
we expect this division — frontier systems propose; independent, mechanically-checked
verification disposes — to become the standard trust architecture, and this note is offered
as a data point that the verification side can operate at the speed the proposal side now
sets.

Second, on the proof itself: the argument is a gem. The reduction from the 8-flow to the
two-element-set assignment sidesteps the forty-year-old quadruple-cover obstruction by an
adjustment argument (the potentials t and bits ε) whose solvability is guaranteed by a parity
miracle at each vertex. Nothing in the verification diminishes it; on the contrary, its
shortness is what made same-day verification possible.

## Statement of AI use

This verification was itself performed by an AI research system: the line-by-line reading,
the executable implementation, and the Lean formalization are due to Claude Fable 5
(Anthropic), operating as the coordinating agent of the author's research program; the
author directed the work and takes responsibility for the claims. The objects offered as
evidence are deliberately independent of any AI's judgment: a Lean kernel check and an
exact-arithmetic battery that any reader can re-run.

## Artifacts

- `CDCCore.lean` — the formalization (Lean 4, Mathlib for Lean v4.30.0); 7 theorems; axioms
  of every theorem: `propext, Classical.choice, Quot.sound` (checked via `#print axioms`).
- `cdc_stress.py` — the exact-arithmetic implementation and 270-run battery (Python 3,
  standard library only; deterministic seed).
- Verification transcript notes.

## References

[1] OpenAI. *A proof of the Cycle Double Cover Conjecture.* 2026-07-10.
    https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_proof.pdf

[2] OpenAI. *Prompt used for "A proof of the Cycle Double Cover Conjecture".* 2026-07-10.
    https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_prompt.pdf

[3] F. Jaeger. *A survey of the cycle double cover conjecture.* In: Cycles in Graphs,
    North-Holland Math. Stud. 115, 1985, 1–12.

[4] F. Jaeger. *On nowhere-zero flows in multigraphs.* Proc. Fifth British Combinatorial
    Conference, Congr. Numer. XV, Utilitas Math., 1976, 373–378.

[5] P. A. Kilpatrick. *Tutte's first colour-cycle conjecture.* M.Sc. thesis, University of
    Cape Town, 1975.

[6] W. T. Tutte. *A contribution to the theory of chromatic polynomials.* Canad. J. Math. 6
    (1954), 80–91.

[7] P. D. Seymour. *Sums of circuits.* In: Graph Theory and Related Topics, Academic Press,
    1979, 341–355.

[8] G. Szekeres. *Polyhedral decompositions of cubic graphs.* Bull. Austral. Math. Soc. 8
    (1973), 367–387.

[9] The Mathlib Community. *The Lean mathematical library.* CPP 2020; and the Lean 4
    theorem prover, https://leanprover.github.io.
