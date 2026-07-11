/-
  Challenge.lean -- THE TRUST SURFACE for comparator-style verification of this repository.

  Read THIS file to know exactly what is claimed; run comparator (or `lake build` +
  `check_axioms.lean`) to know it is proved.  The definitions below are the entire
  vocabulary of the claims beyond Mathlib; the two `sorry`-placeheld theorems are proved,
  with identical statements, in CDCCore.lean (theorems `CDCCore.system_solvable` and
  `CDCCore.cdc_core`), using only the axioms propext, Classical.choice, Quot.sound.

  Scope (also stated in the README): these are the NOVEL steps of the OpenAI Cycle Double
  Cover proof (announced 2026-07-10).  The classical inputs — the reduction to cubic
  multigraphs, the Kilpatrick–Jaeger 8-flow theorem (consumed here as the hypotheses
  `hnz`/`hflow`), and the decomposition of degree-0/2 edge sets into cycles — are named
  hypotheses/steps, exactly as the announced proof cites them.
-/
import Mathlib

namespace Challenge

/-- The group `F2^3` of flow values. -/
abbrev G3 := Fin 3 → ZMod 2

/-- Darts of a cubic multigraph on the vertex type `V`: three half-edges per vertex.
    An edge structure is a loopless involution `σ` pairing darts (parallel edges and
    2-cycles are represented natively; loops are excluded by `(σ d).1 ≠ d.1`). -/
abbrev Dart (V : Type) := V × Fin 3

/-- The proof's local offsets: at each vertex, dart-slot 1 carries the first slot's flow
    value; slots 0 and 2 carry `0`. -/
def gval {V : Type} (f : Dart V → G3) (d : Dart V) : G3 :=
  if d.2 = 1 then f (d.1, 0) else 0

variable {V : Type} [Fintype V] [DecidableEq V]

/-- CLAIM 1 (the announced proof's Lemma 2.2, solvability of the consistency system):
    for every nowhere-zero edge-consistent `F2^3` vertex-flow on a loopless cubic dart
    structure, there is a vertex potential `t` such that at every dart the endpoint
    discrepancy lies in `{0, f d}`. -/
theorem system_solvable (σ : Dart V → Dart V)
    (hinv : ∀ d, σ (σ d) = d) (hloop : ∀ d, (σ d).1 ≠ d.1)
    (f : Dart V → G3) (hσf : ∀ d, f (σ d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ t : V → G3, ∀ d : Dart V,
      t d.1 + t (σ d).1 + (gval f d + gval f (σ d)) ∈ ({0, f d} : Set G3) := by
  sorry

/-- CLAIM 2 (the packaged construction): every such flow admits an edge-consistent
    (σ-invariant) assignment of 2-element subsets of `G3` such that every element of `G3`
    lies in zero or two of the three sets at each vertex.  Interpreting darts paired by σ
    as edges: the classes `M_s = {e : s ∈ P e}` are even subgraphs and every edge lies in
    exactly two classes — the cycle-double-cover core, modulo the classical decomposition
    of even subgraphs into cycles. -/
theorem cdc_core (σ : Dart V → Dart V)
    (hinv : ∀ d, σ (σ d) = d) (hloop : ∀ d, (σ d).1 ≠ d.1)
    (f : Dart V → G3) (hσf : ∀ d, f (σ d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ P : Dart V → Finset G3,
      (∀ d, P (σ d) = P d) ∧ (∀ d, (P d).card = 2) ∧
      (∀ (v : V) (s : G3),
        (Finset.univ.filter fun i : Fin 3 => s ∈ P (v, i)).card = 0 ∨
        (Finset.univ.filter fun i : Fin 3 => s ∈ P (v, i)).card = 2) := by
  sorry

end Challenge
