/- Solution.lean -- the comparator bridge: the Challenge statements are proved by the
   library.  A comparator run checks these statements match Challenge.lean exactly and
   that the proofs use only propext, Classical.choice, Quot.sound. -/
import CDCCore

namespace Solution

theorem system_solvable {V : Type} [Fintype V] [DecidableEq V]
    (s : V × Fin 3 → V × Fin 3)
    (hinv : ∀ d, s (s d) = d) (hloop : ∀ d, (s d).1 ≠ d.1)
    (f : V × Fin 3 → CDCCore.G3) (hsf : ∀ d, f (s d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ t : V → CDCCore.G3, ∀ d : V × Fin 3,
      t d.1 + t (s d).1 + (CDCCore.gval f d + CDCCore.gval f (s d))
        ∈ ({0, f d} : Set CDCCore.G3) :=
  CDCCore.system_solvable s hinv hloop f hsf hnz hflow

theorem cdc_core {V : Type} [Fintype V] [DecidableEq V]
    (s : V × Fin 3 → V × Fin 3)
    (hinv : ∀ d, s (s d) = d) (hloop : ∀ d, (s d).1 ≠ d.1)
    (f : V × Fin 3 → CDCCore.G3) (hsf : ∀ d, f (s d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ P : V × Fin 3 → Finset CDCCore.G3,
      (∀ d, P (s d) = P d) ∧ (∀ d, (P d).card = 2) ∧
      (∀ (v : V) (sv : CDCCore.G3),
        (Finset.univ.filter fun i : Fin 3 => sv ∈ P (v, i)).card = 0 ∨
        (Finset.univ.filter fun i : Fin 3 => sv ∈ P (v, i)).card = 2) :=
  CDCCore.cdc_core s hinv hloop f hsf hnz hflow

end Solution
