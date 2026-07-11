/-
  CDCCore.lean -- LC-CDC-LEAN (coordinator, 2026-07-11): machine-checked verification of the
  NEW mathematical content of the OpenAI proof of the Cycle Double Cover Conjecture
  (cdn.openai.com cdc_proof.pdf, announced 2026-07-10; verification notes in
  C:/Research/48-cdc-verify/NOTES.md).

  FORMALIZED (the proof's new content, in full):
    * the vertex-local parity identity (paper's (9)) -- `vertex_parity_concrete` (kernel decide);
    * the local 0-or-2 covering count (condition (1)) -- `local_cover` (kernel decide);
    * Lemma 2.2 (solvability of the consistency system (4)) -- `system_solvable`:
      separating functional + per-vertex parity + char-2 involution cancellation;
    * the packaged construction -- `cdc_core`: every nowhere-zero F2^3 vertex-flow on a
      cubic loopless dart structure admits an edge-consistent (sigma-invariant) assignment
      of 2-element sets P with the 0-or-2 property at every vertex.  The classes
      M_s = {edges e : s in P_e} are then even subgraphs (vertex degree 0 or 2 -- the
      0-or-2 count verbatim) and every edge lies in exactly two classes (card P = 2).

  NOT FORMALIZED (classical inputs, named, exactly as the paper cites them):
    * the reduction to cubic graphs (Jaeger, survey Prop. 4);
    * the 8-flow theorem (Kilpatrick 1975 / Jaeger 1976) -- consumed as `hnz`/`hflow`;
    * the decomposition of a degree-0/2 edge set into edge-disjoint cycles (Lemma 2.1's
      elementary classical step).

  ENCODING: cubic multigraph = darts D = V x Fin 3 with a loopless involution sigma pairing
  darts into edges (parallel edges and 2-cycles come for free; loops are excluded, matching
  the theorem statement).
-/
import Mathlib

namespace CDCCore

abbrev G3 := Fin 3 → ZMod 2

/-- Explicit dot product on `G3` (the standard bilinear pairing). -/
def dot (a b : G3) : ZMod 2 := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The nonzero indicator, valued in `ZMod 2`. -/
def nzbit (a : G3) : ZMod 2 := if a = 0 then 0 else 1

/-! ### Finite char-2 helper identities (kernel-checked) -/

theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem zmod2_third : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide

theorem zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

theorem zmod2_zero_of_eq_add : ∀ a b : ZMod 2, a = a + b → b = 0 := by decide

theorem zmod2_add_add_self : ∀ a b : ZMod 2, a + b + b = a := by decide

theorem g3_add_self (a : G3) : a + a = 0 := by
  funext j; exact zmod2_add_self (a j)

theorem g3_cancel_left (a b : G3) : a + (a + b) = b := by
  rw [← add_assoc, g3_add_self, zero_add]

theorem g3_third_of_sum_zero (a b c : G3) (h : a + b + c = 0) : c = a + b := by
  funext j
  exact zmod2_third (a j) (b j) (c j) (congrFun h j)

theorem g3_eq_of_add_eq_zero (a b : G3) (h : a + b = 0) : b = a := by
  funext j
  exact zmod2_eq_of_add_eq_zero (a j) (b j) (congrFun h j)

theorem g3_ne_add_of_ne_zero (a b : G3) (hb : b ≠ 0) : a ≠ a + b := by
  intro h
  apply hb
  funext j
  exact zmod2_zero_of_eq_add (a j) (b j) (congrFun h j)

/-! ### The two kernel-decided finite lemmas carrying the combinatorial load -/

-- THE VERTEX-LOCAL PARITY IDENTITY (the paper's (9), concrete form): under the dual
-- constraints at a cubic vertex, `dot m1 x0` equals the parity of the number of nonzero
-- dual vectors among `m0, m1, m0 + m1`.  Kernel-checked finite computation over `F2^3`.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem vertex_parity_concrete :
    ∀ (m0 m1 x0 x1 : G3),
      (x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0 ∧
       dot m0 x0 = 0 ∧ dot m1 x1 = 0 ∧ dot (m0 + m1) (x0 + x1) = 0) →
      dot m1 x0 = nzbit m0 + nzbit m1 + nzbit (m0 + m1) := by decide

-- THE LOCAL COVERING COUNT (condition (1), concrete form): any `s` lies in zero or two of
-- the three local sets `{T, T+x0}, {T+x0, T+x0+x1}, {T, T+(x0+x1)}`.  Kernel-checked.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem local_cover :
    ∀ (T x0 x1 s : G3),
      (x0 ≠ 0 ∧ x1 ≠ 0 ∧ x0 + x1 ≠ 0) →
      ((if s = T ∨ s = T + x0 then (1 : ℕ) else 0) +
       (if s = T + x0 ∨ s = T + x0 + x1 then (1 : ℕ) else 0) +
       (if s = T ∨ s = T + (x0 + x1) then (1 : ℕ) else 0) = 0 ∨
       (if s = T ∨ s = T + x0 then (1 : ℕ) else 0) +
       (if s = T + x0 ∨ s = T + x0 + x1 then (1 : ℕ) else 0) +
       (if s = T ∨ s = T + (x0 + x1) then (1 : ℕ) else 0) = 2) := by decide

/-! ### Structural lemmas -/

/-- Char-2 cancellation over a fixed-point-free involution: the sum of an invariant
    `ZMod 2`-valued function vanishes. -/
theorem sum_invol_eq_zero {D : Type*} [Fintype D] (σ : D → D)
    (hinv : ∀ d, σ (σ d) = d) (hfpf : ∀ d, σ d ≠ d) (h : D → ZMod 2)
    (hsym : ∀ d, h (σ d) = h d) : ∑ d, h d = 0 := by
  refine Finset.sum_involution (fun d _ => σ d) (fun d _ => ?_)
    (fun d _ _ => hfpf d) (fun d _ => Finset.mem_univ _) (fun d _ => hinv d)
  rw [hsym d]
  exact zmod2_add_self (h d)

/-- Every functional on `G3` is the dot product with its coordinate vector. -/
theorem dual_eq_dot (ξ : Module.Dual (ZMod 2) G3) (w : G3) :
    ξ w = dot (fun j => ξ (Pi.single j 1)) w := by
  have hw : w = ∑ j : Fin 3, Pi.single j (w j) := (Finset.univ_sum_single w).symm
  calc ξ w = ξ (∑ j : Fin 3, Pi.single j (w j)) := by rw [← hw]
    _ = ∑ j : Fin 3, ξ (Pi.single j (w j)) := map_sum ξ _ _
    _ = ∑ j : Fin 3, w j * ξ (Pi.single j 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : Pi.single j (w j) = w j • Pi.single j (1 : ZMod 2) := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [hs, map_smul, smul_eq_mul]
    _ = dot (fun j => ξ (Pi.single j 1)) w := by
        simp [dot, Fin.sum_univ_three, mul_comm]

/-- A separating functional: if `D ∉ W`, some functional kills `W` but not `D`. -/
theorem exists_separating {X : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    (W : Submodule (ZMod 2) X) (D : X) (hD : D ∉ W) :
    ∃ φ : Module.Dual (ZMod 2) X, (∀ w ∈ W, φ w = 0) ∧ φ D ≠ 0 := by
  have hq : W.mkQ D ≠ 0 := by
    simpa [Submodule.Quotient.mk_eq_zero] using hD
  have hnot := (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (W.mkQ D)).not.mpr hq
  push Not at hnot
  obtain ⟨ψ, hψ⟩ := hnot
  refine ⟨ψ.comp W.mkQ, fun w hw => ?_, hψ⟩
  simp [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw]

/-! ### The dart structure and the main argument -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Darts of a cubic multigraph on `V`: three half-edges per vertex. -/
abbrev Dart (V : Type) := V × Fin 3

/-- The paper's local offsets (2): at each vertex, slot 1 carries `x0 = f(v,0)`; slots 0, 2
    carry `0`. -/
def gval (f : Dart V → G3) (d : Dart V) : G3 :=
  if d.2 = 1 then f (d.1, 0) else 0

/-- LEMMA 2.2 (solvability of the consistency system (4)).  Given a loopless dart involution
    and a nowhere-zero edge-consistent `F2^3` vertex-flow, there is `t : V → G3` such that at
    every dart the endpoint discrepancy lies in `{0, f d}`. -/
theorem system_solvable (σ : Dart V → Dart V)
    (hinv : ∀ d, σ (σ d) = d) (hloop : ∀ d, (σ d).1 ≠ d.1)
    (f : Dart V → G3) (hσf : ∀ d, f (σ d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ t : V → G3, ∀ d : Dart V,
      t d.1 + t (σ d).1 + (gval f d + gval f (σ d)) ∈ ({0, f d} : Set G3) := by
  classical
  -- the linear map L(t, eps) d = t d.1 + t (sigma d).1 + eps d • f d
  let L : ((V → G3) × (Dart V → ZMod 2)) →ₗ[ZMod 2] (Dart V → G3) :=
    { toFun := fun p => fun d => p.1 d.1 + p.1 (σ d).1 + p.2 d • f d
      map_add' := by
        intro p q; funext d
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro c p; funext d
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
          smul_add, smul_eq_mul, mul_smul] }
  set Dtgt : Dart V → G3 := fun d => gval f d + gval f (σ d) with hDtgt
  have hmem : Dtgt ∈ LinearMap.range L := by
    by_contra hD
    obtain ⟨φ, hφW, hφD⟩ := exists_separating (LinearMap.range L) Dtgt hD
    -- per-dart functionals
    let η : Dart V → Module.Dual (ZMod 2) G3 := fun d =>
      { toFun := fun w => φ (Pi.single d w)
        map_add' := fun w1 w2 => by rw [← map_add, ← Pi.single_add]
        map_smul' := fun c w => by
          rw [RingHom.id_apply, ← map_smul, ← Pi.single_smul] }
    have hdecomp : ∀ x : Dart V → G3, φ x = ∑ d, η d (x d) := by
      intro x
      have hx : x = ∑ d, Pi.single d (x d) := (Finset.univ_sum_single x).symm
      calc φ x = φ (∑ d, Pi.single d (x d)) := by rw [← hx]
        _ = ∑ d, φ (Pi.single d (x d)) := map_sum φ _ _
        _ = ∑ d, η d (x d) := rfl
    -- constraint (i): eta_d (f d) = 0
    have hconstr1 : ∀ d, η d (f d) = 0 := by
      intro d
      have hvec : L (0, Pi.single d 1) = (Pi.single d (f d) : Dart V → G3) := by
        funext d'
        show (0 : V → G3) d'.1 + (0 : V → G3) (σ d').1
            + (Pi.single d (1 : ZMod 2) : Dart V → ZMod 2) d' • f d'
          = (Pi.single d (f d) : Dart V → G3) d'
        by_cases hd : d' = d
        · subst hd; simp
        · simp [hd]
      have h0 : φ (L (0, Pi.single d 1)) = 0 := hφW _ (LinearMap.mem_range_self L _)
      rw [hvec] at h0
      exact h0
    -- the symmetrized functionals mu
    let μ : Dart V → Module.Dual (ZMod 2) G3 := fun d => η d + η (σ d)
    have hμσ : ∀ d, μ (σ d) = μ d := by
      intro d
      show η (σ d) + η (σ (σ d)) = η d + η (σ d)
      rw [hinv d]; abel
    have hμf : ∀ d, μ d (f d) = 0 := by
      intro d
      have h2 := hconstr1 (σ d)
      rw [hσf d] at h2
      show η d (f d) + η (σ d) (f d) = 0
      rw [hconstr1 d, h2, add_zero]
    -- the involution as an Equiv, for reindexing
    let e : Dart V ≃ Dart V := ⟨σ, σ, fun d => hinv d, fun d => hinv d⟩
    -- constraint (ii): per-vertex sums of mu vanish (pointwise form)
    have hconstr2 : ∀ (v : V) (γ : G3), ∑ i : Fin 3, μ (v, i) γ = 0 := by
      intro v γ
      have hvecφ : φ (L (Pi.single v γ, 0)) = 0 := hφW _ (LinearMap.mem_range_self L _)
      rw [hdecomp] at hvecφ
      have hsplit : ∀ d : Dart V,
          η d ((L (Pi.single v γ, 0)) d)
            = η d ((Pi.single v γ : V → G3) d.1)
              + η d ((Pi.single v γ : V → G3) (σ d).1) := by
        intro d
        show η d ((Pi.single v γ : V → G3) d.1 + (Pi.single v γ : V → G3) (σ d).1
            + (0 : Dart V → ZMod 2) d • f d) = _
        rw [Pi.zero_apply, zero_smul, add_zero]
        exact map_add (η d) _ _
      rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib] at hvecφ
      have hre : ∑ d, η d ((Pi.single v γ : V → G3) (σ d).1)
          = ∑ d, η (σ d) ((Pi.single v γ : V → G3) d.1) := by
        have hcomp := Equiv.sum_comp e (fun d => η (σ d) ((Pi.single v γ : V → G3) d.1))
        rw [← hcomp]
        refine Finset.sum_congr rfl fun d _ => ?_
        show η d ((Pi.single v γ : V → G3) (σ d).1)
          = η (σ (σ d)) ((Pi.single v γ : V → G3) (σ d).1)
        rw [hinv d]
      rw [hre, ← Finset.sum_add_distrib] at hvecφ
      have hgroup : ∑ d : Dart V,
          (η d ((Pi.single v γ : V → G3) d.1) + η (σ d) ((Pi.single v γ : V → G3) d.1))
            = ∑ i : Fin 3, μ (v, i) γ := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single v
          (fun u _ hu => Finset.sum_eq_zero fun i _ => by
            simp [hu])
          (fun h => absurd (Finset.mem_univ v) h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        show η (v, i) ((Pi.single v γ : V → G3) v) + η (σ (v, i)) ((Pi.single v γ : V → G3) v)
          = μ (v, i) γ
        rw [Pi.single_eq_same]
        rfl
      rw [hgroup] at hvecφ
      exact hvecφ
    -- coordinate vectors of mu
    let m : Dart V → G3 := fun d => fun j => μ d (Pi.single j 1)
    have hmdot : ∀ d w, μ d w = dot (m d) w := fun d w => dual_eq_dot (μ d) w
    have hmσ : ∀ d, m (σ d) = m d := by
      intro d; funext j
      show μ (σ d) (Pi.single j 1) = μ d (Pi.single j 1)
      rw [hμσ d]
    have hmadd : ∀ v : V, m (v, 0) + m (v, 1) + m (v, 2) = 0 := by
      intro v; funext j
      have h := hconstr2 v (Pi.single j 1)
      rw [Fin.sum_univ_three] at h
      exact h
    -- phi Dtgt = the dart sum of mu(g)
    have hchain : φ Dtgt = ∑ d, μ d (gval f d) := by
      rw [hdecomp]
      have h1 : ∀ d : Dart V, η d (Dtgt d) = η d (gval f d) + η d (gval f (σ d)) :=
        fun d => map_add (η d) _ _
      rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.sum_add_distrib]
      have hre : ∑ d, η d (gval f (σ d)) = ∑ d, η (σ d) (gval f d) := by
        have hcomp := Equiv.sum_comp e (fun d => η (σ d) (gval f d))
        rw [← hcomp]
        refine Finset.sum_congr rfl fun d _ => ?_
        show η d (gval f (σ d)) = η (σ (σ d)) (gval f (σ d))
        rw [hinv d]
      rw [hre, ← Finset.sum_add_distrib]
      rfl
    -- per-vertex evaluation via the parity identity
    have hvertex : ∀ v : V, ∑ i : Fin 3, μ (v, i) (gval f (v, i))
        = ∑ i : Fin 3, nzbit (m (v, i)) := by
      intro v
      have hx0 : f (v, 0) ≠ 0 := hnz _
      have hx1 : f (v, 1) ≠ 0 := hnz _
      have hx2 : f (v, 2) ≠ 0 := hnz _
      have hsum : f (v, 2) = f (v, 0) + f (v, 1) := g3_third_of_sum_zero _ _ _ (hflow v)
      have hm2 : m (v, 2) = m (v, 0) + m (v, 1) := g3_third_of_sum_zero _ _ _ (hmadd v)
      have hg0 : gval f (v, 0) = 0 := by simp [gval]
      have hg1 : gval f (v, 1) = f (v, 0) := by simp [gval]
      have hg2 : gval f (v, 2) = 0 := by simp [gval]
      have hLHS : ∑ i : Fin 3, μ (v, i) (gval f (v, i)) = dot (m (v, 1)) (f (v, 0)) := by
        rw [Fin.sum_univ_three, hg0, hg1, hg2, map_zero, map_zero, zero_add, add_zero]
        exact hmdot _ _
      have hpar := vertex_parity_concrete (m (v, 0)) (m (v, 1)) (f (v, 0)) (f (v, 1))
        ⟨hx0, hx1, by rw [← hsum]; exact hx2,
         by rw [← hmdot]; exact hμf (v, 0),
         by rw [← hmdot]; exact hμf (v, 1),
         by rw [← hm2, ← hsum, ← hmdot]; exact hμf (v, 2)⟩
      rw [hLHS, hpar, Fin.sum_univ_three, hm2]
    -- the global char-2 cancellation
    have hdarts : ∑ d : Dart V, nzbit (m d) = 0 :=
      sum_invol_eq_zero σ hinv
        (fun d hd => hloop d (congrArg Prod.fst hd))
        (fun d => nzbit (m d))
        (fun d => by show nzbit (m (σ d)) = nzbit (m d); rw [hmσ d])
    have hzero : φ Dtgt = 0 := by
      calc φ Dtgt = ∑ d, μ d (gval f d) := hchain
        _ = ∑ v, ∑ i : Fin 3, μ (v, i) (gval f (v, i)) :=
            Fintype.sum_prod_type (f := fun d : Dart V => μ d (gval f d))
        _ = ∑ v, ∑ i : Fin 3, nzbit (m (v, i)) :=
            Finset.sum_congr rfl fun v _ => hvertex v
        _ = ∑ d : Dart V, nzbit (m d) :=
            (Fintype.sum_prod_type (f := fun d : Dart V => nzbit (m d))).symm
        _ = 0 := hdarts
    exact hφD hzero
  -- extract the solution
  obtain ⟨⟨t, ε⟩, ht⟩ := hmem
  refine ⟨t, fun d => ?_⟩
  have hd : t d.1 + t (σ d).1 + ε d • f d = gval f d + gval f (σ d) := congrFun ht d
  have hkey : t d.1 + t (σ d).1 + (gval f d + gval f (σ d)) = ε d • f d := by
    rw [← hd]
    exact g3_cancel_left _ _
  rw [hkey]
  rcases zmod2_cases (ε d) with h0 | h1
  · rw [h0, zero_smul]; exact Set.mem_insert _ _
  · rw [h1, one_smul]; exact Set.mem_insert_of_mem _ rfl

/-- THE PACKAGED CONSTRUCTION: every nowhere-zero `F2^3` vertex-flow on a cubic loopless
    dart structure admits a sigma-invariant assignment of 2-element subsets of `G3` with the
    0-or-2 covering count at every vertex.  Interpreting darts paired by sigma as edges: the
    classes `M_s` are even subgraphs and every edge lies in exactly two classes -- the core
    of the cycle double cover, modulo the classical cycle-decomposition step. -/
theorem cdc_core (σ : Dart V → Dart V)
    (hinv : ∀ d, σ (σ d) = d) (hloop : ∀ d, (σ d).1 ≠ d.1)
    (f : Dart V → G3) (hσf : ∀ d, f (σ d) = f d) (hnz : ∀ d, f d ≠ 0)
    (hflow : ∀ v : V, f (v, 0) + f (v, 1) + f (v, 2) = 0) :
    ∃ P : Dart V → Finset G3,
      (∀ d, P (σ d) = P d) ∧ (∀ d, (P d).card = 2) ∧
      (∀ (v : V) (s : G3),
        (Finset.univ.filter fun i : Fin 3 => s ∈ P (v, i)).card = 0 ∨
        (Finset.univ.filter fun i : Fin 3 => s ∈ P (v, i)).card = 2) := by
  classical
  obtain ⟨t, ht⟩ := system_solvable σ hinv hloop f hσf hnz hflow
  refine ⟨fun d => {t d.1 + gval f d, t d.1 + gval f d + f d}, ?_, ?_, ?_⟩
  · -- sigma-invariance
    intro d
    have hmem := ht d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hAB : (t d.1 + gval f d) + (t (σ d).1 + gval f (σ d))
        = t d.1 + t (σ d).1 + (gval f d + gval f (σ d)) := by abel
    rcases hmem with h0 | h1
    · -- discrepancy 0: the two base points agree
      have hB : t (σ d).1 + gval f (σ d) = t d.1 + gval f d := by
        apply g3_eq_of_add_eq_zero
        rw [hAB]; exact h0
      show ({t (σ d).1 + gval f (σ d), t (σ d).1 + gval f (σ d) + f (σ d)} : Finset G3)
        = {t d.1 + gval f d, t d.1 + gval f d + f d}
      rw [hB, hσf d]
    · -- discrepancy f d: the base points differ by f d, the sets swap
      have hsum : (t d.1 + gval f d) + (t (σ d).1 + gval f (σ d)) = f d := by
        rw [hAB]; exact h1
      have hB : t (σ d).1 + gval f (σ d) = t d.1 + gval f d + f d := by
        have h := (g3_cancel_left (t d.1 + gval f d)
          (t (σ d).1 + gval f (σ d))).symm
        rw [hsum] at h
        exact h
      show ({t (σ d).1 + gval f (σ d), t (σ d).1 + gval f (σ d) + f (σ d)} : Finset G3)
        = {t d.1 + gval f d, t d.1 + gval f d + f d}
      rw [hB, hσf d]
      have hlast : t d.1 + gval f d + f d + f d = t d.1 + gval f d := by
        funext j
        exact zmod2_add_add_self ((t d.1 + gval f d) j) (f d j)
      rw [hlast]
      exact Finset.pair_comm _ _
  · -- cardinality 2
    intro d
    have hne : t d.1 + gval f d ≠ t d.1 + gval f d + f d :=
      g3_ne_add_of_ne_zero (t d.1 + gval f d) (f d) (hnz d)
    exact Finset.card_pair hne
  · -- the 0-or-2 covering count at each vertex
    intro v s
    have hx0 : f (v, 0) ≠ 0 := hnz _
    have hx1 : f (v, 1) ≠ 0 := hnz _
    have hx2 : f (v, 2) ≠ 0 := hnz _
    have hsum : f (v, 2) = f (v, 0) + f (v, 1) := g3_third_of_sum_zero _ _ _ (hflow v)
    have hg0 : gval f (v, 0) = 0 := by simp [gval]
    have hg1 : gval f (v, 1) = f (v, 0) := by simp [gval]
    have hg2 : gval f (v, 2) = 0 := by simp [gval]
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp only [Finset.mem_insert, Finset.mem_singleton, hg0, hg1, hg2, add_zero, hsum]
    exact local_cover (t v) (f (v, 0)) (f (v, 1)) s
      ⟨hx0, hx1, by rw [← hsum]; exact hx2⟩

end CDCCore
