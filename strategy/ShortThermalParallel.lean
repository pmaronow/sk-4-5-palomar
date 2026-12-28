module
public import ShortThermalLeafSpine
public import ShortThermalReadTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ}

def parallelShape : CompactShape (Fin 6) :=
  leafSpineShape 0 [2] [1] [3,4,5]

abbrev ParallelOutcome (n : ℕ) := Outcome (Configuration n) parallelShape

def parallelTrialLaw (D : Trial) (ht : 0 < D.ρ) (p q u : Level) :
    Measure (ParallelOutcome D.N) :=
  leafSpineLaw D ht (0 : Fin 6) [2] [1] [3,4,5] p q u

def parallelAnchor (σ : ParallelOutcome n) : Configuration n := σ.1.1.1
def parallelNewQ (σ : ParallelOutcome n) : Configuration n := σ.1.2.1
def parallelNewU (σ : ParallelOutcome n) : Configuration n := σ.1.1.2.1
def parallelB (σ : ParallelOutcome n) : Configuration n := σ.2.1
def parallelC (σ : ParallelOutcome n) : Configuration n := σ.2.2.1
def parallelD (σ : ParallelOutcome n) : Configuration n := σ.2.2.2.1

set_option maxHeartbeats 700000 in
theorem parallelTrialLaw_monomial (D : Trial) (ht : 0 < D.ρ) {p q u : Level}
    (hpq : p ≤ q) (hqu : q ≤ u) (f : Configuration D.N → ℝ)
    (i j b c d : Option (Fin D.N)) :
    (∫ σ, f (parallelAnchor σ) * optionalSpin i (parallelNewQ σ) *
      optionalSpin j (parallelNewU σ) * optionalSpin b (parallelB σ) *
      optionalSpin c (parallelC σ) * optionalSpin d (parallelD σ)
        ∂parallelTrialLaw D ht p q u) =
      ∫ z, f z.2 * physicalOptionalMean D q i z * physicalOptionalMean D u j z *
        physicalOptionalMean D p b z * physicalOptionalMean D p c z *
        physicalOptionalMean D p d z ∂physicalLaw D := by
  let F : Fin 6 → Option (Fin D.N) := ![none,i,j,b,c,d]
  let g : Fin 6 → Configuration D.N → ℝ := fun y => if y=0 then f else optionalSpin (F y)
  have h₀ : g 0 = f := rfl
  have h₁ : g 1 = optionalSpin i := rfl
  have h₂ : g 2 = optionalSpin j := rfl
  have h₃ : g 3 = optionalSpin b := rfl
  have h₄ : g 4 = optionalSpin c := rfl
  have h₅ : g 5 = optionalSpin d := rfl
  have hxU : (0 : Fin 6) ∉ [2] := by decide
  have hxQ : (0 : Fin 6) ∉ [1] := by decide
  have hxP : (0 : Fin 6) ∉ [3,4,5] := by decide
  have h := leafSpineLaw_tensor D ht (0 : Fin 6) [2] [1] [3,4,5] hxU hxQ hxP hpq hqu f F
  change (∫ σ, tensor g parallelShape σ ∂parallelTrialLaw D ht p q u) = _ at h
  calc
    _ = ∫ σ, tensor g parallelShape σ ∂parallelTrialLaw D ht p q u := by
      apply integral_congr_ae
      filter_upwards with σ
      simp only [parallelShape, parallelAnchor, parallelNewQ, parallelNewU, parallelB, parallelC,
        parallelD, leafSpineShape, threeSpineShape, twoSpineShape, leafSideForest,
        tensor, forestTensor, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
        Multiset.prod_zero, mul_one, h₀,h₁,h₂,h₃,h₄,h₅]
      ring
    _ = _ := h.trans <| integral_congr_ae (.of_forall fun z => by
      change (physicalOptionalMean D p b z*(physicalOptionalMean D p c z*
        (physicalOptionalMean D p d z*1)))*(physicalOptionalMean D q i z*1)*
        (physicalOptionalMean D u j z*1)*f z.2 = _
      ring)

def crossMeanRead (D : Trial) (q u : Level) (z : Sample D) : ℝ :=
  (1/(D.N:ℝ)) * ∑ i, meanComponent D q i z * meanComponent D u i z

theorem crossMeanRead_eq_inner (D : Trial) (q u : Level) (ω : Path.Point D) :
    crossMeanRead D q u ω = ⟪Path.x D q ω,Path.x D u ω⟫_ℝ := by
  change _ = ⟪(Real.sqrt (D.N : ℝ))⁻¹ • spinMean D q ω.1,
    (Real.sqrt (D.N : ℝ))⁻¹ • spinMean D u ω.1⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [crossMeanRead, meanComponent, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, one_div]
  exact congrArg ((↑D.N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem crossMeanRead_measurable (D : Trial) (q u : Level) : Measurable (crossMeanRead D q u) :=
  (Finset.measurable_sum _ fun i _ => (meanComponent_measurable D q i).mul
    (meanComponent_measurable D u i)).const_mul _

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

set_option maxHeartbeats 900000 in
theorem parallel_raw_payoff (D : Trial) (ht : 0 < D.ρ) {p q u : Level}
    (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, (overlap D.N (parallelNewQ σ) (parallelNewU σ)-expectedSelfOverlap D q) *
      (overlap D.N (parallelAnchor σ) (parallelC σ) - overlap D.N (parallelD σ) (parallelC σ))
        ∂parallelTrialLaw D ht p q u) =
      ∫ z, (crossMeanRead D q u z-expectedSelfOverlap D q) *
        (overlapRead D p z-selfRead D p z) ∂physicalLaw D := by
  let T := parallelTrialLaw D ht p q u
  let P := physicalLaw D
  let _ : IsProbabilityMeasure T := leafSpineLaw_probability D ht 0 [2] [1] [3,4,5] p q u
  let _ := outcomeSingleton (S := Configuration D.N) parallelShape
  let C := fun (i : Fin D.N) (σ : ParallelOutcome D.N) =>
    Paper.spinSign (parallelNewQ σ i)*Paper.spinSign (parallelNewU σ i)
  let S₁ := fun (j : Fin D.N) (σ : ParallelOutcome D.N) =>
    Paper.spinSign (parallelAnchor σ j)*Paper.spinSign (parallelC σ j)
  let S₂ := fun (j : Fin D.N) (σ : ParallelOutcome D.N) =>
    Paper.spinSign (parallelD σ j)*Paper.spinSign (parallelC σ j)
  let V := fun i z => meanComponent D q i z*meanComponent D u i z
  let U₁ := fun j z => spinComponent D j z*meanComponent D p j z
  let U₂ := fun j z => meanComponent D p j z*meanComponent D p j z
  have vU₁ (j) : Measurable (U₁ j) := (spinComponent_measurable D j).mul (meanComponent_measurable D p j)
  have vU₂ (j) : Measurable (U₂ j) := (meanComponent_measurable D p j).mul (meanComponent_measurable D p j)
  have bU₁ (j) : ∀ z, ‖U₁ j z‖ ≤ 1 := spinProduct_abs_le_one (spinComponent_abs_le D j) (meanComponent_abs_le D p j)
  have bU₂ (j) : ∀ z, ‖U₂ j z‖ ≤ 1 := spinProduct_abs_le_one (meanComponent_abs_le D p j) (meanComponent_abs_le D p j)
  have hMean₁ (j) : (∫ σ, S₁ j σ ∂T) = ∫ z, U₁ j z ∂P := by
    simpa only [S₁, U₁, optionalSpin, physicalOptionalMean, one_mul, mul_one, spinComponent] using
      parallelTrialLaw_monomial D ht hpq hqu (fun σ => Paper.spinSign (σ j)) none none none (some j) none
  have hMean₂ (j) : (∫ σ, S₂ j σ ∂T) = ∫ z, U₂ j z ∂P := by
    simpa only [S₂, U₂, optionalSpin, physicalOptionalMean, one_mul, mul_one, mul_comm] using
      parallelTrialLaw_monomial D ht hpq hqu (fun _ => 1) none none none (some j) (some j)
  have hiV (i) : Integrable (V i) P := by
    exact Integrable.of_bound ((meanComponent_measurable D q i).mul
      (meanComponent_measurable D u i)).aestronglyMeasurable 1 (.of_forall <|
        spinProduct_abs_le_one (meanComponent_abs_le D q i) (meanComponent_abs_le D u i))
  have hm (j) : (∫ σ, S₁ j σ-S₂ j σ ∂T) = ∫ z, U₁ j z-U₂ j z ∂P := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub (Integrable.of_bound (vU₁ j).aestronglyMeasurable 1 (.of_forall (bU₁ j)))
        (Integrable.of_bound (vU₂ j).aestronglyMeasurable 1 (.of_forall (bU₂ j))), hMean₁, hMean₂]
  have hPair₁ (i j) : (∫ σ, C i σ*S₁ j σ ∂T) = ∫ z, V i z*U₁ j z ∂P := by
    have H := parallelTrialLaw_monomial D ht hpq hqu (fun σ => Paper.spinSign (σ j))
      (some i) (some i) none (some j) none
    simp only [optionalSpin, physicalOptionalMean, mul_one] at H
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (H.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · unfold C S₁; ring
    · unfold V U₁ spinComponent; ring
  have hPair₂ (i j) : (∫ σ, C i σ*S₂ j σ ∂T) = ∫ z, V i z*U₂ j z ∂P := by
    have H := parallelTrialLaw_monomial D ht hpq hqu (fun _ => 1) (some i) (some i) none (some j) (some j)
    simp only [optionalSpin, physicalOptionalMean, one_mul, mul_one] at H
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (H.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · unfold C S₂; ring
    · unfold V U₂; ring
  have hPair (i j) : (∫ σ, C i σ*(S₁ j σ-S₂ j σ) ∂T) = ∫ z, V i z*(U₁ j z-U₂ j z) ∂P := by
    simp only [mul_sub]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub ((hiV i).mul_bdd (vU₁ j).aestronglyMeasurable (.of_forall (bU₁ j)))
        ((hiV i).mul_bdd (vU₂ j).aestronglyMeasurable (.of_forall (bU₂ j))), hPair₁, hPair₂]
  have transport := centered_twoAverage_transport (1/(D.N:ℝ)) (expectedSelfOverlap D q)
    C (fun j σ => S₁ j σ-S₂ j σ) V (fun j z => U₁ j z-U₂ j z)
    (fun i => (meanComponent_measurable D q i).mul (meanComponent_measurable D u i))
    (fun j => (vU₁ j).sub (vU₂ j))
    (fun i => spinProduct_abs_le_one (meanComponent_abs_le D q i) (meanComponent_abs_le D u i))
    (fun j => spinDifference_abs_le_two (bU₁ j) (bU₂ j)) hm hPair
  unfold overlap crossMeanRead overlapRead selfRead
  simp only [← mul_sub, ← Finset.sum_sub_distrib, pow_two]
  exact transport

theorem parallel_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p q u : Level}
    (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, (overlap D.N (parallelNewQ σ) (parallelNewU σ)-expectedSelfOverlap D q) *
      (overlap D.N (parallelAnchor σ) (parallelC σ) - overlap D.N (parallelD σ) (parallelC σ))
        ∂parallelTrialLaw D ht p q u) =
      ∫ ω, longitudinalResidual D p ω * (centeredSelf D q ω +
        (Path.law D)[longitudinalResidual D q | Path.past D u] ω) ∂Path.law D := by
  rw [parallel_raw_payoff D ht hpq hqu]
  have hm : Measurable (fun z => (crossMeanRead D q u z-expectedSelfOverlap D q) *
      (overlapRead D p z-selfRead D p z)) :=
    ((crossMeanRead_measurable D q u).sub_const _).mul
      ((overlapRead_measurable D p).sub (selfRead_measurable D p))
  rw [← integralCompletion (physicalLaw D) hm]
  apply integral_congr_ae
  filter_upwards [parallelBranch_read hN ht hqu] with ω hω
  rw [crossMeanRead_eq_inner D q u, overlapRead_eq_inner D p, selfRead_eq_inner D p]
  change ⟪Path.x D q ω,Path.x D u ω⟫_ℝ-expectedSelfOverlap D q =
    centeredSelf D q ω + (Path.law D)[longitudinalResidual D q | Path.past D u] ω at hω
  rw [hω]
  unfold longitudinalResidual direction Path.residual
  simp only [inner_sub_right]
  ring

end
end SKSharp.Thermal
