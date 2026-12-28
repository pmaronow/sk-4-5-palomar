module
public import ShortThermalParallel
public import ShortThermalEarlyRead
public import ShortThermalPayoffTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ}

def earlySide (isNew : Bool) : List (Fin 6) := if isNew then [2] else []

def earlyShape (isNew : Bool) : CompactShape (Fin 6) :=
  leafSpineShape 0 (earlySide isNew) [3,4,5] [1]

abbrev EarlyOutcome (n : ℕ) (isNew : Bool) := Outcome (Configuration n) (earlyShape isNew)

def earlyTrialLaw (D : Trial) (ht : 0 < D.ρ) (isNew : Bool) (p q u : Level) :
    Measure (EarlyOutcome D.N isNew) :=
  leafSpineLaw D ht (0 : Fin 6) (earlySide isNew) [3,4,5] [1] p q u

def earlyAnchor {isNew : Bool} (σ : EarlyOutcome n isNew) : Configuration n := σ.1.1.1
def earlyB {isNew : Bool} (σ : EarlyOutcome n isNew) : Configuration n := σ.1.2.1
def earlyC {isNew : Bool} (σ : EarlyOutcome n isNew) : Configuration n := σ.1.2.2.1
def earlyD {isNew : Bool} (σ : EarlyOutcome n isNew) : Configuration n := σ.1.2.2.2.1
def earlyExterior {isNew : Bool} (σ : EarlyOutcome n isNew) : Configuration n := σ.2.1

def earlyEndpoint : (isNew : Bool) → EarlyOutcome n isNew → Configuration n
  | false, σ => earlyAnchor σ
  | true, σ => σ.1.1.2.1

def earlyEndpointRead (D : Trial) (isNew : Bool) (u : Level) (i : Option (Fin D.N))
    (z : Sample D) : ℝ :=
  if isNew then physicalOptionalMean D u i z else optionalSpin i z.2

set_option maxHeartbeats 900000 in
theorem earlyTrialLaw_monomial (D : Trial) (ht : 0 < D.ρ) (isNew : Bool) {p q u : Level}
    (hpq : p ≤ q) (hqu : q ≤ u) (f : Configuration D.N → ℝ)
    (i j b c d : Option (Fin D.N)) :
    (∫ σ, f (earlyAnchor σ) * optionalSpin i (earlyExterior σ) *
      optionalSpin j (earlyEndpoint isNew σ) * optionalSpin b (earlyB σ) *
      optionalSpin c (earlyC σ) * optionalSpin d (earlyD σ) ∂earlyTrialLaw D ht isNew p q u) =
      ∫ z, f z.2 * physicalOptionalMean D p i z * earlyEndpointRead D isNew u j z *
        physicalOptionalMean D q b z * physicalOptionalMean D q c z *
        physicalOptionalMean D q d z ∂physicalLaw D := by
  let F : Fin 6 → Option (Fin D.N) := ![none,i,j,b,c,d]
  have hxQ : (0 : Fin 6) ∉ [3,4,5] := by decide
  have hxP : (0 : Fin 6) ∉ [1] := by decide
  let g₀ : Configuration D.N → ℝ := fun σ => f σ * optionalSpin j σ
  let g : Fin 6 → Configuration D.N → ℝ :=
    fun y => if y=0 then (if isNew then f else g₀) else optionalSpin (F y)
  have h₀ : g 0 = (if isNew then f else g₀) := ite_eq_left rfl
  have h₁ : g 1 = optionalSpin i := rfl
  have h₂ : g 2 = optionalSpin j := rfl
  have h₃ : g 3 = optionalSpin b := rfl
  have h₄ : g 4 = optionalSpin c := rfl
  have h₅ : g 5 = optionalSpin d := rfl
  have hxU : (0 : Fin 6) ∉ earlySide isNew := by cases isNew <;> decide
  have h := leafSpineLaw_tensor D ht (0 : Fin 6) (earlySide isNew) [3,4,5] [1] hxU hxQ hxP hpq hqu
    (if isNew then f else g₀) F
  change (∫ σ, tensor g (earlyShape isNew) σ ∂earlyTrialLaw D ht isNew p q u) = _ at h
  calc
    _ = ∫ σ, tensor g (earlyShape isNew) σ ∂earlyTrialLaw D ht isNew p q u := by
      apply integral_congr_ae
      filter_upwards with σ
      cases isNew
      · change _ = tensor g (leafSpineShape 0 [] [3,4,5] [1]) σ
        simp only [earlyAnchor, earlyExterior, earlyB, earlyC, earlyD, earlyEndpoint,
          leafSpineShape, threeSpineShape, twoSpineShape, Bool.false_eq_true, ↓reduceIte,
          leafSideForest, tensor, forestTensor, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
          Multiset.prod_zero, mul_one, h₀,h₁,h₃,h₄,h₅, g₀]
        ring
      · change _ = tensor g (leafSpineShape 0 [2] [3,4,5] [1]) σ
        simp only [earlyAnchor, earlyExterior, earlyB, earlyC, earlyD, earlyEndpoint,
          leafSpineShape, threeSpineShape, twoSpineShape, ↓reduceIte,
          leafSideForest, tensor, forestTensor, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
          Multiset.prod_zero, mul_one, h₀,h₁,h₂,h₃,h₄,h₅]
        ring
    _ = _ := h.trans <| integral_congr_ae (.of_forall fun z => by
      cases isNew
      · change (physicalOptionalMean D p i z*1) *
          (physicalOptionalMean D q b z*(physicalOptionalMean D q c z*(physicalOptionalMean D q d z*1))) *
          1 * (f z.2*optionalSpin j z.2) = _
        rw [show earlyEndpointRead D false u j z = optionalSpin j z.2 from rfl]
        ring
      · change (physicalOptionalMean D p i z*1) *
          (physicalOptionalMean D q b z*(physicalOptionalMean D q c z*(physicalOptionalMean D q d z*1))) *
          (physicalOptionalMean D u j z*1) * f z.2 = _
        rw [show earlyEndpointRead D true u j z = physicalOptionalMean D u j z from rfl]
        ring)

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def earlyRead (D : Trial) (isNew : Bool) (p u : Level) (z : Sample D) : ℝ :=
  if isNew then crossMeanRead D p u z else overlapRead D p z

theorem earlyRead_measurable (D : Trial) (isNew : Bool) (p u : Level) :
    Measurable (earlyRead D isNew p u) := by
  cases isNew
  · exact overlapRead_measurable D p
  · exact crossMeanRead_measurable D p u

set_option maxHeartbeats 950000 in
theorem early_raw_payoff (D : Trial) (ht : 0 < D.ρ) (isNew : Bool) {p q u : Level}
    (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, (overlap D.N (earlyExterior σ) (earlyEndpoint isNew σ)-expectedSelfOverlap D p) *
      (overlap D.N (earlyAnchor σ) (earlyC σ) - overlap D.N (earlyD σ) (earlyC σ))
      ∂earlyTrialLaw D ht isNew p q u) =
      ∫ z, (earlyRead D isNew p u z-expectedSelfOverlap D p) *
        (overlapRead D q z-selfRead D q z) ∂physicalLaw D := by
  let T := earlyTrialLaw D ht isNew p q u
  let P := physicalLaw D
  let _ : IsProbabilityMeasure T := leafSpineLaw_probability D ht 0 (earlySide isNew) [3,4,5] [1] p q u
  let _ := outcomeSingleton (S := Configuration D.N) (earlyShape isNew)
  let jRead := fun (i : Fin D.N) (z : Sample D) => earlyEndpointRead D isNew u (some i) z
  let U := fun i z => meanComponent D p i z * jRead i z
  let V₁ := fun j z => spinComponent D j z*meanComponent D q j z
  let V₂ := fun j z => meanComponent D q j z*meanComponent D q j z
  have jReadM (i) : Measurable (jRead i) := by
    cases isNew
    · exact spinComponent_measurable D i
    · exact meanComponent_measurable D u i
  have jReadB (i) : ∀ z, ‖jRead i z‖ ≤ 1 := by
    cases isNew
    · exact spinComponent_abs_le D i
    · exact meanComponent_abs_le D u i
  have hEmpty (z : Sample D) : earlyEndpointRead D isNew u none z = 1 := by
    cases isNew <;> rfl
  have hMean₁ (k) : (∫ σ, spinProduct earlyAnchor earlyC k σ ∂T) = ∫ z, V₁ k z ∂P := by
    simpa only [spinProduct, V₁, optionalSpin, physicalOptionalMean, hEmpty, one_mul, mul_one,
      spinComponent] using
      earlyTrialLaw_monomial D ht isNew hpq hqu (fun σ => Paper.spinSign (σ k)) none none none (some k) none
  have hMean₂ (k) : (∫ σ, spinProduct earlyD earlyC k σ ∂T) = ∫ z, V₂ k z ∂P := by
    simpa only [spinProduct, V₂, optionalSpin, physicalOptionalMean, hEmpty, one_mul, mul_one,
      mul_comm] using
      earlyTrialLaw_monomial D ht isNew hpq hqu (fun _ => 1) none none none (some k) (some k)
  have hPair₁ (i k) :
      (∫ σ, spinProduct earlyExterior (earlyEndpoint isNew) i σ*spinProduct earlyAnchor earlyC k σ ∂T) =
        ∫ z, U i z*V₁ k z ∂P := by
    have H := earlyTrialLaw_monomial D ht isNew hpq hqu (fun σ => Paper.spinSign (σ k))
      (some i) (some i) none (some k) none
    simp only [optionalSpin, physicalOptionalMean, mul_one] at H
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (H.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · unfold spinProduct; ring
    · unfold U V₁ jRead spinComponent; ring
  have hPair₂ (i k) :
      (∫ σ, spinProduct earlyExterior (earlyEndpoint isNew) i σ*spinProduct earlyD earlyC k σ ∂T) =
        ∫ z, U i z*V₂ k z ∂P := by
    have H := earlyTrialLaw_monomial D ht isNew hpq hqu (fun _ => 1) (some i) (some i) none (some k) (some k)
    simp only [optionalSpin, physicalOptionalMean, one_mul, mul_one] at H
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (H.trans (integral_congr_ae (.of_forall fun z => ?_)))
    · unfold spinProduct; ring
    · unfold U V₂ jRead; ring
  have transport := overlap_payoff_transport (expectedSelfOverlap D p)
    earlyExterior (earlyEndpoint isNew) earlyAnchor earlyC earlyD U V₁ V₂
    (fun i => (meanComponent_measurable D p i).mul (jReadM i))
    (fun k => (spinComponent_measurable D k).mul (meanComponent_measurable D q k))
    (fun k => (meanComponent_measurable D q k).mul (meanComponent_measurable D q k))
    (fun i => spinProduct_abs_le_one (meanComponent_abs_le D p i) (jReadB i))
    (fun k => spinProduct_abs_le_one (spinComponent_abs_le D k) (meanComponent_abs_le D q k))
    (fun k => spinProduct_abs_le_one (meanComponent_abs_le D q k) (meanComponent_abs_le D q k))
    hMean₁ hMean₂ hPair₁ hPair₂
  refine transport.trans <| integral_congr_ae (.of_forall fun z => ?_)
  have e : (1/(D.N:ℝ))*(∑ i, U i z) = earlyRead D isNew p u z := by
    cases isNew
    · simp only [U, jRead, earlyEndpointRead, Bool.false_eq_true, ↓reduceIte,
        optionalSpin, earlyRead, overlapRead, spinComponent]
      exact congrArg ((1/(D.N:ℝ)) * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    · rfl
  change ((1/(D.N:ℝ))*(∑ i, U i z)-expectedSelfOverlap D p) * _ =
    (earlyRead D isNew p u z-expectedSelfOverlap D p) * _
  rw [e]
  simp only [V₁,V₂,overlapRead,selfRead,pow_two]

theorem early_sharedLeaf_payoff (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (isNew : Bool) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ σ, (overlap D.N (earlyExterior σ) (earlyEndpoint isNew σ)-expectedSelfOverlap D p) *
      (overlap D.N (earlyAnchor σ) (earlyC σ) - overlap D.N (earlyD σ) (earlyC σ))
      ∂earlyTrialLaw D ht isNew p q u) =
      residualCovariance D p q q - (if isNew then residualCovariance D p q u else 0) := by
  rw [early_raw_payoff D ht isNew hpq hqu]
  have hm : Measurable (fun z => (earlyRead D isNew p u z-expectedSelfOverlap D p) *
      (overlapRead D q z-selfRead D q z)) :=
    ((earlyRead_measurable D isNew p u).sub_const _).mul
      ((overlapRead_measurable D q).sub (selfRead_measurable D q))
  rw [← integralCompletion (physicalLaw D) hm]
  have lift (ω : Path.Point D) :
      overlapRead D q ω-selfRead D q ω = longitudinalResidual D q ω := by
    rw [overlapRead_eq_inner, selfRead_eq_inner]
    unfold longitudinalResidual direction Path.residual
    rw [inner_sub_right]
  simp_rw [lift]
  cases isNew
  · simp only [earlyRead, Bool.false_eq_true, ↓reduceIte, sub_zero, overlapRead_eq_inner]
    exact earlierOld_endpoint_read hN ht hpq
  · simp only [earlyRead, ↓reduceIte, crossMeanRead_eq_inner]
    exact earlierNew_endpoint_read hN ht hpq hqu

end
end SKSharp.Thermal
