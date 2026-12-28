module
public import WeakClock
public import ShortThermalRetainedRun
public import ShortThermalRetainedTable
public import ShortThermalWeightedTrace

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem retainedStarRaw_eq (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    retainedStarRaw D p H = retainedPairSum ((freeMeasure D).restrict (Ioi p)) (cdf D p) (retainedC₂ D p)
      (retainedC₁ D p) (retainedLong D p H) (retainedC₀ D p) (retainedTrace D p H) := by
  let ν := (freeMeasure D).restrict (Ioi p)
  let a := cdf D p
  let F (i j : Fin 5) (U V : Option Level) := starWeightedCharge D p (twoRootOptions i j U V) i j H
  let E (U : Option Level) := retainedExtraTable (retainedC₁ D p) (retainedLong D p H) (retainedC₀ D p) U
  let P (U V : Option Level) := retainedPairTable (retainedC₂ D p) (retainedC₁ D p) (retainedLong D p H)
    (retainedC₀ D p) (retainedTrace D p H) U V
  have he (i : Fin 4) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) : F i.castSucc 4 U none = E U i :=
    starWeightedCharge_extraTable D h p U hU H i
  have hp (i j : Fin 4) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) :
      (if j=i then 0 else signedArm ν (fun V => F i.castSucc j.castSucc U V)) = signedArm ν (fun V => P U V i j) := by
    by_cases hji : j=i
    · subst j
      rw [ite_eq_left rfl]
      have h0 : (fun V => P U V i i) = fun _ => 0 := by
        funext V
        fin_cases i <;> rfl
      rw [h0,signedArm_zero]
    · rw [ite_eq_right hji]
      exact signedArm_tail_congr D p _ _ fun V hV =>
        starWeightedCharge_pairTable D h hN ht p U V hU hV hH hC hHb i j (Ne.symm hji)
  unfold retainedStarRaw retainedPairSum
  have haa : -3*cdf D p = -(3*cdf D p) := by ring
  simp only [haa,sub_eq_add_neg,neg_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply signedArm_tail_congr D p
    intro U hU
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => hp i j U hU)
    · exact congrArg (fun t => -(3*a*t)) (he i U hU)
  · congr 1
    apply congrArg (3*a * ·)
    apply Finset.sum_congr rfl
    intro i _
    exact signedArm_tail_congr D p _ _ (he i)

def retainedLocalPrice (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  signedArm ((freeMeasure D).restrict (Ioi p)) (fun U =>
    (∫ x, Paper.parisiHessian (thermalBeta D) (imageProfile D) (varianceMap D p,x)*
        (retainedDouble D p U x-2*(retainedMag D p x)^2) ∂retainedLaw D p) * retainedLong D p H U +
    (∫ x, (retainedMag D p x)^2*(retainedDouble D p U x-(retainedMag D p x)^2) ∂retainedLaw D p) *
    (∫ z, H z*((1/(D.N:ℝ))^2 * Matrix.trace (spinHessian D p z.1 *
      Matrix.of (armCovariance D p (retainedClip p U) z))) ∂physicalLaw D))

theorem run_current_retained_exact (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (νnoAtom : ∀ q, freeMeasure D {q} = 0) {p : Level} (hp : p < 1)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    CompactTree.run (.ofFree D.s (freeMeasure D)) p [4,5] (observedFour p)
      (retainedSplitTest p 4 5 (prefixSixNameThermalCharge D h ht p (H ∘ standardSKMarkedCompression))) =
        2*retainedLocalPrice D p H := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  rw [run_current_retained D h hN ht νnoAtom hp H hH, retainedStarRaw_eq D h hN ht p hH hC hHb]
  have hn : ((freeMeasure D).restrict (Ioi p)).real univ = 1-cdf D p := by
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,freeMeasure_tailMass]
  rw [retainedPairSum_collapse _ (cdf D p) hn _ _ _ _ _ (retainedC₂_section D h p) (retainedC₁_section D h p)
    (retainedLong_section D hN ht p hH hC hHb) (retainedTrace_section D hN ht p hH hC hHb)]
  unfold retainedLocalPrice
  simp_rw [retainedActiveLong_native D h p,retainedTraceCoeff_native D h p,retainedTrace_signed D hN ht p _ hH hC hHb]

end
end SKSharp.Thermal
