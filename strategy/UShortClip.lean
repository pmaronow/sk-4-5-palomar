module
public import UClippedPhysical
public import UActualMoments
public import SKPortable.W.K_III_clip_recovery_ea1efa08a1c4.Main
public import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

def pairClipAt (D : Trial) (H : ℝ) (q : Level) (z : Sample D) : ℝ :=
  ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
    jointSpinWeight D q z σ*jointSpinWeight D q z τ*
      SKUpper.clip H (overlap D.N σ τ-expectedSelfOverlap D q)

def clipMeanAt (D : Trial) (H : ℝ) (q : Level) : ℝ := ∫ z, pairClipAt D H q z ∂physicalLaw D

def projectedClipAt (D : Trial) (H : ℝ) (q : Level) (z : Sample D) : ℝ :=
  pairClipAt D H q z-clipMeanAt D H q

def centeredPairClipAt (D : Trial) (H : ℝ) (q : Level) (σ τ : Configuration D.N) : ℝ :=
  SKUpper.clip H (overlap D.N σ τ-expectedSelfOverlap D q)-clipMeanAt D H q

def clippedCovarianceAt (D : Trial) (H : ℝ) (p q : Level) : ℝ :=
  ∫ z, centeredSelf D p z * projectedClipAt D H q z ∂physicalLaw D

def clipTailAt (D : Trial) (H : ℝ) (q : Level) : ℝ :=
  ∫ z, if H/2 < |centeredSelf D q z| then centeredSelf D q z^2 else 0 ∂physicalLaw D

theorem jointSpinVersion : JointSpinVersionStatement :=
  SKUpper.jointSpinVersion_of_shiftedRestart SKUpper.shiftedRestartSpinContinuity_of_deps

theorem pairClipAt_joint (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) :
    Measurable (fun z : Level × Sample D => pairClipAt D H z.1 z.2) := by
  unfold pairClipAt
  refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
  exact (((jointSpinVersion D hρ).1 σ).mul ((jointSpinVersion D hρ).1 τ)).mul
    ((clip_cont H).measurable.comp (measurable_const.sub ((mE D).comp measurable_fst)))

theorem pairClipAt_abs_le (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (z : Sample D) :
    |pairClipAt D H q z| ≤ H :=
  abs_wsum_le _ (w_nonneg D q z) (w_sum D q z) _ _ fun _σ _τ => clip_abs _ _ hH

theorem clipMeanAt_measurable (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) :
    Measurable (clipMeanAt D H) := mint D (pairClipAt_joint D hρ H)

theorem projectedClipAt_joint (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) :
    Measurable (fun z : Level × Sample D => projectedClipAt D H z.1 z.2) :=
  (pairClipAt_joint D hρ H).sub ((clipMeanAt_measurable D hρ H).comp measurable_fst)

theorem projectedClipAt_abs_le (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (z : Sample D) :
    |projectedClipAt D H q z| ≤ 2*H := by
  unfold projectedClipAt
  refine (abs_sub _ _).trans ?_
  have hm : |clipMeanAt D H q| ≤ H := absint_le D H (pairClipAt_abs_le D hH q)
  linarith only [hm,pairClipAt_abs_le D hH q z]

private theorem paired_integral_measurable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : X → Ω → ℝ)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B)) :
    Measurable (fun z : X × X => ∫ x, A z.1 x*B z.2 x ∂P) := by
  let a : (X × X) × Ω → X × Ω := fun x => (x.1.1,x.2)
  let b : (X × X) × Ω → X × Ω := fun x => (x.1.2,x.2)
  have ha : Measurable a := measurable_fst.fst.prodMk measurable_snd
  have hb : Measurable b := measurable_fst.snd.prodMk measurable_snd
  have hF : Measurable (fun x : (X × X) × Ω => A x.1.1 x.2*B x.1.2 x.2) :=
    (hA.comp ha).mul (hB.comp hb)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

theorem clippedCovarianceAt_measurable (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) :
    Measurable (fun z : Level × Level => clippedCovarianceAt D H z.1 z.2) := by
  let _ := P_prob D
  exact paired_integral_measurable (physicalLaw D) (centeredSelf D) (projectedClipAt D H)
    (actualCenteredSelf_joint D) (projectedClipAt_joint D hρ H)

theorem clipTailAt_measurable (D : Trial) (H : ℝ) : Measurable (clipTailAt D H) := by
  let f (x : Level × Sample D) :=
    if H/2 < |centeredSelf D x.1 x.2| then centeredSelf D x.1 x.2^2 else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_lt measurable_const (actualCenteredSelf_joint D).abs)
    ((actualCenteredSelf_joint D).pow_const 2) measurable_const
  exact mint D hf

theorem clipTailAt_nonneg (D : Trial) (H : ℝ) (q : Level) : 0 ≤ clipTailAt D H q :=
  integral_nonneg fun _ => by split_ifs <;> positivity

theorem clipTailAt_integrable (D : Trial) (H : ℝ) (η : Measure Level) [IsFiniteMeasure η] :
    Integrable (clipTailAt D H) η := by
  apply intQ (clipTailAt_measurable D H) 1
  intro q
  apply absint_le
  intro z
  split_ifs
  · rw [← sq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z)
  · simp

set_option maxHeartbeats 950000 in
theorem variance_le_diagonal_clip (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    varianceIntegrand D q ≤ clippedCovarianceAt D H q q + 2*physicalThermalSquare D q + 2*clipTailAt D H q := by
  suffices hh : (∫ z, centeredSelf D q z^2 ∂physicalLaw D) - clippedCovarianceAt D H q q ≤
      2*physicalThermalSquare D q + 2*clipTailAt D H q by
    change (∫ z, centeredSelf D q z^2 ∂physicalLaw D) ≤ _
    linarith only [hh]
  unfold clipTailAt
  let _ := P_prob D
  let T := H
  have hT : 0 ≤ T := hH
  have mpcq : Measurable (pairClipAt D H q) := mfix (pairClipAt_joint D hρ H) q
  have mGq := mfix (mG D jointSpinVersion hρ) q
  have hcpc : Integrable (fun z => centeredSelf D q z * pairClipAt D H q z) (physicalLaw D) :=
    intP D ((mcq D q).mul mpcq) (1 * T) fun z => by
      rw [abs_mul]
      exact mul_le_mul (c_abs D q z) (pairClipAt_abs_le D hH q z) (abs_nonneg _) zero_le_one
  have hc2 : Integrable (fun z => centeredSelf D q z ^ 2) (physicalLaw D) :=
    intP D ((mcq D q).pow_const 2) 1 fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := abs_le.mp (c_abs D q z)
      nlinarith
  have hCv : clippedCovarianceAt D H q q = ∫ z, centeredSelf D q z * pairClipAt D H q z ∂physicalLaw D := by
    unfold clippedCovarianceAt projectedClipAt
    simp only [mul_sub]
    rw [integral_sub hcpc ((c_int D q).mul_const _), integral_mul_const, c_mean, zero_mul,
      sub_zero]
  have mite : Measurable (fun z => if T / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2
      else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (mcq D q).abs) ((mcq D q).pow_const 2)
      measurable_const
  have hite : Integrable (fun z => if T / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2
      else 0) (physicalLaw D) :=
    intP D mite 1 fun z => by
      have := abs_le.mp (c_abs D q z)
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
      · simp
  have hGi : Integrable (fun z => ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
      (QuantitativePaper.overlap D.N σ τ - selfOverlap D q z)^2) (physicalLaw D) :=
    intP D mGq 4 fun z =>
      abs_wsum_le _ (w_nonneg D q z) (w_sum D q z) _ _ fun σ τ => ov_S_sq D q z σ τ
  rw [hCv, ← integral_sub hc2 hcpc, thermal_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hGi.const_mul 2) (hite.const_mul 2)]
  · refine integral_mono_ae (hc2.sub hcpc) ((hGi.const_mul _).add (hite.const_mul _)) ?_
    filter_upwards [w_mean D hρ q] with z hz
    have hS := self_eq D q z hz
    have h := clip_alg SKPortable.W.K_III_clip_recovery_ea1efa08a1c4.main (jointSpinWeight D q z) (w_nonneg D q z) (w_sum D q z)
      (QuantitativePaper.overlap D.N) (expectedSelfOverlap D q) T (selfOverlap D q z) hT hS
    have e : (if T / 2 < |centeredSelf D q z| then 2 * centeredSelf D q z ^ 2 else 0) =
        2 * (if T / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2 else 0) := by
      split_ifs <;> simp
    rw [← e]
    refine le_of_eq_of_le ?_ (h.trans_eq rfl)
    unfold centeredSelf pairClipAt
    ring

end
end SKSharp.UpperFlank
