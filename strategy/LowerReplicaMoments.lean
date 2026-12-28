module
public import LowerFourthMoment
public import LowerTopTail
public import UPhysicalRoot
public import SKUpper.Assemblies.II.SpinCovarianceProcess

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal BigOperators

namespace SKSharp
noncomputable section

set_option maxHeartbeats 1200000

theorem centeredOverlap_bound (D : Trial) (q : Level) (z : ForkSample D) :
    |centeredOverlap D q z| ≤ 2 := by
  have hx := abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
  have hg : expectedSelfOverlap D q ∈ Icc 0 1 := vectorMeanOverlap_nonneg_le_one _ _ _ _ _ q
  exact (abs_sub _ _).trans ((add_le_add hx ((abs_of_nonneg hg.1).trans_le hg.2)).trans_eq (by norm_num))

theorem centeredOverlap_measurable (D : Trial) (q : Level) :
    Measurable (centeredOverlap D q) :=
  ((measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
    overlap D.N p.1 p.2)).comp measurable_snd).sub_const (expectedSelfOverlap D q)

theorem replica_centered_second (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ z, centeredOverlap D q z^2 ∂replicaLaw D q) = replicaVariance D q := by
  let P := replicaLaw D q
  let X := centeredOverlap D q
  let g := expectedSelfOverlap D q
  let δ := g-(q:ℝ)
  have : IsProbabilityMeasure P := vectorConditionalReplicaLaw_probability D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hx : Integrable X P := Integrable.of_bound (centeredOverlap_measurable D q).aestronglyMeasurable
    2 (.of_forall (centeredOverlap_bound D q))
  have hx₂ : Integrable (fun z => X z^2) P := Integrable.of_bound
    ((centeredOverlap_measurable D q).pow_const 2).aestronglyMeasurable (2^2)
    (.of_forall fun z => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (centeredOverlap_bound D q z) _)
  have hO : Integrable (fun z : ForkSample D => overlap D.N z.2.1 z.2.2) P := by
    have hm := measurable_of_finite (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)
    exact Integrable.of_bound (hm.comp measurable_snd).aestronglyMeasurable 1
      (.of_forall fun z => abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2)
  have hX : (∫ z, X z ∂P) = 0 := by
    change (∫ z, overlap D.N z.2.1 z.2.2-g ∂P) = 0
    have hOmean : (∫ z : ForkSample D, overlap D.N z.2.1 z.2.2 ∂P) = g :=
      TwoCopy.integral_replicaOverlap_eq_mean D.positiveSize D.profile.val D.β (oldTime D)
        D.s D.positiveBeta.ne' ht q
    rw [integral_sub hO (integrable_const _),hOmean,integral_const,probReal_univ,one_smul,sub_self]
  have h := physicalConditionalReplicaDefect_splitV3 D hρ q
  change (∫ z : ForkSample D, (overlap D.N z.2.1 z.2.2-(q:ℝ))^2 ∂P) =
    replicaVariance D q+δ^2 at h
  have he (z : ForkSample D) : (overlap D.N z.2.1 z.2.2-(q:ℝ))^2 =
      (X z^2+(2*δ)*X z)+δ^2 := by
    unfold X centeredOverlap δ g
    ring
  simp_rw [he] at h
  have hi : Integrable (fun z => X z^2+2*δ*X z) P := hx₂.add (hx.const_mul (2*δ))
  rw [integral_add hi (integrable_const (δ^2)),integral_add hx₂ (hx.const_mul (2*δ)),
    integral_const_mul,hX,mul_zero,add_zero,integral_const,probReal_univ,one_smul] at h
  exact add_right_cancel h

theorem replica_fourth_le (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    {H e : ℝ} (he : (replicaLaw D q).real {z | H < |centeredOverlap D q z|} ≤ e) :
    (∫ z, centeredOverlap D q z^4 ∂replicaLaw D q) ≤ H^2*replicaVariance D q+16*e := by
  let : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  calc
    _ ≤ H^2*(∫ z, centeredOverlap D q z^2 ∂replicaLaw D q)+(2:ℝ)^4*e :=
      LowerTruncation.fourthMoment_le _ _ (centeredOverlap_measurable D q)
        (centeredOverlap_bound D q) he
    _ = _ := by rw [replica_centered_second D hρ]; norm_num

theorem replica_fourth_integral_le (D : Trial) (hρ : 0 < D.ρ)
    {H e : ℝ} (he₀ : 0 ≤ e)
    (he : ∀ᵐ q ∂freeMeasure D, (replicaLaw D q).real {z | H < |centeredOverlap D q z|} ≤ e) :
    (∫ q, ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q ∂freeMeasure D) ≤
      H^2*defect D+16*e := by
  let Q := freeMeasure D
  have : IsFiniteMeasure Q := by unfold Q freeMeasure; infer_instance
  have hI : Integrable (fun q => H^2*replicaVariance D q+16*e) Q :=
    ((replicaVariance_integrable D hρ).const_mul _).add (integrable_const _)
  have hM : Q.real univ ≤ 1 := by
    unfold Q freeMeasure
    rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith only [D.floorRange.1]
  calc
    _ ≤ ∫ q, H^2*replicaVariance D q+16*e ∂Q :=
      integral_mono_of_nonneg (.of_forall fun q => integral_nonneg fun z => by positivity)
        hI (he.mono fun q hq => replica_fourth_le D hρ q hq)
    _ = H^2*(∫ q, replicaVariance D q ∂Q)+Q.real univ*(16*e) := by
      rw [integral_add ((replicaVariance_integrable D hρ).const_mul _) (integrable_const _),
        integral_const_mul,integral_const,smul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (replicaVariance_integral_le_defect D hρ) (sq_nonneg H))
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) he₀) hM)

end
end SKSharp
