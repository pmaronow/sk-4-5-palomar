module
public import EnergyThermalRankCutoff

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem cutoffMeasure_integrable (D : Trial) {v : ℝ} (hv : 0 < v) {f : Level → ℝ}
    (hi : IntegrableOn f (cutoffBand v) (freeMeasure D)) : Integrable f (thermalCutoffMeasure D v) := by
  let ν := (freeMeasure D).restrict (cutoffBand v)
  let a := fun p : Level => ENNReal.ofReal (weight v p)
  have hW := (thermalWeight_continuous hv).measurable
  have ha : Measurable a := ENNReal.measurable_ofReal.comp hW
  have ha' : ∀ᵐ p ∂ν, a p < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hZ (p : Level) : (a p).toReal = weight v p := ENNReal.toReal_ofReal (thermalWeight_bound hv p).1
  change Integrable f (ν.withDensity a)
  apply (integrable_withDensity_iff_integrable_smul' ha ha').mpr
  simp only [hZ,smul_eq_mul]
  exact hi.bdd_mul (c:=1/v^2) hW.aestronglyMeasurable
    (.of_forall fun p => (Real.norm_of_nonneg (thermalWeight_bound hv p).1).trans_le (thermalWeight_bound hv p).2)

theorem meanV_eq_trace (D : Trial) (q : Level) :
    (∫ ω, SKSharp.Energy.V D q ω ∂Path.law D) = meanCovarianceSquare D q := by
  simp_rw [SKSharp.Energy.V_eq]
  have hF (i j : Fin D.N) := spinCovariance_entry_measurable D q i j
  have hm : Measurable (fun ω : Sample D =>
      Matrix.trace (spinCovariance D q ω.1*spinCovariance D q ω.1)/(D.N:ℝ)^2) := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    exact (Finset.measurable_sum _ (fun i _ =>
      Finset.measurable_sum _ (fun j _ => (hF i j).mul (hF j i)))).div_const _
  rw [integralCompletion _ hm,integral_div]
  rfl

theorem cutoffMeasure_V_majorant (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {v A C : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hν : CutoffMassBound (freeMeasure D) v C) (hCDF : ∀ q ∈ cutoffBand v, A*(q:ℝ) ≤ cdf D q) :
    Moving.Majorant (thermalCutoffMeasure D v) (fun p : Level => ∫ ω, SKSharp.Energy.V D p ω ∂Path.law D)
      (((16/clockMass D.N D.β D.ρ)/A^2*(2*C/v))/v^2) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hT : ∀ᵐ q ∂(freeMeasure D).restrict (cutoffBand v),
      meanHessianSquare D q ≤ 16/clockMass D.N D.β D.ρ :=
    ae_mono Measure.restrict_le_self (meanHessianSquare_ae_le_of_clock D ht clock hAtom)
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity [D.timeRange.1]
  have hV := bandTransverse_of_slope D hN ht hv hv₁ hA hC (by positivity) hν hCDF hT
  have hi := (meanCovarianceSquare_integrable D hN ht (ν:=freeMeasure D)).integrableOn (s:=cutoffBand v)
  have h0 : ∀ p, 0 ≤ meanCovarianceSquare D p := fun p => (traceChain D hN ht p).2.1
  refine ⟨meanCovarianceSquare D,cutoffMeasure_integrable D hv hi,cutoffMeasure_bound D hv hi (.of_forall h0) hV,?_⟩
  exact .of_forall fun p => ⟨h0 p,(meanV_eq_trace D p).le⟩

theorem cutoffMeasure_fourth_majorant (D : Trial) (ht : 0 < D.ρ) {v B : ℝ}
    (hv : 0 < v) {c : Level → ℝ} (hc : Measurable c) (hc₁ : ∀ q, 1 ≤ c q)
    (hcEq : ∀ q ∈ cutoffBand v, c q = 1) (hB : rankFourthIntegral D c ≤ B) :
    Moving.Majorant (thermalCutoffMeasure D v) (fourthReplica D) (B/v^2) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hi := (centered_replicaMoment_integrable D ht 4).integrableOn (s:=cutoffBand v)
  have hRi := rankFourthIntegrable D ht hc hc₁
  have hR₀ (q : Level) : 0 ≤ (c q)⁻¹*fourthReplica D q := by
    exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hc₁ q))) (integral_nonneg fun _ => by positivity)
  have he : (∫ q in cutoffBand v, fourthReplica D q ∂freeMeasure D) =
      ∫ q in cutoffBand v, (c q)⁻¹*fourthReplica D q ∂freeMeasure D := by
    apply setIntegral_congr_fun (cutoffBand_measurable _)
    intro q hq
    simp only [hcEq q hq,inv_one,one_mul]
  have hf : (∫ q in cutoffBand v, fourthReplica D q ∂freeMeasure D) ≤ B :=
    he.trans_le ((setIntegral_le_integral hRi (.of_forall hR₀)).trans hB)
  have h₀ (q : Level) : 0 ≤ fourthReplica D q := integral_nonneg fun _ => by positivity
  exact ⟨fourthReplica D,cutoffMeasure_integrable D hv hi,cutoffMeasure_bound D hv hi (.of_forall h₀) hf,
    .of_forall fun q => ⟨h₀ q,le_rfl⟩⟩

theorem cutoffMeasure_longitudinal_majorant (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ} (hv : 0 < v) :
    Moving.Majorant (thermalCutoffMeasure D v) (longitudinal D)
      (cutoffEnergy D (freeMeasure D) v/v^2) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let hi : IntegrableOn (longitudinal D) (cutoffBand v) (freeMeasure D) :=
    integrableOn_of_abs_bound (K:=4) (cutoffBand_measurable _) (native_longitudinal_continuous D hN ht).measurable
      (fun q _ => (abs_of_nonneg (native_longitudinal_nonneg D q)).trans_le (native_longitudinal_le_four D q))
  exact ⟨longitudinal D,cutoffMeasure_integrable D hv hi,cutoffMeasure_longitudinal_le D hN ht hv,
    .of_forall fun q => ⟨native_longitudinal_nonneg D q,le_rfl⟩⟩

theorem actualRankCutoffResidual (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {v A C B K L : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hν : CutoffMassBound (freeMeasure D) v C) (hcdf : ∀ q ∈ cutoffBand v, A*(q:ℝ) ≤ cdf D q)
    {c g : Level → ℝ} (R : RankTest D c g K L) (hBase : ∀ p ∈ cutoffBand v, g p = 0)
    (hFour : rankFourthIntegral D c ≤ B) :
    let m := (thermalCutoffMeasure D v).real univ
    let T := ((16/clockMass D.N D.β D.ρ)/A^2*(2*C/v))/v^2
    let G := integratedRankPaid D c m (B/v^2)
    Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
      (fun p : Level => weight v p*|longitudinal D p-incidentVariance D/2*ordinaryRun D clock ht.1 p|)
      (rankUnitError D n L T m G+(rankUnitSlope D L G/v)*√(cutoffEnergy D (freeMeasure D) v)) := by
  intro m T G
  let χ := thermalCutoffMeasure D v
  let _ : IsFiniteMeasure χ := thermalCutoffMeasure_finite D hv
  have hN' : 2 ≤ D.N := by rw [hN]; omega
  have hL : 0 ≤ L := (integral_nonneg R.nonneg).trans R.price
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by unfold clockMass fieldSpeed; positivity [D.timeRange.1]
  have hT : 0 ≤ T := by unfold T; positivity
  have hB : ∀ᵐ p ∂χ, g p = 0 := cutoffMeasure_ae_of_band D hv
    ((ae_restrict_mem (μ:=freeMeasure D) (cutoffBand_measurable v)).mono hBase)
  have hData : ∀ᵐ p ∂χ, p ∈ freeSupport D := cutoffMeasure_ae_of_band D hv
    (ae_mono Measure.restrict_le_self (show ∀ᵐ p ∂freeMeasure D, p ∈ freeSupport D from Measure.support_mem_ae))
  have hV := cutoffMeasure_V_majorant D hN' ht.1 clock hAtom hv hv₁ hA hC hν hcdf
  have hJ := cutoffMeasure_longitudinal_majorant D hN' ht.1 hv
  have h₄ := cutoffMeasure_fourth_majorant D ht.1 hv R.cont.measurable (R.one_le D)
    (fun p hp => (R.eqn p).trans (by rw [hBase p hp,add_zero])) hFour
  have h := rank_four_integral D hn hN ht clock hAtom (χ:=χ) (s:=id) R hB hV hJ hData h₄
  change Moving.Majorant χ (fun p : Level => |longitudinal D p-incidentVariance D/2*ordinaryRun D clock ht.1 p|)
    (rankFourError D n L T (cutoffEnergy D (freeMeasure D) v/v^2) m G) at h
  have hI : 0 ≤ cutoffEnergy D (freeMeasure D) v := integral_nonneg fun _ => sq_nonneg _
  have hi : 0 ≤ cutoffEnergy D (freeMeasure D) v/v^2 := by positivity
  have hr := (h.enlarge (rank_four_affine D n hL hT hi measureReal_nonneg G)).unweight
    (thermalWeight_continuous hv).measurable (fun p => (thermalWeight_bound hv p).1)
  refine hr.enlarge (le_of_eq ?_)
  rw [Real.sqrt_div hI,Real.sqrt_sq hv.le]
  ring

end
end SKSharp.Thermal
