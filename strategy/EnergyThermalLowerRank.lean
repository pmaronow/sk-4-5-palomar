module
public import EnergyThermalRankApply
public import WeakClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Heat
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem cutoffMeasure_V_majorant_of_trace (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v A T : ℝ} (hv : 0 < v) (hA : 0 < A)
    (hCDF : ∀ q ∈ cutoffBand v, A*(q:ℝ) ≤ cdf D q)
    (hTrace : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T) :
    Moving.Majorant (thermalCutoffMeasure D v) (fun p : Level => ∫ ω, SKSharp.Energy.V D p ω ∂Path.law D)
      ((T/(A*v)^2)/v^2) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hV := bandTransverse_of_integratedTrace D hN ht hv hA hCDF hTrace
  have hi := (meanCovarianceSquare_integrable D hN ht (ν:=freeMeasure D)).integrableOn (s:=cutoffBand v)
  have h0 : ∀ p, 0 ≤ meanCovarianceSquare D p := fun p => (traceChain D hN ht p).2.1
  refine ⟨meanCovarianceSquare D,cutoffMeasure_integrable D hv hi,cutoffMeasure_bound D hv hi (.of_forall h0) hV,?_⟩
  exact .of_forall fun p => ⟨h0 p,(meanV_eq_trace D p).le⟩

theorem actualRankCutoffResidual_of_trace (D : Trial) {n : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {v A B K L T₀ : ℝ} (hv : 0 < v) (hA : 0 < A)
    (hcdf : ∀ q ∈ cutoffBand v, A*(q:ℝ) ≤ cdf D q)
    (hTrace : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T₀)
    {c g : Level → ℝ} (R : RankTest D c g K L) (hBase : ∀ p ∈ cutoffBand v, g p = 0)
    (hFour : rankFourthIntegral D c ≤ B) :
    let m := (thermalCutoffMeasure D v).real univ
    let T := (T₀/(A*v)^2)/v^2
    let G := integratedRankPaid D c m (B/v^2)
    Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
      (fun p : Level => weight v p*|longitudinal D p-incidentVariance D/2*ordinaryRun D clock ht.1 p|)
      (rankUnitError D n L T m G+(rankUnitSlope D L G/v)*√(cutoffEnergy D (freeMeasure D) v)) := by
  intro m T G
  let χ := thermalCutoffMeasure D v
  let _ : IsFiniteMeasure χ := thermalCutoffMeasure_finite D hv
  have hN' : 2 ≤ D.N := by rw [hN]; omega
  have hL : 0 ≤ L := (integral_nonneg R.nonneg).trans R.price
  have hT₀ : 0 ≤ T₀ := (integral_nonneg (meanHessianSquare_nonneg D)).trans hTrace
  have hT : 0 ≤ T := by unfold T; positivity
  have hB : ∀ᵐ p ∂χ, g p = 0 := cutoffMeasure_ae_of_band D hv
    ((ae_restrict_mem (μ:=freeMeasure D) (cutoffBand_measurable v)).mono hBase)
  have hData : ∀ᵐ p ∂χ, p ∈ freeSupport D := cutoffMeasure_ae_of_band D hv
    (ae_mono Measure.restrict_le_self (show ∀ᵐ p ∂freeMeasure D, p ∈ freeSupport D from Measure.support_mem_ae))
  have hV := cutoffMeasure_V_majorant_of_trace D hN' ht.1 hv hA hcdf hTrace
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

theorem actualRankCutoffResidual_span_le_thermalCost (D : Trial) {n : ℕ}
    (hn : 0 < n) (hN : D.N=n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hAtom : ∀ q, freeMeasure D {q} = 0)
    {v A C β₀ K : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hCDF : ∀ q ∈ cutoffBand v, A*(q:ℝ) ≤ cdf D q)
    (hNv : (D.N:ℝ)⁻¹ ≤ v) (hM : clockMass D.N D.β D.ρ ≤ (D.N:ℝ)*v)
    (hα : incidentVariance D ∈ Icc 0 (β₀^2)) (hSpeed : scalarSpeed D ≤ β₀^2) (hβ : D.β^2 ≤ β₀^2)
    {c g : Level → ℝ} (R : RankTest D c g K 2) (hBase : ∀ p ∈ cutoffBand v, g p = 0)
    (hTrace : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤
      (32*C*v)/clockMass D.N D.β D.ρ)
    (hFour : rankFourthIntegral D c ≤ v^3/clockMass D.N D.β D.ρ) :
    let M := clockMass D.N D.β D.ρ
    Moving.Majorant ((freeMeasure D).restrict (cutoffBand v))
      (fun p : Level => weight v p*|longitudinal D p-incidentVariance D/2*ordinaryRun D clock ht.1 p|)
      (thermalRankEConstant β₀ A C/(M*v)+(thermalRankLConstant β₀*√(1/(M*v)))*
        √(cutoffEnergy D (freeMeasure D) v)) := by
  intro M
  have hM₀ := Energy.clockMass_pos D ht.1
  have hG := thermal_rankPaid_le D hv hv₁ hM₀ hM hNv hα hFour
  have hp := thermalRankResidual_prices D hN hv hv₁ hM₀ hM hA hC hSpeed hβ hG
  have hh := actualRankCutoffResidual_of_trace D hn hN ht clock hAtom hv hA hCDF hTrace R hBase hFour
  have hEq : ((32*C*v)/M/(A*v)^2)/v^2 = ((16/M)/A^2*(2*C/v))/v^2 := by
    field_simp [hv.ne',hA.ne',hM₀.ne']
    ring
  refine hh.enlarge (add_le_add ?_ (mul_le_mul_of_nonneg_right hp.2 (Real.sqrt_nonneg _)))
  change rankUnitError D n 2 (((32*C*v)/M/(A*v)^2)/v^2)
      ((thermalCutoffMeasure D v).real univ) (integratedRankPaid D c ((thermalCutoffMeasure D v).real univ) ((v^3/M)/v^2)) ≤ _
  rw [hEq]
  exact hp.1

end
end SKSharp.Thermal
