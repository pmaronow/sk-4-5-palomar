module
public import EnergyStemMean
public import EnergySecularNear
public import EnergyEarlierClock
public import ShortThermalTail
public import EnergyDetachedTail

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem stemMean_integrable_majorant (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (t q p : Level) (htp : t ≤ p)
    (w : ℝ) (j : ℕ) {k : ℕ} (hk : 1 ≤ k) {η v K B G L J₀ : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hK : 0 ≤ K) (hB : 0 ≤ B) (hG : 0 ≤ G) (hL : 0 < L)
    (hCDF : v ≤ cdf D ((p:ℝ)/2))
    (hNearMass : ν.real (earlierShell p 0 η) ≤ K*η)
    (hFarMass : ∀ h ∈ Icc η (1:ℝ), ν.real (earlierShell p η h) ≤ K*h)
    (hB₂ : (∫ ω, Path.sidePair D q w (2*j) ω ∂Path.law D) ≤ B^2)
    (hG₂ : ∀ z < p, (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ G^2)
    (hJ₀ : ∀ᵐ z ∂ν.restrict (earlierShell p 0 η), Thermal.residualVariance D z z ≤ J₀) :
    let H := (Path.law D)[Path.sidePair D q w j|Path.past D t]
    let J := ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D
    let R := (∫ ω, Path.sidePair D q w (k*j) ω ∂Path.law D)/L^(k-1)
    ∃ C : Level → ℝ, Integrable C ν ∧ (∀ z, 0 ≤ C z) ∧
      (∀ z < p, ∀ U : Option Level, (∀ u ∈ U, p ≤ u) → |stemMean D z t q p U w j| ≤ C z) ∧
      (∫ z in Iio p, C z ∂ν) ≤ Real.sqrt J *
        (K*η*Real.sqrt (L*J₀+4*R) + (2*K)*Real.sqrt (4320*B*G/(clockMass D.N D.β D.ρ*v^2))) := by
  let H := (Path.law D)[Path.sidePair D q w j|Path.past D t]
  let J := ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D
  let R := (∫ ω, Path.sidePair D q w (k*j) ω ∂Path.law D)/L^(k-1)
  let T := fun ω => |H ω|^k/L^(k-1)
  let S := earlierShell p 0 η
  let V := earlierShell p η 1
  let A := fun z : Level => Real.sqrt (L*Thermal.residualVariance D z z+4*R)
  let F := fun z : Level => Real.sqrt (B*(2160/elapsedClock D (resolvedStart p z) p)*G)
  let C := fun z => Real.sqrt J * (S.indicator A z + V.indicator F z)
  obtain ⟨hHm,hHI,hH₀,hH₂⟩ := sidePair_projected_square_le D hN hρ t q w j
  obtain ⟨hTI,hT₀,hHT,hTR⟩ := sidePair_projected_truncation D hN hρ t q w j hk hL
  have hHmp := hHm.mono (Path.pastMono D htp)
  obtain ⟨hFI,hF⟩ := earlierShell_clock_bound D hρ ν p (fun _ => p) measurable_const
    hη one_pos hK hv hCDF hB (zero_le_one : 0 ≤ (1:ℝ)) hG hFarMass (fun _ _ => le_rfl)
    (fun _ => 1) (fun _ => G) measurable_const measurable_const (fun _ _ => ⟨by simp,hG,le_rfl⟩)
  have hFI' : IntegrableOn F V ν := by simpa only [abs_one,one_mul] using hFI
  have hF' : (∫ z in V, F z ∂ν) ≤ Real.sqrt (4320*B*G/(clockMass D.N D.β D.ρ*v^2))*(2*K) := by
    simpa only [abs_one,one_mul,Real.sqrt_one,mul_one] using hF
  have hS : MeasurableSet S := measurableSet_earlierShell p 0 η
  have hV : MeasurableSet V := measurableSet_earlierShell p η 1
  let A₀ := Real.sqrt (L*J₀+4*R)
  have hAM : Measurable A := by
    have hVM : Measurable (fun z => Thermal.residualVariance D z z) := by
      simp_rw [Thermal.longitudinal_eq_native D]
      exact (Thermal.native_longitudinal_continuous D hN hρ).measurable
    exact ((measurable_const.mul hVM).add measurable_const).sqrt
  have hAB : ∀ᵐ z ∂ν.restrict S, A z ≤ A₀ := by
    filter_upwards [hJ₀] with z hz
    exact Real.sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left hz hL.le) le_rfl)
  have hSI₀ : IntegrableOn A S ν := (integrable_const A₀).mono' hAM.aestronglyMeasurable
    (hAB.mono fun z hz => by
      change ‖A z‖ ≤ A₀
      rw [Real.norm_of_nonneg (show 0 ≤ A z from Real.sqrt_nonneg _)]
      exact hz)
  have hSI : Integrable (S.indicator A) ν := (integrable_indicator_iff hS).mpr hSI₀
  have hVI : Integrable (V.indicator F) ν := (integrable_indicator_iff hV).mpr hFI'
  have hSN (z : Level) : 0 ≤ S.indicator A z := Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) z
  have hVN (z : Level) : 0 ≤ V.indicator F z := Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) z
  have hC : ∀ z, 0 ≤ C z := fun z => mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hSN z) (hVN z))
  refine ⟨C,(hSI.add hVI).const_mul _,hC,?_,?_⟩
  · intro z hz U hU
    have ha := rawArmMatrix_order D hN hρ p U hU
    change |∫ ω, H ω*⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (Path.x D z ω)⟫_ℝ ∂Path.law D| ≤ C z
    by_cases hClose : (p:ℝ)-(z:ℝ) ≤ η
    · have hzS : z ∈ S := ⟨sub_nonneg.mpr (show (z:ℝ) ≤ (p:ℝ) from hz.le),hClose⟩
      have h := secularNear_abs_le D hN hρ hz.le (rawArmMatrix D p U) ha hHI hHmp hH₀ hTI hT₀ hL.le hHT
      have hp : L*Thermal.residualVariance D z z+4*(∫ ω, T ω ∂Path.law D) ≤
          L*Thermal.residualVariance D z z+4*R :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hTR (by norm_num))
      refine (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _))).trans ?_
      unfold C
      rw [Set.indicator_of_mem hzS]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hVN z)) (Real.sqrt_nonneg _)
    · have hzV : z ∈ V := ⟨(lt_of_not_ge hClose).le, by linarith only [p.property.2,z.property.1]⟩
      have h := resolvedArm_weighted_le D hN hρ (show z ≤ resolvedStart p z from le_max_left _ _)
        (resolvedStart_lt hz le_rfl) (rawArmMatrix D p U) ha hHmp hHI hH₀ hB hG (hH₂.trans hB₂) (hG₂ z hz)
      refine (abs_integral_le_integral_abs.trans h).trans ?_
      unfold C
      rw [Set.indicator_of_mem hzV]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hSN z)) (Real.sqrt_nonneg _)
  · have hI : Integrable C ν := (hSI.add hVI).const_mul _
    refine (setIntegral_le_integral hI (.of_forall hC)).trans ?_
    unfold C
    rw [integral_const_mul,integral_add hSI hVI,integral_indicator hS,integral_indicator hV]
    have hA' : (∫ z in S, A z ∂ν) ≤ ν.real S*A₀ := by
      have h := integral_mono_ae hSI₀ (integrable_const A₀) hAB
      rwa [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_left (add_le_add (hA'.trans
      (mul_le_mul_of_nonneg_right hNearMass (Real.sqrt_nonneg _))) hF')
      (Real.sqrt_nonneg _)).trans_eq ?_
    ring

end
end SKSharp.Energy
