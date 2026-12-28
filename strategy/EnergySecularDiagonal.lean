module
public import EnergySecularScale
public import ShortThermalIntegrate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

def diagonalWeighted (D : Trial) (p u : Level) (H : Path.Point D → ℝ) : ℝ :=
  ∫ ω, H ω*Path.covarianceForm D u (Path.x D p ω) ω ∂Path.law D

theorem diagonalWeighted_nonneg_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p u : Level} (hpu : p ≤ u) {H : Path.Point D → ℝ}
    (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D p] H) (hH₀ : 0 ≤ᵐ[Path.law D] H) :
    0 ≤ diagonalWeighted D p u H ∧ diagonalWeighted D p u H ≤ diagonalWeighted D p p H := by
  have hV := x_past D hN hρ p
  have hu := Path.pastMono D hpu
  have hVu := hV.mono hu le_rfl
  have hHmu := hHm.mono hu
  obtain ⟨_,_,h1⟩ := weightedCovariance_quadratic D hN hρ p hV (Path.meanNorm D p) hHm hH
  obtain ⟨_,h2,h3⟩ := weightedCovariance_quadratic D hN hρ u hVu (Path.meanNorm D p) hHmu hH
  refine ⟨integral_nonneg_of_ae ((hH₀.and h2).mono fun _ h => mul_nonneg h.1 h.2),?_⟩
  unfold diagonalWeighted
  rw [h1,h3]
  exact weightedDirectionVariance_mono D hN hρ hpu hVu (Path.meanNorm D p) hHmu hH hH₀

theorem diagonalWeighted_gap_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p u : Level} (hpu : p < u) {c : ℝ} (hc : 0 < c)
    (hCDF : c*((u:ℝ)/2) ≤ cdf D ((u:ℝ)/2))
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D p] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2) :
    ((u:ℝ)-(p:ℝ))*diagonalWeighted D p u H ≤
      (17280*B*G/(clockMass D.N D.β D.ρ*c^2))*(((u:ℝ)^2)⁻¹) := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := clockMass_pos D hρ
  have hD : 0 < (u:ℝ)-(p:ℝ) := sub_pos.mpr hpu
  have hu : 0 < (u:ℝ) := p.property.1.trans_lt hpu
  have hRate := elapsedClock_resolvedStart_lower D hρ hpu.le le_rfl
    (mul_nonneg hc.le (by positivity : 0 ≤ (u:ℝ)/2)) hCDF
  have hDen : 0 < M*(c*((u:ℝ)/2))^2*(((u:ℝ)-(p:ℝ))/2) := by positivity
  have hRes := weightedEarlierVariance_delayed D hN hρ
    (show p ≤ resolvedStart u p from le_max_left _ _) (resolvedStart_lt hpu le_rfl)
    (hHm.mono (Path.pastMono D hpu.le)) hH hB hG hH₂ hG₂
  have hb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2160) hDen hRate
  refine (mul_le_mul_of_nonneg_left (hRes.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hB) hG)) hD.le).trans_eq ?_
  change _ = (17280*B*G/(M*c^2))*(((u:ℝ)^2)⁻¹)
  field_simp [hM.ne',hc.ne',hu.ne',hD.ne']; ring

theorem diagonalWeighted_integral_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (p : Level)
    {v K c : ℝ} (hv : 0 < v) (hp : v ≤ (p:ℝ)) (hK : 0 ≤ K) (hν : Thermal.CutoffMassBound ν v K)
    (hc : 0 < c) (hCDF : ∀ x ∈ Icc (v/2) 1, c*x ≤ cdf D x)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D p] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G C₀ C₁ : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2)
    (C : Level → ℝ) (hC : ∀ u ∈ Ioi p, |C u| ≤ C₀*((u:ℝ)-(p:ℝ))+C₁) :
    |∫ u in Ioi p, C u*diagonalWeighted D p u H ∂ν| ≤
      (C₀*(17280*B*G/(clockMass D.N D.β D.ρ*c^2)))*(2*K/(p:ℝ)) +
      C₁*diagonalWeighted D p p H*ν.real (Ioi p) := by
  let A := C₀*(17280*B*G/(clockMass D.N D.β D.ρ*c^2))
  let J := C₁*diagonalWeighted D p p H
  let Z := fun u : Level => A*(((u:ℝ)^2)⁻¹)+J
  have hA : 0 ≤ A := by
    have := clockMass_pos D hρ
    unfold A
    positivity
  have hp₀ := hv.trans_le hp
  have hi : IntegrableOn (fun u : Level => ((u:ℝ)^2)⁻¹) (Ioi p) ν := by
    apply ((Thermal.cutoffInvSquareMemLp (ν:=ν) hp₀ 1).integrable le_rfl).integrableOn.congr_fun _ measurableSet_Ioi
    intro u hu
    simp only [max_eq_left (show (p:ℝ) ≤ (u:ℝ) from hu.le)]
  have hI : IntegrableOn Z (Ioi p) ν := (hi.const_mul A).add (integrable_const J)
  have hBnd : ∀ᵐ u ∂ν.restrict (Ioi p), |C u*diagonalWeighted D p u H| ≤ Z u := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Ioi : MeasurableSet (Ioi p))] with u hu
    have hh := diagonalWeighted_nonneg_le D hN hρ hu.le hH hHm hH₀
    have hua : (u:ℝ)/2 ∈ Icc (v/2) 1 := by
      have hpu : (p:ℝ) ≤ (u:ℝ) := hu.le
      exact ⟨by linarith only [hp,hpu],by linarith only [u.property.2]⟩
    have hGap := diagonalWeighted_gap_le D hN hρ hu hc (hCDF _ hua) hH hHm hB hG hH₂ hG₂
    rw [abs_mul,abs_of_nonneg hh.1]
    calc
      _ ≤ (C₀*((u:ℝ)-(p:ℝ))+C₁)*diagonalWeighted D p u H := mul_le_mul_of_nonneg_right (hC u hu) hh.1
      _ = C₀*(((u:ℝ)-(p:ℝ))*diagonalWeighted D p u H)+C₁*diagonalWeighted D p u H := by ring
      _ ≤ C₀*((17280*B*G/(clockMass D.N D.β D.ρ*c^2))*(((u:ℝ)^2)⁻¹))+J :=
        add_le_add (mul_le_mul_of_nonneg_left hGap hC₀) (mul_le_mul_of_nonneg_left hh.2 hC₁)
      _ = Z u := by unfold Z A; ring
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hI hBnd)).trans ?_
  change (∫ u in Ioi p, A*(((u:ℝ)^2)⁻¹)+J ∂ν) ≤ A*(2*K/(p:ℝ))+J*ν.real (Ioi p)
  rw [integral_add (hi.const_mul A) (integrable_const J),integral_const_mul,
    integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm (ν.real (Ioi p))]
  exact add_le_add (mul_le_mul_of_nonneg_left (Thermal.after_invSquare hv hp hK hν) hA) le_rfl

end
end SKSharp.Energy
