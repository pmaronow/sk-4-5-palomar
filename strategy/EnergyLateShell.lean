module
public import EnergyEarlierClock
public import EnergyLateWeighted

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem elapsedClock_mono_end (D : Trial) (hρ : 0 < D.ρ) {a b c : Level}
    (hab : a ≤ b) (hbc : b ≤ c) : elapsedClock D a b ≤ elapsedClock D a c := by
  have hm : Monotone (fun r : ℝ => cdf D r^2) := fun x _ hxy =>
    pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hab hbc
    (.of_forall fun _ => sq_nonneg _) hm.intervalIntegrable) (clockMass_pos D hρ).le

def lateSecularValue (D : Trial) (q : Level) (U : Option Level) (ω : Path.Point D) : ℝ :=
  match U with
  | none => Thermal.longitudinalResidual D q ω
  | some u => (Path.law D)[Thermal.longitudinalResidual D q|Path.past D u] ω

theorem lateSecularValue_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p s q : Level} (hps : p ≤ s) (hsq : s < q) (U : Option Level) (hU : ∀ u ∈ U, q ≤ u)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D q] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2) :
    |∫ ω, H ω*Thermal.longitudinalResidual D p ω*lateSecularValue D q U ω ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D q (Path.x D q ω) ω ∂Path.law D)*
      (2*Real.sqrt (B*(2160/elapsedClock D s q)*G)) := by
  cases U with
  | none =>
    have hn := Real.sqrt_nonneg (B*(2160/elapsedClock D s q)*G)
    exact (weighted_lateCovariance_abs_le D hN hρ hps hsq hH hHm hH₀ hB hG hH₂ hG₂).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hn]) (Real.sqrt_nonneg _))
  | some u =>
    have hqu := hU u rfl
    have hb := weighted_lateProjection_abs_le D hN hρ hps hsq hqu hH hHm hH₀ hB hG hH₂ hG₂
    have hclock := elapsedClock_mono_end D hρ hsq.le hqu
    have hdiv := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (2160:ℝ)) (Path.positive hρ hsq) hclock
    have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hB) hG)
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hroot]) (Real.sqrt_nonneg _))

theorem lateSecularShell_integral_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (q : Level) (U : Level → Option Level)
    {η w K v B C₀ G₀ J : ℝ} (hη : 0 < η) (hw : 0 < w) (hK : 0 ≤ K)
    (hv : 0 < v) (hCDF : v ≤ cdf D ((q:ℝ)/2)) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hG₀ : 0 ≤ G₀)
    (hMass : ∀ h ∈ Icc η w, ν.real (earlierShell q η h) ≤ K*h)
    (hU : ∀ p ∈ earlierShell q η w, ∀ u ∈ U p, q ≤ u)
    (H : Level → Path.Point D → ℝ)
    (hH : ∀ p ∈ earlierShell q η w,
      MemLp (H p) ⊤ (Path.law D) ∧ StronglyMeasurable[Path.past D q] (H p) ∧ (0 ≤ᵐ[Path.law D] H p) ∧
      (∫ ω, (H p ω)^2 ∂Path.law D) ≤ B^2 ∧
      (∫ ω, H p ω*Path.covarianceForm D q (Path.x D q ω) ω ∂Path.law D) ≤ J ∧
      (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G₀^2)
    (C : Level → ℝ) (hC : Measurable C) (hCG : ∀ p ∈ earlierShell q η w, |C p| ≤ C₀) :
    |∫ p in earlierShell q η w, C p*(∫ ω, H p ω*Thermal.longitudinalResidual D p ω*
      lateSecularValue D q (U p) ω ∂Path.law D) ∂ν| ≤
      (2*Real.sqrt J)*(C₀ * Real.sqrt (4320*B*G₀/(clockMass D.N D.β D.ρ*v^2)) * (2*K*Real.sqrt w)) := by
  let R := fun p => |C p| * Real.sqrt (B*(2160/elapsedClock D (resolvedStart q p) q)*G₀)
  let f := fun p => C p*(∫ ω, H p ω*Thermal.longitudinalResidual D p ω*
    lateSecularValue D q (U p) ω ∂Path.law D)
  obtain ⟨hRI,hR⟩ := earlierShell_clock_bound D hρ ν q (fun _ => q) measurable_const hη hw hK hv hCDF hB hC₀ hG₀
    hMass (fun _ _ => le_rfl) C (fun _ => G₀) hC measurable_const (fun p hp => ⟨hCG p hp,hG₀,le_rfl⟩)
  change |∫ p in earlierShell q η w, f p ∂ν| ≤ _
  have hb : ∀ᵐ p ∂ν.restrict (earlierShell q η w), |f p| ≤ (2*Real.sqrt J)*R p := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_earlierShell q η w)] with p hp
    have hpl : p < q := by
      change (p:ℝ) < (q:ℝ)
      exact sub_pos.mp (hη.trans_le hp.1)
    have hps : p ≤ resolvedStart q p := le_max_left _ _
    have hsq := resolvedStart_lt hpl le_rfl
    obtain ⟨hi,hm,hn,hm₂,hJ,hG⟩ := hH p hp
    have h := lateSecularValue_abs_le D hN hρ hps hsq (U p) (hU p hp) hi hm hn hB hG₀ hm₂ hG
    have h' := h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hJ)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    unfold f R
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h' (abs_nonneg _)).trans_eq (by ring)
  have h := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hRI.const_mul (2*Real.sqrt J)) hb)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

end
end SKSharp.Energy
