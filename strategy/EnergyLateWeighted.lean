module
public import EnergySecularLate
public import EnergySharpTail

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem weighted_direction_product_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p q u : Level) {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D))
    (hH₀ : 0 ≤ᵐ[Path.law D] H) :
    |∫ ω, H ω*Thermal.direction D p u ω*Thermal.direction D q u ω ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*(Thermal.direction D p u ω)^2 ∂Path.law D)*
      Real.sqrt (∫ ω, H ω*(Thermal.direction D q u ω)^2 ∂Path.law D) := by
  have i (w : Level) : Integrable (fun ω => H ω*(Thermal.direction D w u ω)^2) (Path.law D) :=
    (hH.fun_mul (Power.boundedPow (Thermal.directionMemLp hN hρ w u ⊤) 2)).integrable le_top
  have hn (w : Level) : 0 ≤ᵐ[Path.law D] fun ω => H ω*(Thermal.direction D w u ω)^2 :=
    hH₀.mono fun ω hw => mul_nonneg hw (sq_nonneg _)
  apply abs_integral_le_integral_abs.trans (integral_abs_le_sqrt_mul (i p) (i q) (hn p) (hn q) ?_)
  filter_upwards [hH₀] with ω hω
  rw [Real.sqrt_mul hω,Real.sqrt_mul hω,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_mul,abs_mul,abs_of_nonneg hω]
  have he := Real.sq_sqrt hω
  exact le_of_eq (by linear_combination - |Thermal.direction D p u ω| * |Thermal.direction D q u ω| * he)

theorem weighted_direction_delayed_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p s u : Level} (hps : p ≤ s) (hsu : s < u)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D u] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2) :
    (∫ ω, H ω*(Thermal.direction D p u ω)^2 ∂Path.law D) ≤ B*(2160/elapsedClock D s u)*G := by
  have hV := (x_past D hN hρ p).mono (Path.pastMono D (hps.trans hsu.le)) le_rfl
  obtain ⟨_,_,he⟩ := weightedCovariance_quadratic D hN hρ u hV (Path.meanNorm D p) hHm hH
  change (∫ ω, H ω*(directionResidual D (Path.x D p) u ω)^2 ∂Path.law D) ≤ _
  rw [← he]
  exact weightedEarlierVariance_delayed D hN hρ hps hsu hHm hH hB hG hH₂ hG₂

theorem weighted_direction_delayed_product_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p s q u : Level} (hps : p ≤ s) (hsu : s < u) (hqu : q ≤ u)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D q] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2) :
    |∫ ω, H ω*Thermal.direction D p u ω*Thermal.direction D q u ω ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D q (Path.x D q ω) ω ∂Path.law D)*
        Real.sqrt (B*(2160/elapsedClock D s u)*G) := by
  have hp := weighted_direction_delayed_le D hN hρ hps hsu hH
    (hHm.mono (Path.pastMono D hqu)) hB hG hH₂ hG₂
  have hV := x_past D hN hρ q
  obtain ⟨_,_,he⟩ := weightedCovariance_quadratic D hN hρ q hV (Path.meanNorm D q) hHm hH
  have hTail := weightedDirectionVariance_mono D hN hρ hqu (hV.mono (Path.pastMono D hqu) le_rfl)
    (Path.meanNorm D q) (hHm.mono (Path.pastMono D hqu)) hH hH₀
  change (∫ ω, H ω*(directionResidual D (Path.x D q) u ω)^2 ∂Path.law D) ≤ _ at hTail
  rw [← he] at hTail
  refine (weighted_direction_product_abs_le D hN hρ p q u hH hH₀).trans ?_
  rw [mul_comm]
  exact mul_le_mul (Real.sqrt_le_sqrt hTail) (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem weighted_lateCovariance_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p s q : Level} (hps : p ≤ s) (hsq : s < q)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D q] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2) :
    |∫ ω, H ω*Thermal.longitudinalResidual D p ω*Thermal.longitudinalResidual D q ω ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D q (Path.x D q ω) ω ∂Path.law D)*
        Real.sqrt (B*(2160/elapsedClock D s q)*G) := by
  rw [weighted_longitudinal_resolve D hN hρ (hps.trans hsq.le) hH hHm]
  exact weighted_direction_delayed_product_le D hN hρ hps hsq le_rfl hH hHm hH₀ hB hG hH₂ hG₂

theorem weighted_lateProjection_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p s q u : Level} (hps : p ≤ s) (hsq : s < q) (hqu : q ≤ u)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D q] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D p ω‖^4 ∂Path.law D) ≤ G^2) :
    |∫ ω, H ω*Thermal.longitudinalResidual D p ω*
      (Path.law D)[Thermal.longitudinalResidual D q|Path.past D u] ω ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D q (Path.x D q ω) ω ∂Path.law D)*
        (Real.sqrt (B*(2160/elapsedClock D s q)*G) + Real.sqrt (B*(2160/elapsedClock D s u)*G)) := by
  have he := weighted_longitudinal_projection D hN hρ (hps.trans (hsq.trans_le hqu).le) hqu hH
    (hHm.mono (Path.pastMono D hqu))
  rw [sub_eq_iff_eq_add] at he
  rw [eq_sub_of_add_eq' he.symm]
  refine (abs_sub _ _).trans ?_
  rw [mul_add]
  exact add_le_add (weighted_lateCovariance_abs_le D hN hρ hps hsq hH hHm hH₀ hB hG hH₂ hG₂)
    (weighted_direction_delayed_product_le D hN hρ hps (hsq.trans_le hqu) hqu hH hHm hH₀ hB hG hH₂ hG₂)

end
end SKSharp.Energy
