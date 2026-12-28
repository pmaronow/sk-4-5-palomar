module
public import EnergyLateWeighted
public import EnergyActiveRawKernel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem weighted_direction_rough_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z u : Level} (hzu : z ≤ u) {H T : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D))
    (hT : Integrable T (Path.law D)) (hT₀ : 0 ≤ᵐ[Path.law D] T) {L : ℝ} (hL : 0 ≤ L)
    (hHT : ∀ᵐ ω ∂Path.law D, H ω ≤ L+T ω) :
    (∫ ω, H ω*(Thermal.direction D z u ω)^2 ∂Path.law D) ≤
      L*Thermal.residualVariance D z z+4*(∫ ω, T ω ∂Path.law D) := by
  let Q := fun ω => (Thermal.direction D z u ω)^2
  have hQ : MemLp Q ⊤ (Path.law D) := Power.boundedPow (Thermal.directionMemLp hN hρ z u ⊤) 2
  have hInt := integral_mono_ae ((hH.fun_mul hQ).integrable le_top)
    (((hQ.integrable le_top).const_mul L).add (hT.const_mul 4)) ?_
  · change (∫ ω, H ω*Q ω ∂Path.law D) ≤ ∫ ω, L*Q ω+4*T ω ∂Path.law D at hInt
    rw [integral_add ((hQ.integrable le_top).const_mul L) (hT.const_mul 4),
      integral_const_mul,integral_const_mul] at hInt
    exact hInt.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Thermal.residualVariance_le hN hρ hzu) hL) le_rfl)
  filter_upwards [hHT,hT₀] with ω hω h₀
  have hB := Thermal.directionBound D z u ω
  have hQle : Q ω ≤ 4 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rwa [sq_abs,show (2:ℝ)^2=4 by norm_num] at ha
  calc
    _ ≤ (L+T ω)*Q ω := mul_le_mul_of_nonneg_right hω (sq_nonneg _)
    _ = L*Q ω+T ω*Q ω := add_mul _ _ _
    _ ≤ L*Q ω+4*T ω := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hQle h₀).trans_eq (mul_comm _ _))

theorem weightedCovariance_rough_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z u : Level} (hzu : z ≤ u) {H T : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D))
    (hHm : StronglyMeasurable[Path.past D u] H)
    (hT : Integrable T (Path.law D)) (hT₀ : 0 ≤ᵐ[Path.law D] T) {L : ℝ} (hL : 0 ≤ L)
    (hHT : ∀ᵐ ω ∂Path.law D, H ω ≤ L+T ω) :
    (∫ ω, H ω*Path.covarianceForm D u (Path.x D z ω) ω ∂Path.law D) ≤
      L*Thermal.residualVariance D z z+4*(∫ ω, T ω ∂Path.law D) := by
  have hV := (x_past D hN hρ z).mono (Path.pastMono D hzu) le_rfl
  obtain ⟨_,_,he⟩ := weightedCovariance_quadratic D hN hρ u hV (Path.meanNorm D z) hHm hH
  rw [he]
  exact weighted_direction_rough_le D hN hρ hzu hH hT hT₀ hL hHT

theorem weighted_matrixPair_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {w z u : Level} (hwu : w ≤ u) (hzu : z ≤ u)
    (A : Path.Point D → RealMatrix D.N)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D u ω-A ω).PosSemidef)
    {H : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D u] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H) :
    |∫ ω, H ω*⟪Path.x D w ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D u (Path.x D w ω) ω ∂Path.law D)*
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D u (Path.x D z ω) ω ∂Path.law D) := by
  let Q := fun p ω => Path.covarianceForm D u (Path.x D p ω) ω
  have hQ (p : Level) (hpu : p ≤ u) : MemLp (Q p) ⊤ (Path.law D) ∧ 0 ≤ᵐ[Path.law D] Q p := by
    obtain ⟨hm,h₀,_⟩ := weightedCovariance_quadratic D hN hρ u
      ((x_past D hN hρ p).mono (Path.pastMono D hpu) le_rfl) (Path.meanNorm D p) hHm hH
    exact ⟨hm,h₀⟩
  have hi (p : Level) (hpu : p ≤ u) := (hH.fun_mul (hQ p hpu).1).integrable le_top
  have h₀ (p : Level) (hpu : p ≤ u) : 0 ≤ᵐ[Path.law D] fun ω => H ω*Q p ω :=
    (hH₀.and (hQ p hpu).2).mono fun ω he => mul_nonneg he.1 he.2
  apply abs_integral_le_integral_abs.trans (integral_abs_le_sqrt_mul (hi w hwu) (hi z hzu) (h₀ w hwu) (h₀ z hzu) ?_)
  filter_upwards [hA,hH₀] with ω hM hHw
  have hb := matrixInner_abs_le_of_order hM.1 hM.2 (Path.x D w ω) (Path.x D z ω)
  change |⟪Path.x D w ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| ≤
    Real.sqrt ⟪Path.x D w ω,covarianceOperator D u ω (Path.x D w ω)⟫_ℝ *
      Real.sqrt ⟪Path.x D z ω,covarianceOperator D u ω (Path.x D z ω)⟫_ℝ at hb
  rw [← covarianceForm_eq_inner D u _ ω, ← covarianceForm_eq_inner D u _ ω] at hb
  change |H ω*⟪Path.x D w ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| ≤
    Real.sqrt (H ω*Q w ω)*Real.sqrt (H ω*Q z ω)
  rw [abs_mul,abs_of_nonneg hHw,Real.sqrt_mul hHw,Real.sqrt_mul hHw]
  calc
    _ ≤ H ω*(Real.sqrt (Q w ω)*Real.sqrt (Q z ω)) := mul_le_mul_of_nonneg_left hb hHw
    _ = _ := by nlinarith only [congrArg (fun x => x*Real.sqrt (Q w ω)*Real.sqrt (Q z ω)) (Real.sq_sqrt hHw)]

theorem secularNear_abs_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z p : Level} (hzp : z ≤ p) (A : Path.Point D → RealMatrix D.N)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω-A ω).PosSemidef)
    {H T : Path.Point D → ℝ} (hH : MemLp H ⊤ (Path.law D)) (hHm : StronglyMeasurable[Path.past D p] H)
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    (hT : Integrable T (Path.law D)) (hT₀ : 0 ≤ᵐ[Path.law D] T) {L : ℝ} (hL : 0 ≤ L)
    (hHT : ∀ᵐ ω ∂Path.law D, H ω ≤ L+T ω) :
    |∫ ω, H ω*⟪Path.x D p ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ ∂Path.law D| ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D)*
      Real.sqrt (L*Thermal.residualVariance D z z+4*(∫ ω, T ω ∂Path.law D)) := by
  exact (weighted_matrixPair_abs_le D hN hρ le_rfl hzp A hA hH hHm hH₀).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (weightedCovariance_rough_le D hN hρ hzp hH hHm
      hT hT₀ hL hHT)) (Real.sqrt_nonneg _))

end
end SKSharp.Energy
