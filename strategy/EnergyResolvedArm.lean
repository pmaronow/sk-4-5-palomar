module
public import EnergyDelayedDirection
public import EnergyArmIntegral
public import PathLp

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

theorem integrated_weighted_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F H : Ω → ℝ} (hf : Integrable F P)
    (hH : StronglyMeasurable[m] H) (hi : Integrable (H*F) P) :
    (∫ ω, H ω*P[F|m] ω ∂P) = ∫ ω, H ω*F ω ∂P := by
  have he := condExp_mul_of_stronglyMeasurable_left hH hi hf
  refine (integral_congr_ae he.symm).trans ?_
  exact integral_condExp hm

theorem weightedCovariance_quadratic (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level)
    {V : Path.Point D → Field D.N} (hV : Measurable[Path.past D u] V) (hv : ∀ ω, ‖V ω‖ ≤ 1)
    {H : Path.Point D → ℝ} (hH : StronglyMeasurable[Path.past D u] H)
    (hB : MemLp H ⊤ (Path.law D)) :
    let Q := fun ω => Path.covarianceForm D u (V ω) ω
    MemLp Q ⊤ (Path.law D) ∧ (0 ≤ᵐ[Path.law D] Q) ∧
      (∫ ω, H ω*Q ω ∂Path.law D) =
        ∫ ω, H ω*(directionResidual D V u ω)^2 ∂Path.law D := by
  dsimp only
  let P := Path.law D
  let Y := fun ω => (directionResidual D V u ω)^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hm := Path.pastLe hN hρ u
  have hY : MemLp Y ⊤ P := Power.boundedPow
    (directionResidual_memLp_top D hN hρ (hV.mono hm le_rfl) hv u) 2
  have he : P[Y|Path.past D u] =ᵐ[P] fun ω => Path.covarianceForm D u (V ω) ω :=
    Path.condExp_projected_square hN hρ hV hv
  have hi : Integrable (H*Y) P := (hB.fun_mul hY).integrable le_top
  have hEq := integrated_weighted_condExp hm (hY.integrable le_top) hH hi
  exact ⟨(hY.condExp le_top).ae_eq he,
    (condExp_nonneg (.of_forall fun ω => sq_nonneg (directionResidual D V u ω))).trans he.le,
    (integral_congr_ae (he.mono fun ω hw => congrArg (fun r : ℝ => H ω*r) hw.symm)).trans hEq⟩

theorem weightedEarlierVariance_delayed (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z s u : Level} (hzs : z ≤ s) (hsu : s < u)
    {H : Path.Point D → ℝ} (hm : StronglyMeasurable[Path.past D u] H) (hH : MemLp H ⊤ (Path.law D))
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ G^2) :
    (∫ ω, H ω*Path.covarianceForm D u (Path.x D z ω) ω ∂Path.law D) ≤
      B*(2160/elapsedClock D s u)*G := by
  let P := Path.law D
  let Y := directionResidual D (Path.x D z) u
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have hV := (x_past D hN hρ z).mono (Path.pastMono D (hzs.trans hsu.le)) le_rfl
  obtain ⟨_,_,he⟩ := weightedCovariance_quadratic D hN hρ u hV (Path.meanNorm D z) hm hH
  have hY := directionResidual_memLp_top D hN hρ (hV.mono (Path.pastLe hN hρ u) le_rfl) (Path.meanNorm D z) u
  have hL : Integrable (fun ω => H ω*(Y ω)^2) P := (hH.fun_mul (Power.boundedPow hY 2)).integrable le_top
  have hI₂ : Integrable (fun ω => (H ω)^2) P := (Power.boundedPow hH 2).integrable le_top
  have hI₄ : Integrable (fun ω => (Y ω)^4) P := (Power.boundedPow hY 4).integrable le_top
  have hCS := integral_abs_le_sqrt_mul (f := fun ω => H ω*(Y ω)^2) hI₂ hI₄
    (.of_forall fun ω => sq_nonneg (H ω)) (.of_forall fun ω => by positivity)
    (.of_forall fun ω => by
      rw [show (Y ω)^4 = ((Y ω)^2)^2 by ring, Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg (Y ω))])
  have hE : 0 ≤ 2160/elapsedClock D s u := div_nonneg (by norm_num) (Path.positive hρ hsu).le
  have hD := earlierDirection_fourth D hN hρ hzs hsu
  calc
    _ = ∫ ω, H ω*(Y ω)^2 ∂P := he
    _ ≤ ∫ ω, |H ω*(Y ω)^2| ∂P := integral_mono hL hL.abs fun _ => le_abs_self _
    _ ≤ Real.sqrt (∫ ω, (H ω)^2 ∂P) * Real.sqrt (∫ ω, (Y ω)^4 ∂P) := hCS
    _ ≤ Real.sqrt (B^2)*Real.sqrt ((2160/elapsedClock D s u)^2*G^2) :=
      mul_le_mul (Real.sqrt_le_sqrt hH₂)
        (Real.sqrt_le_sqrt (hD.trans (mul_le_mul_of_nonneg_left hG₂ (sq_nonneg _))))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq hB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE, Real.sqrt_sq hG, mul_assoc]

theorem resolvedArm_direction_weighted_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z s p : Level} (hzs : z ≤ s) (hsp : s < p)
    {V : Path.Point D → Field D.N} (hV : Measurable[Path.past D p] V) (hv : ∀ ω, ‖V ω‖ ≤ 1)
    (A : Path.Point D → RealMatrix D.N)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω-A ω).PosSemidef)
    {H : Path.Point D → ℝ} (hm : StronglyMeasurable[Path.past D p] H) (hH : MemLp H ⊤ (Path.law D))
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ G^2) :
    (∫ ω, |H ω*⟪V ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| ∂Path.law D) ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D p (V ω) ω ∂Path.law D) *
        Real.sqrt (B*(2160/elapsedClock D s p)*G) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  let J := fun ω => Path.covarianceForm D p (V ω) ω
  let X := fun ω => Path.covarianceForm D p (Path.x D z ω) ω
  obtain ⟨hJ,hJ₀,_⟩ := weightedCovariance_quadratic D hN hρ p
    hV hv hm hH
  obtain ⟨hX,hX₀,_⟩ := weightedCovariance_quadratic D hN hρ p
    ((x_past D hN hρ z).mono (Path.pastMono D (hzs.trans hsp.le)) le_rfl)
    (Path.meanNorm D z) hm hH
  have hJw := (hH.fun_mul hJ).integrable le_top
  have hXw := (hH.fun_mul hX).integrable le_top
  have hPoint : ∀ᵐ ω ∂Path.law D,
      |H ω*⟪V ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| ≤
        Real.sqrt (H ω*J ω)*Real.sqrt (H ω*X ω) := by
    filter_upwards [hA,hH₀] with ω ha hh
    have h := matrixInner_abs_le_of_order ha.1 ha.2 (V ω) (Path.x D z ω)
    change 0 ≤ H ω at hh
    change |⟪V ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| ≤
      Real.sqrt ⟪V ω,covarianceOperator D p ω (V ω)⟫_ℝ *
        Real.sqrt ⟪Path.x D z ω,covarianceOperator D p ω (Path.x D z ω)⟫_ℝ at h
    rw [← covarianceForm_eq_inner D p _ ω, ← covarianceForm_eq_inner D p _ ω] at h
    calc
      _ = H ω*|⟪V ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| := by rw [abs_mul,abs_of_nonneg hh]
      _ ≤ H ω*(Real.sqrt (J ω)*Real.sqrt (X ω)) := mul_le_mul_of_nonneg_left h hh
      _ = _ := by
        rw [Real.sqrt_mul hh,Real.sqrt_mul hh]
        calc
          _ = (Real.sqrt (H ω)*Real.sqrt (H ω))*(Real.sqrt (J ω)*Real.sqrt (X ω)) := by
            rw [Real.mul_self_sqrt hh]
          _ = _ := by ring
  have h := integral_abs_le_sqrt_mul hJw hXw
    ((hH₀.and hJ₀).mono fun _ h => mul_nonneg h.1 h.2)
    ((hH₀.and hX₀).mono fun _ h => mul_nonneg h.1 h.2) hPoint
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (weightedEarlierVariance_delayed D hN hρ hzs hsp hm hH hB hG hH₂ hG₂))
    (Real.sqrt_nonneg _))

theorem resolvedArm_weighted_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z s p : Level} (hzs : z ≤ s) (hsp : s < p)
    (A : Path.Point D → RealMatrix D.N)
    (hA : ∀ᵐ ω ∂Path.law D, (A ω).PosSemidef ∧ (covarianceMatrix D p ω-A ω).PosSemidef)
    {H : Path.Point D → ℝ} (hm : StronglyMeasurable[Path.past D p] H) (hH : MemLp H ⊤ (Path.law D))
    (hH₀ : 0 ≤ᵐ[Path.law D] H)
    {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hH₂ : (∫ ω, (H ω)^2 ∂Path.law D) ≤ B^2)
    (hG₂ : (∫ ω, ‖Path.x D z ω‖^4 ∂Path.law D) ≤ G^2) :
    (∫ ω, |H ω*⟪Path.x D p ω,matrixOp (A ω) (Path.x D z ω)⟫_ℝ| ∂Path.law D) ≤
      Real.sqrt (∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D) *
        Real.sqrt (B*(2160/elapsedClock D s p)*G) :=
  resolvedArm_direction_weighted_le D hN hρ hzs hsp (x_past D hN hρ p) (Path.meanNorm D p)
    A hA hm hH hH₀ hB hG hH₂ hG₂

end
end SKSharp.Energy
