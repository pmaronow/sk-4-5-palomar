module
public import EnergyExteriorPrediction
public import EnergyMixedRead
public import EnergyReplacementPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

def earlierChildPayoff (D : Trial) (q p : Level) (F : Path.Branch D → ℝ) : ℝ :=
  ∫ ω, Path.read D q (fun z => F z * Path.X D q z) ω * Path.read D p (centeredLeaf D p) ω ∂Path.law D

theorem Xat_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q p : Level) (σ : Configuration D.N) :
    Measurable[Path.past D p] (fun ω => Path.Xat D q p (ω,σ)) := by
  let _ : MeasurableSpace (Path.Point D) := Path.past D p
  exact ((measurable_const (a:=Path.unitSpin D σ)).inner (𝕜:=ℝ) (x_past D hN hρ p)).sub_const
    (expectedSelfOverlap D q)

theorem Xat_bound (D : Trial) (q p : Level) (z : Path.Branch D) : |Path.Xat D q p z| ≤ 2 := by
  have h : |⟪Path.unitSpin D z.2,Path.x D p z.1⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [Path.unitSpin_norm,one_mul]; exact Path.meanNorm D p _)
  exact (abs_sub _ _).trans ((add_le_add h ((abs_of_nonneg (Path.mean01 D q).1).trans_le (Path.mean01 D q).2)).trans_eq (by norm_num))

theorem earlierChildPayoff_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p : Level} (hqp : q ≤ p)
    {F : Path.Branch D → ℝ} (hF : Measurable F)
    (hFp : ∀ σ, Measurable[Path.past D p] (fun ω => F (ω,σ))) {L : ℝ} (hL : ∀ z, ‖F z‖ ≤ L) :
    earlierChildPayoff D q p F = ∫ z, F z * Path.partner D p z * Path.xi D p z.1 ∂Path.branchLaw D q := by
  let P := Path.law D
  let Q := Path.branchLaw D q
  let G := fun z : Path.Branch D => F z * Path.partner D p z
  let H := fun z : Path.Branch D => F z * Path.Xat D q p z
  let x := Path.xi D p
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have : IsProbabilityMeasure Q := by unfold Q Path.branchLaw; infer_instance
  have hx : MemLp x ⊤ P := Thermal.directionMemLp hN hρ p p ⊤
  have hxM : Measurable x := Thermal.directionMeasurable hN hρ p p
  have hGm : Measurable G := hF.mul (partner_measurable D p hN hρ)
  have hG : MemLp G ⊤ Q := by
    refine MemLp.of_bound hGm.aestronglyMeasurable (L*2) (.of_forall fun z => ?_)
    unfold G
    rw [norm_mul,Real.norm_eq_abs (Path.partner D p z)]
    exact mul_le_mul (hL _) (partner_abs_le D p z) (abs_nonneg _) ((norm_nonneg (F z)).trans (hL z))
  have hGr : MemLp (Path.read D q G) ⊤ P := MomentBound.boundedKernel hG
  have hHp : StronglyMeasurable[Path.past D p] (Path.read D q H) := by
    let _ : MeasurableSpace (Path.Point D) := Path.past D p
    exact Path.read_known hN hρ hqp (fun σ => (hFp σ).mul (Xat_past D hN hρ q p σ))
  have hHr : MemLp (Path.read D q H) ⊤ P := by
    refine MemLp.of_bound (hHp.mono (Path.pastLe hN hρ p)).aestronglyMeasurable (L*2) (.of_forall fun ω => ?_)
    simpa only [Path.read,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=Path.draw D q ω) (.of_forall fun σ => by
        unfold H
        rw [norm_mul,Real.norm_eq_abs (Path.Xat D q p (ω,σ))]
        exact mul_le_mul (hL _) (Xat_bound D q p (ω,σ)) (abs_nonneg _) ((norm_nonneg (F (ω,σ))).trans (hL _))))
  have hH0 : (∫ ω, Path.read D q H ω*x ω ∂P) = 0 := by
    rw [Delay.pull (Path.pastLe hN hρ p) hHp hHr hx]
    apply integral_eq_zero_of_ae
    filter_upwards [xi_condExp_zero D hN hρ p] with ω hω
    change Path.read D q H ω * (Path.law D)[Path.xi D p|Path.past D p] ω = 0
    simp only [hω,Pi.zero_apply,mul_zero]
  have hSplit (ω : Path.Point D) : Path.read D q (fun z => F z*Path.X D q z) ω =
      Path.read D q G ω + Path.read D q H ω := by
    have he (σ : Configuration D.N) : F (ω,σ)*Path.X D q (ω,σ) = G (ω,σ)+H (ω,σ) := by
      unfold G H
      rw [← X_sub_Xat_eq_partner D q p]
      ring
    unfold Path.read
    simp_rw [he]
    exact integral_add Integrable.of_finite Integrable.of_finite
  have hMul : MemLp (fun z : Path.Branch D => G z*x z.1) ⊤ Q := by
    have hFx : Measurable (fun z : Path.Branch D => x z.1) := hxM.comp measurable_fst
    have hb : MemLp (fun z : Path.Branch D => x z.1) ⊤ Q := by
      refine MemLp.of_bound hFx.aestronglyMeasurable 2 (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]
      exact Thermal.directionBound D p p z.1
    exact hG.fun_mul hb
  have hInt : (∫ z, G z*x z.1 ∂Q) = ∫ ω, Path.read D q G ω*x ω ∂P := by
    rw [Measure.integral_compProd (hMul.integrable le_top)]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    change (∫ σ, G (ω,σ)*x ω ∂Path.draw D q ω) = (∫ σ, G (ω,σ) ∂Path.draw D q ω)*x ω
    exact integral_mul_const _ _
  unfold earlierChildPayoff
  calc
    _ = ∫ ω, Path.read D q (fun z => F z*Path.X D q z) ω*x ω ∂P := by
      apply integral_congr_ae
      filter_upwards [read_centeredLeaf D hρ p] with ω hw
      rw [hw]
    _ = (∫ ω,Path.read D q G ω*x ω ∂P) + ∫ ω,Path.read D q H ω*x ω ∂P := by
      simp_rw [hSplit,add_mul]
      exact integral_add ((Delay.bounded_mul hGr hx).integrable le_top) ((Delay.bounded_mul hHr hx).integrable le_top)
    _ = _ := by rw [hH0,add_zero,← hInt]

end
end SKSharp.Energy
