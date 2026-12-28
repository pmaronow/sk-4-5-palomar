module
public import EnergyForkRegression
public import LowerWindowScore
public import PathPartner

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

abbrev ForkSample (D : Trial) := Sample D × (MomentBranch D × MomentBranch D)

def forkPredictionError (D : Trial) (p : Level) (z : ForkSample D) : ℝ :=
  ⟪Path.branchSpin D z.2.1,Path.branchResidual D p z.2.2⟫_ℝ

def forkCenteredOverlap (D : Trial) (q : Level) (z : ForkSample D) : ℝ :=
  QuantitativePaper.overlap D.N z.2.1.2 z.2.2.2 - selfOverlap D q z.1

theorem forkPredictionError_measurable (D : Trial) (p : Level) : Measurable (forkPredictionError D p) :=
  ((Path.branchSpin_measurable D).comp measurable_snd.fst).inner
    ((Path.branchResidual_measurable D p).comp measurable_snd.snd)

theorem forkPredictionError_bound (D : Trial) (p : Level) (z : ForkSample D) : |forkPredictionError D p z| ≤ 2 := by
  unfold forkPredictionError
  exact (abs_real_inner_le_norm _ _).trans (by rw [Path.branchSpin_norm,one_mul]; exact Path.branchResidual_norm D p _)

theorem forkCenteredOverlap_measurable (D : Trial) (q : Level) : Measurable (forkCenteredOverlap D q) := by
  let F := fun σ : Configuration D.N × Configuration D.N => QuantitativePaper.overlap D.N σ.1 σ.2
  let T := fun z : ForkSample D => (z.2.1.2,z.2.2.2)
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable T := measurable_snd.fst.snd.prodMk measurable_snd.snd.snd
  have hf : Measurable (F ∘ T) := hF.comp hT
  have hg := (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp
    (measurable_fst : Measurable (fun z : ForkSample D => z.1))
  exact hf.sub hg

theorem forkCenteredOverlap_bound (D : Trial) (q : Level)
    (z : ForkSample D) : |forkCenteredOverlap D q z| ≤ 2 := by
  have hs := Path.selfOverlap_eq_normSq D q (show Path.Point D from z.1)
  have hx := Path.meanNorm D q (show Path.Point D from z.1)
  unfold forkCenteredOverlap
  rw [hs]
  have hb := (abs_sub _ _).trans (add_le_add (abs_vectorOverlap_le_one D.positiveSize z.2.1.2 z.2.2.2)
    ((abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) hx 2)))
  exact hb.trans_eq (by norm_num)

theorem forkPredictionError_sq_le_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) :
    (∫ z, (forkPredictionError D p z)^2 ∂momentForkLaw D q p) ≤ physicalThermalSquare D q := by
  let K := momentBranchKernel D q p
  let P := momentForkLaw D q p
  let X := fun z => (forkPredictionError D p z)^2
  let Y := fun z => (forkCenteredOverlap D q z)^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsMarkovKernel K := (Path.forkEntrance D hN hρ q p hqp).1
  have hM := forkMarginals D hN hρ q p hqp
  have : IsProbabilityMeasure P := hM.1
  have hXm : Measurable X := (forkPredictionError_measurable D p).pow_const 2
  have hYm : Measurable Y := (forkCenteredOverlap_measurable D q).pow_const 2
  have hXb (z : ForkSample D) : ‖X z‖ ≤ 4 := by
    simpa only [X,norm_pow,Real.norm_eq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (forkPredictionError_bound D p z) 2
  have hYb (z : ForkSample D) : ‖Y z‖ ≤ 4 := by
    simpa only [Y,norm_pow,Real.norm_eq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (forkCenteredOverlap_bound D q z) 2
  have hXi : Integrable X P := Integrable.of_bound hXm.aestronglyMeasurable 4 (.of_forall hXb)
  have hYi : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable 4 (.of_forall hYb)
  have hI : (∫ z, X z ∂P) ≤ ∫ z, Y z ∂P := by
    rw [show (∫ z, X z ∂P) = ∫ ω, ∫ z, X (ω,z) ∂(K ×ₖ K) ω ∂physicalLaw D from Measure.integral_compProd hXi,
      show (∫ z, Y z ∂P) = ∫ ω, ∫ z, Y (ω,z) ∂(K ×ₖ K) ω ∂physicalLaw D from Measure.integral_compProd hYi]
    refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
      hYi.integral_compProd ?_
    filter_upwards [branch_prediction_uniform D hN hρ hqp] with ω hω
    rw [Kernel.prod_apply]
    have hxm : Measurable (fun z => X (ω,z)) := hXm.comp measurable_prodMk_left
    have hym : Measurable (fun z => Y (ω,z)) := hYm.comp measurable_prodMk_left
    have hx : Integrable (fun z => X (ω,z)) ((K ω).prod (K ω)) := Integrable.of_bound hxm.aestronglyMeasurable 4
      (.of_forall fun z => hXb (ω,z))
    have hy : Integrable (fun z => Y (ω,z)) ((K ω).prod (K ω)) := Integrable.of_bound hym.aestronglyMeasurable 4
      (.of_forall fun z => hYb (ω,z))
    rw [integral_prod _ hx,integral_prod _ hy]
    apply integral_mono hx.integral_prod_left hy.integral_prod_left
    intro z
    let v := Path.branchSpin D z
    let c := selfOverlap D q ω
    have hc : c ∈ Icc (0:ℝ) 1 := by
      unfold c
      rw [Path.selfOverlap_eq_normSq D q (show Path.Point D from ω)]
      exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D q (show Path.Point D from ω)) 2).trans_eq (one_pow _)⟩
    have he := hω (⟨v,(Path.branchSpin_norm D z).le⟩,⟨c,hc⟩)
    change (∫ b, branchProjectedSq D p v b ∂K ω) ≤ ∫ b, branchCenteredSq D v c b ∂K ω at he
    have hEq (b : MomentBranch D) : branchCenteredSq D v c b = Y (ω,z,b) := by
      change (⟪Path.unitSpin D z.2,Path.unitSpin D b.2⟫_ℝ-c)^2 = _
      rw [Path.spin_overlap]
      rfl
    simp_rw [hEq] at he
    exact he
  refine hI.trans_eq ?_
  let T (z : ForkSample D) : Sample D × (Configuration D.N × Configuration D.N) := (z.1,z.2.1.2,z.2.2.2)
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)
  let F := fun z : Sample D × (Configuration D.N × Configuration D.N) =>
    (QuantitativePaper.overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2
  have hF : Measurable F := by
    let G := fun σ : Configuration D.N × Configuration D.N => QuantitativePaper.overlap D.N σ.1 σ.2
    have hG : Measurable G := measurable_of_finite G
    exact ((hG.comp measurable_snd).sub ((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp
      measurable_fst)).pow_const 2
  change (∫ z, F (T z) ∂P) = ∫ z, F z ∂replicaLaw D q
  rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable,show P.map T = replicaLaw D q from hM.2.1]

end
end SKSharp.Energy
