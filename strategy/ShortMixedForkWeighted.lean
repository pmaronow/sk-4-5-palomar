module
public import ShortMixedAnchorFork
public import ShortMixedForestPair
public import PlacementCount

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape CompactTree
variable {X : Type} {n : ℕ}
local infixr:65 " +++ " => CompactForest.append

set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

theorem Spine.forkLaw_weighted_factor (s : ℝ) (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (F : SideOutcome n S → ℝ) (G : ForkOutcome n P → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable W)
    {B : ℝ} (hWB : ∀ ω,‖W ω‖≤B) :
    (∫ y, W y.1*(F y.2.1*G y.2.2) ∂S.forkLaw D μ s p P) =
      ∫ ω, W ω*((∫ y, F y ∂S.sideKernel D μ ω) *
        (∫ z, G z ∂(forestKernel D μ p (forestShapeOf P).1 (forestShapeOf P).2)
          (anisotropicNativeObservation D μ p ω))) ∂anisotropicMeasureSampleLaw D μ s := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration n) (forestShapeOf P).1
  let _ := S.forkKernel_markov D μ p P
  let _ := S.sideKernel_markov D μ
  let _ := forestKernel_markov D μ p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := S.forkLaw_probability D μ s p P
  let C := ∑ i : SideOutcome n S × ForkOutcome n P,‖F i.1*G i.2‖
  have hC : 0≤C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB (i : SideOutcome n S × ForkOutcome n P) : ‖F i.1*G i.2‖≤C :=
    Finset.single_le_sum (fun j _ => norm_nonneg (F j.1*G j.2)) (Finset.mem_univ i)
  have hM : Measurable (fun y : AnisotropicDisorderBrownianSample n×(SideOutcome n S×ForkOutcome n P) =>
      W y.1*(F y.2.1*G y.2.2)) :=
    (hW.comp measurable_fst).mul ((measurable_of_finite (fun y : SideOutcome n S × ForkOutcome n P =>
      F y.1*G y.2)).comp measurable_snd)
  have hi : Integrable (fun y => W y.1*(F y.2.1*G y.2.2)) (S.forkLaw D μ s p P) :=
    Integrable.of_bound hM.aestronglyMeasurable (B*C) (.of_forall fun y =>
      (norm_mul _ _).trans_le (mul_le_mul (hWB y.1) (hB y.2) (norm_nonneg _) ((norm_nonneg _).trans (hWB y.1))))
  unfold Spine.forkLaw
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only
    rw [integral_const_mul,Spine.forkKernel,Kernel.prod_apply,integral_prod_mul,Kernel.comap_apply]

theorem Spine.anchoredTensor_forkLaw (s : ℝ) (F : X → Configuration n → ℝ) (S P : Spine X)
    (q : ClockLevel) (L R : CompactForest X) (A : Multiset X) (hS : S.ordered 0)
    (hCut : S.cut 0≤q) (hP : P.ordered q)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] W)
    {C : ℝ} (hC : ∀ ω,‖W ω‖≤C) :
    let U := L +++ .cons (P.plug (.leaf A)) R
    (S.attach (.fork q L P R)).anchoredTensor D μ s A F W =
      ∫ y, W y.1 * tensor F (S.continuationShape (.fork q U)) (S.readFork q U y) ∂S.forkLaw D μ s q U := by
  intro U
  rw [S.anchoredTensor_attach_fork D μ s F P q L R A hS hCut hP W hW hC]
  change (∫ ω, W ω*(S.nativeWeight D μ F ω*conditionalForestTensor D μ F q U
    (anisotropicNativeObservation D μ q ω)) ∂anisotropicMeasureSampleLaw D μ s)=
    ∫ y,W y.1*(forestTensor F S.sideShape y.2.1*(forestTensor F (forestShapeOf U).1 y.2.2*1)) ∂S.forkLaw D μ s q U
  simp only [mul_one]
  rw [S.forkLaw_weighted_factor D μ s q U _ _ W (hW.mono ((anisotropicBrownianFiltration n).le _) le_rfl) hC]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only
    rw [S.sideKernel_tensor D μ F,← conditionalForestTensor_eq,realize_forestShapeOf]

theorem Spine.anchoredNamed_forkLaw (s : ℝ) (S P : Spine X)
    (q : ClockLevel) (L R : CompactForest X) (A : Multiset X) (hS : S.ordered 0)
    (hCut : S.cut 0≤q) (hP : P.ordered q) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] W)
    {C : ℝ} (hC : ∀ ω,‖W ω‖≤C)
    (hM : ∀ x∈M,(S.plug (.fork q (L +++ .cons (P.plug (.leaf A)) R))).labels.count x=1) :
    let U := L +++ .cons (P.plug (.leaf A)) R
    (S.attach (.fork q L P R)).anchoredNamed D μ s A M F W =
      ∫ y,W y.1 * F (readNames M (S.continuationShape (.fork q U)) (S.readFork q U y)) ∂S.forkLaw D μ s q U := by
  intro U
  let T : CompactTree X := .fork q U
  let _ := outcomeSingleton (S := Configuration n) (S.continuationShape T)
  let _ := S.forkLaw_probability D μ s q U
  let K := S.forkLaw D μ s q U
  have hWm : Measurable W := hW.mono ((anisotropicBrownianFiltration n).le _) le_rfl
  have hMS (x : X) (hx : x∈M) : (shapeLabels (S.continuationShape T)).count x=1 := by
    rw [continuationShape_labels]
    exact hM x hx
  unfold Spine.anchoredNamed
  simp_rw [S.anchoredTensor_forkLaw D μ s _ P q L R A hS hCut hP W hW hC]
  let f (a : Assignment (Configuration n) M) (z : Outcome (Configuration n) (S.continuationShape T)) :=
    F a*tensor (indicatorObs (fun _ _ => 1) M a) (S.continuationShape T) z
  have hi (a : Assignment (Configuration n) M) : Integrable (fun y => W y.1 * f a (S.readFork q U y)) K := by
    let J := ∑ z : Outcome (Configuration n) (S.continuationShape T),‖f a z‖
    have hB (z : Outcome (Configuration n) (S.continuationShape T)) : ‖f a z‖≤J :=
      Finset.single_le_sum (fun v _ => norm_nonneg (f a v)) (Finset.mem_univ z)
    refine Integrable.of_bound ((hWm.comp measurable_fst).mul ((measurable_of_finite (f a)).comp
      (S.readFork_measurable q U))).aestronglyMeasurable (C*J) (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul (hC y.1) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hC y.1))
  trans ∑ a, ∫ y,W y.1*f a (S.readFork q U y) ∂K
  · apply Finset.sum_congr rfl
    intro a _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y => by dsimp only [f,T,U]; ring
  · rw [← integral_finsetSum _ (fun a _ => hi a)]
    apply integral_congr_ae
    exact .of_forall fun y => by
      dsimp only
      simp only [f,←Finset.mul_sum,sum_indicator_tensor M F _ _ hMS]
      rfl

end
end SKSharp.Heat
