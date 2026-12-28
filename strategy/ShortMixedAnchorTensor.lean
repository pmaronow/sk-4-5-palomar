module
public import ShortMixedAnchorTrim
public import HeatNamedReadout

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

theorem Spine.nativeWeight_measurable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (S : Spine X) : Measurable (S.nativeWeight D μ F) := by
  induction S with
  | hole => exact measurable_const
  | fork q L S R ih =>
    have hX := measurable_anisotropicNativeObservation D μ q
    exact (((conditionalForestTensor_data D μ F q L).1.comp hX).mul
      ((conditionalForestTensor_data D μ F q R).1.comp hX)).mul ih

def Spine.anchoredTensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (A : Multiset X) (F : X → Configuration n → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) : ℝ :=
  ∫ ω, W ω.1 * ((A.map fun x => F x ω.2).prod*S.nativeWeight D μ F ω.1)
    ∂anisotropicMeasureSpinPathLaw D μ s

theorem Spine.anchoredTensor_trimSide (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (hS : S.sideOrdered) (A : Multiset X) (F : X → Configuration n → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (keep : X → Prop) (hF : ∀ x,¬keep x → ∀ σ,F x σ=1) :
    S.anchoredTensor D μ s A F W = (S.trimSide keep).anchoredTensor D μ s (A.filter keep) F W := by
  unfold Spine.anchoredTensor
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only
    rw [S.nativeWeight_trimSide D μ F keep hF hS]
    have he : ((A.filter (fun x => ¬keep x)).map fun x => F x ω.2).prod=1 := by
      rw [show ((A.filter (fun x => ¬keep x)).map fun x => F x ω.2)=
        ((A.filter (fun x => ¬keep x)).map fun _ => (1:ℝ)) from
          Multiset.map_congr rfl fun x hx => hF x (Multiset.mem_filter.mp hx).2 ω.2,
        Multiset.prod_map_one]
    nth_rw 1 [← Multiset.filter_add_not keep A]
    rw [Multiset.map_add,Multiset.prod_add,he,mul_one]

theorem Spine.anchoredTensor_sideLaw (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (A : Multiset X) (F : X → Configuration n → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable W) {B : ℝ} (hB : ∀ z, ‖W z‖≤B) :
    S.anchoredTensor D μ s A F W =
      ∫ z, W z.1.1*tensor F (S.sideSpinShape A) (S.readSideSpin A z) ∂S.sideSpinLaw D μ s := by
  let ν := anisotropicMeasureSpinPathLaw D μ s
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := outcomeSingleton (S := Configuration n) (S.sideSpinShape A)
  let _ := S.sideKernel_markov D μ
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (anisotropicMeasureSpinPathLaw D μ s))
  let f (z : (AnisotropicDisorderBrownianSample n × Configuration n) × Spine.SideOutcome n S) :=
    W z.1.1*tensor F (S.sideSpinShape A) (S.readSideSpin A z)
  have hf : Measurable f := (hW.comp measurable_fst.fst).mul
    ((measurable_of_finite (tensor F (S.sideSpinShape A))).comp (S.readSideSpin_measurable A))
  let _ : IsProbabilityMeasure (S.sideSpinLaw D μ s) := by unfold Spine.sideSpinLaw; infer_instance
  have hb : ∀ z, ‖f z‖≤B*∑ y : Outcome (Configuration n) (S.sideSpinShape A), ‖tensor F (S.sideSpinShape A) y‖ := by
    intro z
    unfold f
    rw [norm_mul]
    exact mul_le_mul (hB _) (Finset.single_le_sum (fun y _ => norm_nonneg (tensor F (S.sideSpinShape A) y))
      (Finset.mem_univ (S.readSideSpin A z))) (norm_nonneg _) ((norm_nonneg _).trans (hB z.1.1))
  have hi := Integrable.of_bound (μ := S.sideSpinLaw D μ s) hf.aestronglyMeasurable _ (.of_forall hb)
  change S.anchoredTensor D μ s A F W = ∫ z,f z ∂S.sideSpinLaw D μ s
  rw [show (∫ z, f z ∂S.sideSpinLaw D μ s) =
      ∫ ω, ∫ y, f (ω,y) ∂S.sideKernel D μ ω.1 ∂ν from Measure.integral_compProd hi]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    have he (y : Spine.SideOutcome n S) : f (ω,y) =
        (W ω.1*(A.map fun x => F x ω.2).prod)*forestTensor F S.sideShape y := by
      simp only [f,Spine.sideSpinShape,Spine.readSideSpin,tensor,forestTensor,mul_one]
      ring
    simp_rw [he]
    rw [integral_const_mul,S.sideKernel_tensor]
    ring

def Spine.anchoredNamed (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (A : Multiset X) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) : ℝ :=
  ∑ a, F a*S.anchoredTensor D μ s A (indicatorObs (fun _ _ => 1) M a) W

theorem Spine.anchoredNamed_sideLaw (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (A : Multiset X) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable W) {B : ℝ} (hB : ∀ z, ‖W z‖≤B)
    (hc : ∀ x∈M, (S.plug (.leaf A)).labels.count x=1) :
    S.anchoredNamed D μ s A M F W =
      ∫ z, W z.1.1*F (readNames M (S.sideSpinShape A) (S.readSideSpin A z)) ∂S.sideSpinLaw D μ s := by
  let H (a : Assignment (Configuration n) M) := indicatorObs (fun _ _ => 1) M a
  let Z := S.sideSpinShape A
  have hZ (x : X) (hx : x∈M) : (shapeLabels Z).count x=1 := by
    rw [show shapeLabels Z=(S.plug (.leaf A)).labels from S.sideSpinShape_labels A]
    exact hc x hx
  have hi (a : Assignment (Configuration n) M) : Integrable (fun z => W z.1.1*(F a*tensor (H a) Z (S.readSideSpin A z)))
      (S.sideSpinLaw D μ s) := by
    let _ := S.sideKernel_markov D μ
    let _ : IsProbabilityMeasure (S.sideSpinLaw D μ s) := by unfold Spine.sideSpinLaw; infer_instance
    let _ := outcomeSingleton (S := Configuration n) Z
    have hJ : Measurable (fun y : Outcome (Configuration n) Z => F a*tensor (H a) Z y) := measurable_of_finite _
    refine Integrable.of_bound ((hW.comp measurable_fst.fst).mul (hJ.comp (S.readSideSpin_measurable A))).aestronglyMeasurable
      (B*∑ y : Outcome (Configuration n) Z, ‖F a*tensor (H a) Z y‖) (.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (hB _) (Finset.single_le_sum (fun y _ => norm_nonneg (F a*tensor (H a) Z y))
      (Finset.mem_univ (S.readSideSpin A z))) (norm_nonneg _) ((norm_nonneg _).trans (hB z.1.1))
  unfold Spine.anchoredNamed
  simp_rw [S.anchoredTensor_sideLaw D μ s A _ W hW hB,← integral_const_mul,mul_left_comm _ (W _)]
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [← Finset.mul_sum,sum_indicator_tensor M F Z (S.readSideSpin A z) hZ]

theorem Spine.anchoredNamed_trimSide (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (hS : S.sideOrdered) (A : Multiset X) (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (keep : X → Prop) (hM : ∀ x∈M,keep x) :
    S.anchoredNamed D μ s A M F W =
      (S.trimSide keep).anchoredNamed D μ s (A.filter keep) M F W := by
  unfold Spine.anchoredNamed
  apply Finset.sum_congr rfl
  intro a _
  rw [S.anchoredTensor_trimSide D μ s hS A _ W keep]
  intro x hx y
  unfold indicatorObs
  split_ifs with h
  · exact False.elim (hx (hM x h))
  · rfl

end
end SKSharp.Heat
