module
public import EnergySpineTensor
public import ShortThermalNamedProduct

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Classical
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat.Spine
noncomputable section

variable {n : ℕ} {X : Type}
variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

def sideShape : Spine X → CompactForestShape X
  | .hole => .nil
  | .fork _ l s r => .cons (.fork (forestShapeOf l).1) (.cons (.fork (forestShapeOf r).1) s.sideShape)

abbrev SideOutcome (n : ℕ) (S : Spine X) := ForestOutcome (Configuration n) S.sideShape

def sideKernel : (S : Spine X) → Kernel (AnisotropicDisorderBrownianSample n) (SideOutcome n S)
  | .hole => Kernel.const _ (Measure.dirac ())
  | .fork q l s r =>
    let L := forestKernel D μ q (forestShapeOf l).1 (forestShapeOf l).2
    let R := forestKernel D μ q (forestShapeOf r).1 (forestShapeOf r).2
    let Xq := anisotropicNativeObservation D μ q
    let hXq := measurable_anisotropicNativeObservation D μ q
    L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ sideKernel s)

theorem sideKernel_markov (S : Spine X) : IsMarkovKernel (S.sideKernel D μ) := by
  induction S with
  | hole =>
    exact inferInstanceAs (IsMarkovKernel (Kernel.const (AnisotropicDisorderBrownianSample n) (Measure.dirac ())))
  | fork q l s r hs =>
    let L := forestKernel D μ q (forestShapeOf l).1 (forestShapeOf l).2
    let R := forestKernel D μ q (forestShapeOf r).1 (forestShapeOf r).2
    let Xq := anisotropicNativeObservation D μ q
    let hXq := measurable_anisotropicNativeObservation D μ q
    let _ : IsMarkovKernel L := forestKernel_markov D μ q _ _
    let _ : IsMarkovKernel R := forestKernel_markov D μ q _ _
    let _ : IsMarkovKernel (s.sideKernel D μ) := hs
    change IsMarkovKernel (L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ s.sideKernel D μ))
    infer_instance

theorem sideKernel_tensor (F : X → Configuration n → ℝ) (S : Spine X)
    (ω : AnisotropicDisorderBrownianSample n) :
    (∫ y, forestTensor F S.sideShape y ∂S.sideKernel D μ ω) = S.nativeWeight D μ F ω := by
  induction S with
  | hole =>
    change (∫ _ : Unit, (1:ℝ) ∂Measure.dirac ()) = 1
    rw [integral_dirac]
  | fork q l s r hs =>
    let L := forestKernel D μ q (forestShapeOf l).1 (forestShapeOf l).2
    let R := forestKernel D μ q (forestShapeOf r).1 (forestShapeOf r).2
    let Xq := anisotropicNativeObservation D μ q
    let hXq := measurable_anisotropicNativeObservation D μ q
    let _ : IsMarkovKernel L := forestKernel_markov D μ q _ _
    let _ : IsMarkovKernel R := forestKernel_markov D μ q _ _
    let _ : IsMarkovKernel (s.sideKernel D μ) := s.sideKernel_markov D μ
    change (∫ y, forestTensor F (forestShapeOf l).1 y.1 *
      (forestTensor F (forestShapeOf r).1 y.2.1 * forestTensor F s.sideShape y.2.2)
        ∂(L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ s.sideKernel D μ)) ω) = _
    rw [Kernel.prod_apply,
      integral_prod_mul (forestTensor F (forestShapeOf l).1)
        (fun y : ForestOutcome (Configuration n) (forestShapeOf r).1 × SideOutcome n s =>
          forestTensor F (forestShapeOf r).1 y.1 * forestTensor F s.sideShape y.2),
      Kernel.prod_apply, integral_prod_mul, hs]
    rw [Kernel.comap_apply, Kernel.comap_apply]
    change (∫ y, forestTensor F (forestShapeOf l).1 y ∂(L (Xq ω))) *
      ((∫ y, forestTensor F (forestShapeOf r).1 y ∂(R (Xq ω))) * s.nativeWeight D μ F ω) = _
    rw [← conditionalForestTensor_eq, ← conditionalForestTensor_eq,
      realize_forestShapeOf, realize_forestShapeOf, nativeWeight]
    exact (mul_assoc _ _ _).symm

def sideSpinLaw (s₀ : ℝ) (S : Spine X) :
    Measure ((AnisotropicDisorderBrownianSample n × Configuration n) × SideOutcome n S) :=
  anisotropicMeasureSpinPathLaw D μ s₀ ⊗ₘ
    (S.sideKernel D μ).comap Prod.fst measurable_fst

theorem sideSpinLaw_tensor (s₀ : ℝ) (S : Spine X) (F : X → Configuration n → ℝ)
    (f : Configuration n → ℝ) :
    (∫ y, forestTensor F S.sideShape y.2 * f y.1.2 ∂S.sideSpinLaw D μ s₀) =
      ∫ ω, S.nativeWeight D μ F ω.1 * f ω.2 ∂anisotropicMeasureSpinPathLaw D μ s₀ := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := S.sideKernel_markov D μ
  let _ : IsProbabilityMeasure (anisotropicMeasureSpinPathLaw D μ s₀) := by infer_instance
  let G := fun y : (AnisotropicDisorderBrownianSample n × Configuration n) × SideOutcome n S =>
    forestTensor F S.sideShape y.2 * f y.1.2
  let A := ∑ y : SideOutcome n S, ‖forestTensor F S.sideShape y‖
  let B := ∑ σ : Configuration n, ‖f σ‖
  have hA (y : SideOutcome n S) : ‖forestTensor F S.sideShape y‖ ≤ A :=
    Finset.single_le_sum (fun y _ => norm_nonneg (forestTensor F S.sideShape y)) (Finset.mem_univ y)
  have hB (σ : Configuration n) : ‖f σ‖ ≤ B :=
    Finset.single_le_sum (fun τ _ => norm_nonneg (f τ)) (Finset.mem_univ σ)
  have hG : Measurable G :=
    ((measurable_of_finite (forestTensor F S.sideShape)).comp measurable_snd).mul
      ((measurable_of_finite f).comp measurable_fst.snd)
  have hGb (y) : ‖G y‖ ≤ A*B := by
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA y.2))
  have hGi : Integrable G (S.sideSpinLaw D μ s₀) := by
    unfold sideSpinLaw
    exact Integrable.of_bound hG.aestronglyMeasurable (A*B) (.of_forall hGb)
  rw [show (∫ y, G y ∂S.sideSpinLaw D μ s₀) =
    ∫ ω, ∫ y, G (ω,y) ∂(S.sideKernel D μ).comap Prod.fst measurable_fst ω
        ∂anisotropicMeasureSpinPathLaw D μ s₀ from Measure.integral_compProd hGi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  rw [Kernel.comap_apply]
  simp only [G, integral_mul_const, sideKernel_tensor]

theorem sideShape_labels (S : Spine X) : forestShapeLabels S.sideShape = S.labels := by
  induction S with
  | hole => rfl
  | fork q l s r hs =>
    have he (t : CompactForest X) : forestShapeLabels (forestShapeOf t).1 = CompactTree.forestLabels t := by
      rw [← labels_realizeForest _ (forestShapeOf t).2, realize_forestShapeOf]
    simp only [sideShape, forestShapeLabels, shapeLabels, he, hs, labels]
    ac_rfl

def sideSpinShape (S : Spine X) (A : Multiset X) : CompactShape X :=
  .fork (.cons (.fork S.sideShape) (.cons (.leaf A) .nil))

theorem sideSpinShape_labels (S : Spine X) (A : Multiset X) :
    shapeLabels (S.sideSpinShape A) = (S.plug (.leaf A)).labels := by
  rw [plug_labels]
  simp only [sideSpinShape, shapeLabels, forestShapeLabels, sideShape_labels, CompactTree.labels, add_zero]

def readSideSpin (S : Spine X) (A : Multiset X) :
    (AnisotropicDisorderBrownianSample n × Configuration n) × SideOutcome n S →
      Outcome (Configuration n) (S.sideSpinShape A) :=
  fun y => (y.2,y.1.2,())

theorem readSideSpin_measurable (S : Spine X) (A : Multiset X) :
    Measurable (S.readSideSpin (n := n) A) :=
  measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_const)

theorem namedSideSpin_tensor (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0) (A : Multiset X)
    (F : X → Configuration n → ℝ) :
    let T := shapeOf (S.plug (.leaf A))
    (∫ σ, tensor F T.1 σ ∂spinLaw D μ s₀ T.1 T.2) =
      ∫ y, tensor F (S.sideSpinShape A) (S.readSideSpin A y) ∂S.sideSpinLaw D μ s₀ := by
  dsimp only
  rw [conditionalTensor_root, realize_shapeOf, S.native_root_terminal D μ F s₀ hS A]
  simp only [sideSpinShape, readSideSpin, tensor, forestTensor, mul_one]
  exact (S.sideSpinLaw_tensor D μ s₀ F (fun σ => (A.map fun x => F x σ).prod)).symm

theorem namedSideSpin_integral (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0) (A : Multiset X)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x ∈ M, (S.plug (.leaf A)).labels.count x = 1) :
    let T := shapeOf (S.plug (.leaf A))
    (∫ σ, F (readNames M T.1 σ) ∂spinLaw D μ s₀ T.1 T.2) =
      ∫ y, F (readNames M (S.sideSpinShape A) (S.readSideSpin A y)) ∂S.sideSpinLaw D μ s₀ := by
  let T := shapeOf (S.plug (.leaf A))
  let _ := spinLaw_probability D μ s₀ T.1 T.2
  let _ := S.sideKernel_markov D μ
  let _ : IsProbabilityMeasure (anisotropicMeasureSpinPathLaw D μ s₀) := by infer_instance
  let _ : IsProbabilityMeasure (S.sideSpinLaw D μ s₀) := by unfold sideSpinLaw; infer_instance
  have hMT (x : X) (hx : x ∈ M) : (shapeLabels T.1).count x = 1 := by
    rw [← labels_realize _ T.2, realize_shapeOf]
    exact hM x hx
  have hMS (x : X) (hx : x ∈ M) : (shapeLabels (S.sideSpinShape A)).count x = 1 := by
    rw [sideSpinShape_labels]
    exact hM x hx
  let _ := outcomeSingleton (S := Configuration n) (S.sideSpinShape A)
  dsimp only
  rw [← joint_integral M F T.1 _ hMT]
  have hT (a : Assignment (Configuration n) M) :
      (∫ σ, tensor (indicatorObs (fun _ _ => 1) M a) T.1 σ ∂spinLaw D μ s₀ T.1 T.2) =
        ∫ y, tensor (indicatorObs (fun _ _ => 1) M a) (S.sideSpinShape A) (S.readSideSpin A y)
          ∂S.sideSpinLaw D μ s₀ :=
    S.namedSideSpin_tensor D μ s₀ hS A _
  trans ∑ a : Assignment (Configuration n) M, ∫ y, F a *
    tensor (indicatorObs (fun _ _ => 1) M a) (S.sideSpinShape A) (S.readSideSpin A y) ∂S.sideSpinLaw D μ s₀
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact (congrArg (fun g : ℝ => F a*g) (hT a)).trans (integral_const_mul _ _).symm
  · have hi (a : Assignment (Configuration n) M) :
        Integrable (fun y => F a * tensor (indicatorObs (fun _ _ => 1) M a)
          (S.sideSpinShape A) (S.readSideSpin A y)) (S.sideSpinLaw D μ s₀) :=
      (Integrable.of_finite (f := fun z => F a * tensor (indicatorObs (fun _ _ => 1) M a)
        (S.sideSpinShape A) z) (μ := (S.sideSpinLaw D μ s₀).map (S.readSideSpin A))).comp_measurable
          (S.readSideSpin_measurable A)
    rw [← integral_finsetSum _ (fun a _ => hi a)]
    exact integral_congr_ae (.of_forall fun y => sum_indicator_tensor M F _ _ hMS)

end
end SKSharp.Heat.Spine
