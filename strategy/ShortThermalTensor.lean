module
public import ShortThermalRelabel
public import ShortThermalCompactThree

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativeFollowup QuantitativePaper
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat
noncomputable section

variable {n : ℕ} {X Y : Type}

mutual
  def conditionalTensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) :
      CompactTree X → AnisotropicObservationState n → ℝ
    | .leaf A => SKSharp.Thermal.terminalRead D μ a (fun σ => (A.map fun x => F x σ).prod)
    | .fork q ts => fun z =>
      ∫ y, conditionalForestTensor D μ F q ts y ∂anisotropicObservationTransition D μ a q z
  def conditionalForestTensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) :
      CompactForest X → AnisotropicObservationState n → ℝ
    | .nil => fun _ => 1
    | .cons t ts => fun z => conditionalTensor D μ F a t z * conditionalForestTensor D μ F a ts z
end

mutual
  theorem conditionalTensor_eq (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) (t : CompactShape X) (q : clocks t)
      (z : AnisotropicObservationState n) :
      conditionalTensor D μ F a (realize t q) z = ∫ σ, tensor F t σ ∂kernel D μ a t q z := by
    cases t with
    | leaf A => rfl
    | fork ts =>
      let _ := forestOutcomeSingleton (S := Configuration n) ts
      let _ : IsMarkovKernel (forestKernel D μ q.1 ts q.2) := forestKernel_markov D μ q.1 ts q.2
      change (∫ y, conditionalForestTensor D μ F q.1 (realizeForest ts q.2) y
          ∂anisotropicObservationTransition D μ a q.1 z) =
        (∫ σ, forestTensor F ts σ ∂(forestKernel D μ q.1 ts q.2 ∘ₖ
          anisotropicObservationTransition D μ a q.1) z)
      rw [Kernel.integral_comp Integrable.of_finite]
      exact integral_congr_ae (.of_forall fun y => conditionalForestTensor_eq D μ F q.1 ts q.2 y)
  theorem conditionalForestTensor_eq (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) (ts : CompactForestShape X) (q : forestClocks ts)
      (z : AnisotropicObservationState n) :
      conditionalForestTensor D μ F a (realizeForest ts q) z =
        ∫ σ, forestTensor F ts σ ∂forestKernel D μ a ts q z := by
    cases ts with
    | nil =>
      change 1 = ∫ _ : Unit, (1:ℝ) ∂Measure.dirac ()
      rw [integral_dirac]
    | cons t ts =>
      let _ := outcomeSingleton (S := Configuration n) t
      let _ := forestOutcomeSingleton (S := Configuration n) ts
      let _ := kernel_markov D μ a t q.1
      let _ := forestKernel_markov D μ a ts q.2
      change conditionalTensor D μ F a (realize t q.1) z *
        conditionalForestTensor D μ F a (realizeForest ts q.2) z =
          ∫ σ, tensor F t σ.1 * forestTensor F ts σ.2 ∂
            (kernel D μ a t q.1 ×ₖ forestKernel D μ a ts q.2) z
      rw [Kernel.prod_apply, integral_prod_mul,
        ← conditionalTensor_eq D μ F a t q.1 z, ← conditionalForestTensor_eq D μ F a ts q.2 z]
end

theorem conditionalTensor_root (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (F : X → Configuration n → ℝ) (t : CompactShape X) (q : clocks t) :
    (∫ σ, tensor F t σ ∂spinLaw D μ a t q) =
      ∫ z, conditionalTensor D μ F 0 (realize t q) z ∂anisotropicObservationInitialLaw D μ a := by
  let _ := outcomeSingleton (S := Configuration n) t
  let _ : IsMarkovKernel (kernel D μ 0 t q) := kernel_markov D μ 0 t q
  rw [spinLaw, Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite, Kernel.const_apply]
  exact integral_congr_ae (.of_forall fun z => (conditionalTensor_eq D μ F 0 t q z).symm)

def CompactForest.append : CompactForest X → CompactForest X → CompactForest X
  | .nil, ts => ts
  | .cons t ts, us => .cons t (ts.append us)

theorem conditionalForestTensor_append (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (a : ClockLevel) (ts us : CompactForest X)
    (z : AnisotropicObservationState n) :
    conditionalForestTensor D μ F a (ts.append us) z =
      conditionalForestTensor D μ F a ts z * conditionalForestTensor D μ F a us z := by
  cases ts with
  | nil => simp only [CompactForest.append, conditionalForestTensor, one_mul]
  | cons t ts =>
    simp only [CompactForest.append,conditionalForestTensor,
      conditionalForestTensor_append D μ F a ts us z]
    rw [mul_assoc]
termination_by structural ts

theorem conditionalForestTensor_swap (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (a : ClockLevel) (t u : CompactTree X)
    (ts : CompactForest X) (z : AnisotropicObservationState n) :
    conditionalForestTensor D μ F a (.cons t (.cons u ts)) z =
      conditionalForestTensor D μ F a (.cons u (.cons t ts)) z := by
  simp only [conditionalForestTensor]
  ring

theorem conditionalTensor_sameClock (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (q : ClockLevel) (ts : CompactForest X)
    (z : AnisotropicObservationState n) :
    conditionalTensor D μ F q (.fork q ts) z = conditionalForestTensor D μ F q ts z := by
  simp only [conditionalTensor,anisotropicObservationTransition_same_time,Kernel.id_apply,integral_dirac]

theorem conditionalTensor_flatten (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (a q : ClockLevel) (L T R : CompactForest X)
    (z : AnisotropicObservationState n) :
    conditionalTensor D μ F a (.fork q (L.append (.cons (.fork q T) R))) z =
      conditionalTensor D μ F a (.fork q (L.append (T.append R))) z := by
  rw [conditionalTensor, conditionalTensor]
  exact integral_congr_ae (.of_forall fun _ => by
    simp only [conditionalForestTensor_append, conditionalForestTensor, conditionalTensor_sameClock])

mutual
  def CompactTree.decorate (e : X → Multiset Y) : CompactTree X → CompactTree Y
    | .leaf A => .leaf (A.bind e)
    | .fork q ts => .fork q (ts.decorate e)
  def CompactForest.decorate (e : X → Multiset Y) : CompactForest X → CompactForest Y
    | .nil => .nil
    | .cons t ts => .cons (t.decorate e) (ts.decorate e)
end

mutual
  theorem conditionalTensor_decorate (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (e : X → Multiset Y) (F : Y → Configuration n → ℝ) (a : ClockLevel) (t : CompactTree X)
      (z : AnisotropicObservationState n) :
      conditionalTensor D μ F a (t.decorate e) z =
        conditionalTensor D μ (fun x σ => ((e x).map (fun y => F y σ)).prod) a t z := by
    cases t with
    | leaf A =>
      unfold CompactTree.decorate conditionalTensor
      apply congrArg (fun G => SKSharp.Thermal.terminalRead D μ a G z)
      funext σ
      rw [Multiset.map_bind, Multiset.prod_bind]
    | fork q ts =>
      unfold CompactTree.decorate conditionalTensor
      exact integral_congr_ae (.of_forall fun y => conditionalForestTensor_decorate D μ e F q ts y)
  theorem conditionalForestTensor_decorate (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (e : X → Multiset Y) (F : Y → Configuration n → ℝ) (a : ClockLevel) (ts : CompactForest X)
      (z : AnisotropicObservationState n) :
      conditionalForestTensor D μ F a (ts.decorate e) z =
        conditionalForestTensor D μ (fun x σ => ((e x).map (fun y => F y σ)).prod) a ts z := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      unfold CompactForest.decorate conditionalForestTensor
      rw [conditionalTensor_decorate D μ e F a t z, conditionalForestTensor_decorate D μ e F a ts z]
end

end
end SKSharp.Heat
