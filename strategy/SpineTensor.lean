module
public import SpineClock
public import ShortThermalNamedProduct

@[expose] public section

open MeasureTheory Set Filter Multiset
open scoped Classical
namespace SKSharp.Heat
noncomputable section

variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {S : Spine X}

open CompactTree
local infixr:65 " +++ " => CompactForest.append
variable {V : CompactTree X} {l r A B P : CompactForest X} {f : CompactTree X → ℝ}

open CompactShape QuantitativePaper QuantitativeFollowup
variable {n : ℕ}

namespace Rearranged

theorem tensor (h : Rearranged T U) (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (a : ClockLevel) (z : AnisotropicObservationState n) :
    conditionalTensor D μ F a T z = conditionalTensor D μ F a U z := by
  induction h generalizing a z with
  | refl => rfl
  | symm _ ih => exact (ih _ _).symm
  | trans _ _ ih ih' => exact (ih _ _).trans (ih' _ _)
  | inside p l r _ ih =>
    rw [conditionalTensor,conditionalTensor]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [conditionalForestTensor_append,conditionalForestTensor,ih]
  | swap p l b c r =>
    rw [conditionalTensor,conditionalTensor]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [conditionalForestTensor_append]
    ac_rfl
  | flat => exact conditionalTensor_flatten _ _ _ _ _ _ _ _ _

def extend {S : Type} [Inhabited S] {M : Finset X} (v : Assignment S M) (x : X) :=
  if h : x ∈ M then v ⟨x,h⟩ else default

theorem complete_read {S : Type} [Inhabited S] {M : Finset X}
    {t : CompactShape X} (h : shapeLabels t = M.val) (v : Outcome S t) :
    extend (readNames M t v) = readName t v := by
  funext x
  unfold extend
  split
  · rfl
  · next hx =>
    have he : ¬∃ s, occurs x s t v := fun ⟨s,hs⟩ => hx
      (show x ∈ M.val from h ▸ occurs_mem x s t v hs)
    rw [readName,dite_eq_right he]

theorem named_eq (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (b : ℝ)
    (φ : ClockLevel → ClockLevel) (F : (X → Configuration n) → ℝ)
    {t u : CompactShape X} {v : clocks t} {z : clocks u}
    (h : Rearranged (realize t v) (realize u z)) (hn : (realize t v).labels.Nodup) :
    (∫ σ, F (readName t σ) ∂spinLaw D μ b t (mapClocks φ t (clip 0 t v))) =
      ∫ σ, F (readName u σ) ∂spinLaw D μ b u (mapClocks φ u (clip 0 u z)) := by
  let M : Finset X := ⟨(realize t v).labels,hn⟩
  have ht : shapeLabels t = M.val := (labels_realize t v).symm
  have hu : shapeLabels u = M.val := (labels_realize u z).symm.trans h.labels.symm
  have hc (x) (hx : x ∈ M) : M.val.count x = 1 := Multiset.count_eq_one_of_mem M.nodup hx
  have he := h.clock φ 0
  rw [restore_realize,restore_realize] at he
  have hj := joint_spinLaw_eq_of_conditionalTensor D μ b t u _ _ M
    (fun y => F (extend y)) (by rw [ht]; exact hc) (by rw [hu]; exact hc)
    (he.tensor D μ · 0 ·)
  simpa only [complete_read ht,complete_read hu] using hj

end Rearranged

end
end SKSharp.Heat
