module
public import ShortMixedAnchorTensor
public import KScalarSymbolicSlot
public import HeatCompactMomentLimit

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def LeafFocus.retime (f : ClockLevel → ClockLevel) (F : LeafFocus X) : LeafFocus X :=
  ⟨F.stem.retimeClocks f,F.terminal⟩

def ForestFocus.retime (f : ClockLevel → ClockLevel) (F : ForestFocus X) : ForestFocus X :=
  ⟨F.left.retimeClocks f,F.stem.retimeClocks f,F.right.retimeClocks f,F.terminal⟩

mutual
  theorem CompactTree.focus_retime (f : ClockLevel → ClockLevel) (x : X) (T : CompactTree X) :
      (T.retimeClocks f).focus x=(T.focus x).map (LeafFocus.retime f) := by
    cases T with
    | leaf A =>
      by_cases hx : x∈A <;> simp [CompactTree.focus,hx,CompactTree.retimeClocks,LeafFocus.retime,Spine.retimeClocks]
    | fork p P =>
      simp only [CompactTree.retimeClocks,CompactTree.focus,CompactForest.focus_retime f x P]
      cases P.focus x <;> rfl
  termination_by structural T

  theorem CompactForest.focus_retime (f : ClockLevel → ClockLevel) (x : X) (P : CompactForest X) :
      (P.retimeClocks f).focus x=(P.focus x).map (ForestFocus.retime f) := by
    cases P with
    | nil => rfl
    | cons T P =>
      simp only [CompactForest.retimeClocks,CompactForest.focus,CompactTree.focus_retime f x T]
      cases h : T.focus x with
      | some E => rfl
      | none =>
        simp only [Option.map_none,CompactForest.focus_retime f x P]
        cases P.focus x <;> rfl
  termination_by structural P
end

theorem continuous_nativeState_time (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (ω : AnisotropicDisorderBrownianSample n) :
    Continuous (fun q : ClockLevel => (anisotropicNativeObservation D μ q ω).2) := by
  exact (anisotropicInverseNoiseMap D).continuous.comp ((continuous_anisotropicMeasureState D μ ω).comp continuous_subtype_val)

theorem retime_forestShape (f : ClockLevel → ClockLevel) (A : CompactForest X) :
    forestShapeOf (A.retimeClocks f) =
      ⟨(forestShapeOf A).1,mapForestClocks f (forestShapeOf A).1 (forestShapeOf A).2⟩ := by
  have h :
      realizeForest (forestShapeOf A).1 (mapForestClocks f (forestShapeOf A).1 (forestShapeOf A).2) =
        A.retimeClocks f := by
    rw [realize_mapForestClocks_retime,realize_forestShapeOf]
  rw [← h,forestShapeOf_realize]

mutual
  theorem treeClockTendsto_retime {I : Type} {l : Filter I} (T : CompactShape X)
      (a : clocks T) {f : I → ClockLevel → ClockLevel} {F : ClockLevel → ClockLevel}
      (h : ∀ q,Tendsto (fun k => f k q) l (𝓝 (F q))) :
      clockTendsto l T (fun k => mapClocks (f k) T a) (mapClocks F T a) := by
    cases T with
    | leaf _ => trivial
    | fork A => exact ⟨h a.1,forestClockTendsto_retime A a.2 h⟩
  termination_by structural T

  theorem forestClockTendsto_retime {I : Type} {l : Filter I} (A : CompactForestShape X)
      (a : forestClocks A) {f : I → ClockLevel → ClockLevel} {F : ClockLevel → ClockLevel}
      (h : ∀ q,Tendsto (fun k => f k q) l (𝓝 (F q))) :
      forestClockTendsto l A (fun k => mapForestClocks (f k) A a) (mapForestClocks F A a) := by
    cases A with
    | nil => trivial
    | cons T A => exact ⟨treeClockTendsto_retime T a.1 h,forestClockTendsto_retime A a.2 h⟩
  termination_by structural A
end

end
end SKSharp.Heat
