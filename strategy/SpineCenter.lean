module
public import SpineFrameLinear
public import SitesSupport
public import HeatTrimFacts

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

mutual
  theorem choose_constant [IsFiniteMeasure w.free] (hw : Normal w) (x : X)
      (p : ClockLevel) (T : CompactTree X) (ho : Ordered p T) (c : ℝ) :
      T.choose w x p (fun _ => c) = w.right p * c := by
    cases T with
    | leaf =>
      rw [choose,setIntegral_const,smul_eq_mul,← hw.terminal p]
      ring
    | fork q L =>
      rw [choose,chooseChildren_constant hw x q L ho.2,setIntegral_const,smul_eq_mul,hw.agree]
      have h := hw.edge (show p ≤ q from ho.1)
      linear_combination c*h
  theorem chooseChildren_constant [IsFiniteMeasure w.free] (hw : Normal w) (x : X)
      (p : ClockLevel) (L : CompactForest X) (ho : OrderedForest p L) (c : ℝ) :
      chooseChildren w x p L (fun _ => c) = L.length * w.right p * c := by
    cases L with
    | nil => simp [chooseChildren,CompactForest.length]
    | cons T R =>
      rw [chooseChildren,choose_constant hw x p T ho.1,chooseChildren_constant hw x p R ho.2]
      simp only [CompactForest.length,Nat.cast_add,Nat.cast_one]
      ring
end

lemma chooseChildren_congr (w : CompactWeights) (x : X) (a : ClockLevel)
    (K : CompactForest X) (ho : orderedForest a K) {P : X → Prop} (hx : ¬P x)
    (f g : CompactForest X → ℝ)
    (e : ∀ R, orderedForest a R → R.trimKeep P = K.trimKeep P → forestLabels R = x ::ₘ forestLabels K →
      f R = g R) : chooseChildren w x a K f = chooseChildren w x a K g := by
  let F (R : CompactForest X) := if forestLabels R = x ::ₘ forestLabels K then f R else g R
  refine (chooseForest_congr_on_labels w x a K f F (fun R hR => (ite_eq_left hR).symm)).trans ?_
  apply Sites.forest_keep w hx a K ho
  intro R hr he
  unfold F
  split
  · exact e R hr he ‹_›
  · rfl

lemma chooseChildren_price [IsFiniteMeasure w.free] (x : X) (a : ClockLevel)
    (K : CompactForest X) (ho : orderedForest a K) {P : X → Prop} (hx : ¬P x)
    {b m C : ℝ} (hw : w.Bounded b m) (f : CompactForest X → ℝ) (hc : 0 ≤ C)
    (e : ∀ R, orderedForest a R → R.trimKeep P = K.trimKeep P → forestLabels R = x ::ₘ forestLabels K →
      |f R| ≤ C) : |chooseChildren w x a K f| ≤ (1+b+m)*(K.size:ℝ)^2*C := by
  let F (R : CompactForest X) := if |f R| ≤ C then f R else 0
  rw [chooseChildren_congr w x a K ho hx f F (fun R hr he hl => (ite_eq_left (e R hr he hl)).symm),
    ← Real.norm_eq_abs]
  apply CompactForest.choose_bound w hw hc
  intro R _
  rw [Real.norm_eq_abs]
  unfold F
  split
  · assumption
  · simpa

end Spine

end
end SKSharp.Heat
