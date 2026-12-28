module
public import WeakClock
public import KCompactWindowSupport
public import HeatTrialExpansion

@[expose] public section

open Set MeasureTheory SKUpper Paper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

mutual
  theorem CompactTree.choose_eq_positive_weights {w W : CompactWeights}
      (hfree : w.free = W.free)
      (hleft : ∀ q : ClockLevel, 0 < q → w.left q = W.left q)
      (hright : ∀ q : ClockLevel, 0 < q → w.right q = W.right q)
      (a : ClockLevel) (x : X) (T : CompactTree X) (ho : T.orderedForks) (hb : Sites.Before 0 T)
      (f : CompactTree X → ℝ) :
      T.choose w x a f = T.choose W x a f := by
    cases T with
    | leaf A => simp only [CompactTree.choose,hfree]
    | fork q cs =>
      have hq : 0 < q := hb _ _ rfl
      simp only [CompactTree.choose,hleft q hq,hright q hq,hfree]
      rw [CompactForest.choose_eq_positive_weights hfree hleft hright q hq x cs ho]
  termination_by structural T

  theorem CompactForest.choose_eq_positive_weights {w W : CompactWeights}
      (hfree : w.free = W.free)
      (hleft : ∀ q : ClockLevel, 0 < q → w.left q = W.left q)
      (hright : ∀ q : ClockLevel, 0 < q → w.right q = W.right q)
      (a : ClockLevel) (ha : 0 < a) (x : X) (cs : CompactForest X) (ho : CompactTree.orderedForest a cs)
      (f : CompactForest X → ℝ) :
      CompactTree.chooseChildren w x a cs f = CompactTree.chooseChildren W x a cs f := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      have hb : Sites.Before 0 T := fun q ds h => ha.trans (ho.1 _ _ h)
      simp only [CompactTree.chooseChildren]
      rw [CompactTree.choose_eq_positive_weights hfree hleft hright a x T ho.2.1 hb,
        CompactForest.choose_eq_positive_weights hfree hleft hright a ha x ts ho.2.2]
  termination_by structural cs
end

theorem CompactTree.run_eq_positive_weights {w W : CompactWeights}
    (hfree : w.free = W.free)
    (hleft : ∀ q : ClockLevel, 0 < q → w.left q = W.left q)
    (hright : ∀ q : ClockLevel, 0 < q → w.right q = W.right q)
    (a : ClockLevel) (xs : List X) (T : CompactTree X) (ho : T.orderedForks) (hb : Sites.Before a T)
    (f : CompactTree X → ℝ) :
    T.run w a xs f = T.run W a xs f := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    simp only [CompactTree.run]
    rw [CompactTree.choose_eq_positive_weights hfree hleft hright a x T ho (fun q ds he => bot_le.trans_lt (hb q ds he))]
    exact Sites.choice_keep (keep := fun _ => False) W (by simp) a T ho _ _
      (fun U hU hMap _ => ih U hU (hMap hb))

mutual
  theorem CompactTree.ordered_retime {φ : ClockLevel → ClockLevel} (hφ : StrictMono φ)
      (T : CompactTree X) (ho : T.orderedForks) : (T.retimeClocks φ).orderedForks := by
    cases T with
    | leaf A => trivial
    | fork q cs => exact CompactForest.ordered_retime hφ q cs ho
  termination_by structural T

  theorem CompactForest.ordered_retime {φ : ClockLevel → ClockLevel} (hφ : StrictMono φ)
      (q : ClockLevel) (cs : CompactForest X) (ho : CompactTree.orderedForest q cs) :
      CompactTree.orderedForest (φ q) (cs.retimeClocks φ) := by
    cases cs with
    | nil => trivial
    | cons T ts =>
      refine ⟨?_,CompactTree.ordered_retime hφ T ho.2.1,CompactForest.ordered_retime hφ q ts ho.2.2⟩
      cases T with
      | leaf A => rintro _ _ ⟨⟩
      | fork p ds =>
        rintro _ _ ⟨⟩
        exact hφ (ho.1 _ _ rfl)
  termination_by structural cs
end

theorem Sites.Before.retime {φ : ClockLevel → ClockLevel} (hφ : StrictMono φ) {a : ClockLevel}
    {T : CompactTree X} (h : Sites.Before a T) : Sites.Before (φ a) (T.retimeClocks φ) := by
  cases T with
  | leaf A => rintro _ _ ⟨⟩
  | fork p ds =>
    rintro _ _ ⟨⟩
    exact hφ (h _ _ rfl)

theorem trial_signed_run_retime (D : Trial) (clock : WeakClock D)
    (mass : VarianceClockMassTransport D) (a : ClockLevel) (xs : List X)
    (T : CompactTree X) (hTo : T.orderedForks) (hTbefore : Sites.Before a T) (f : CompactTree X → ℝ) :
    T.run (.ofFree D.s (freeMeasure D)) a xs (fun U => f (U.retimeClocks (varianceMap D))) =
      (T.retimeClocks (varianceMap D)).run (SKSharp.Scalar.nativeScalarWeights (imageProfile D) D.s)
        (varianceMap D a) xs f := by
  obtain ⟨hc,hm,_,h₁⟩ := CompactRow.trialVarianceClock_properties D clock
  have h := PushesSignedWeights.ofFree (varianceMap D) hc hm h₁ D.s (freeMeasure D)
  rw [h.run]
  change (T.retimeClocks (varianceMap D)).run (.ofFree D.s (imageFreeMeasure D)) (varianceMap D a) xs f = _
  rw [mass.2.2.1]
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  exact CompactTree.run_eq_positive_weights
    (w := .ofFree D.s (parisiFreeMeasure (imageProfile D) D.s))
    (W := SKSharp.Scalar.nativeScalarWeights (imageProfile D) D.s) rfl
    (fun q hq => (SKSharp.Scalar.nativeScalarWeights_left_eq_ofFree (imageProfile D) D.s hs mass.2.1 q hq).symm)
    (fun q _ => (SKSharp.Scalar.nativeScalarWeights_right_eq_ofFree (imageProfile D) D.s hs mass.2.1 q).symm)
    _ xs _ (T.ordered_retime hm hTo) (hTbefore.retime hm) f

end
end SKSharp.Heat
