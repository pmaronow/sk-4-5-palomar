module
public import KCompactWindowMeasure
public import KRetainedDoubleIntegrate
public import SitesSupport

@[expose] public section

open MeasureTheory Set Multiset
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X Z : Type} [MeasurableSpace Z]

theorem measurable_before_realize (S : CompactShape X) :
    MeasurableSet {p : ClockLevel × clocks S | Sites.Before p.1 (realize S p.2)} := by
  cases S with
  | leaf A =>
    have he : {p : ClockLevel × clocks (.leaf A) | Sites.Before p.1 (realize (.leaf A) p.2)} = univ := by
      ext p
      constructor
      · intro _
        trivial
      · intro _
        rintro _ _ ⟨⟩
    rw [he]
    exact MeasurableSet.univ
  | fork cs =>
    have he : {p : ClockLevel × clocks (.fork cs) | Sites.Before p.1 (realize (.fork cs) p.2)} =
        {p | p.1 < p.2.1} := by
      ext p
      constructor
      · intro h
        exact h p.2.1 _ rfl
      · intro h
        rintro _ _ ⟨⟩
        exact h
    rw [he]
    exact measurableSet_lt measurable_fst measurable_snd.fst

mutual
  theorem measurable_ordered_realize (S : CompactShape X) :
      MeasurableSet {q : clocks S | (realize S q).orderedForks} := by
    cases S with
    | leaf A =>
      change MeasurableSet {q : clocks (.leaf A) | True}
      exact MeasurableSet.const True
    | fork cs =>
      exact measurable_orderedForest_realize cs
  termination_by structural S

  theorem measurable_orderedForest_realize (cs : CompactForestShape X) :
      MeasurableSet {p : ClockLevel × forestClocks cs | CompactTree.orderedForest p.1 (realizeForest cs p.2)} := by
    cases cs with
    | nil =>
      change MeasurableSet {p : ClockLevel × forestClocks (.nil : CompactForestShape X) | True}
      exact MeasurableSet.const True
    | cons S cs =>
      change MeasurableSet {p : ClockLevel × (clocks S × forestClocks cs) |
        Sites.Before p.1 (realize S p.2.1) ∧ (realize S p.2.1).orderedForks ∧
          CompactTree.orderedForest p.1 (realizeForest cs p.2.2)}
      exact (((measurable_fst.prodMk measurable_snd.fst)
        (measurable_before_realize S)).inter
        ((measurable_snd.fst (measurable_ordered_realize S)).inter
          ((measurable_fst.prodMk measurable_snd.snd) (measurable_orderedForest_realize cs))))
  termination_by structural cs
end

theorem CompactTree.run_congr_ordered (w : CompactWeights) (a : ClockLevel)
    (xs : List X) (T : CompactTree X) (hT : T.orderedForks) (f g : CompactTree X → ℝ)
    (he : ∀ U, U.orderedForks → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact he T hT
  | cons x xs ih =>
    rw [CompactTree.run,CompactTree.run]
    exact Sites.choice_keep (keep := fun _ => False) w (by simp) a T hT _ _
      (fun U hU _ _ => ih U hU)

mutual
  @[simp] theorem CompactTree.retimeClocks_size (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).size = T.size := by
    cases T with
    | leaf A => rfl
    | fork q cs => simp only [CompactTree.retimeClocks,CompactTree.size,CompactForest.retimeClocks_size]
  termination_by structural T

  @[simp] theorem CompactForest.retimeClocks_size (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      (cs.retimeClocks g).size = cs.size := by
    cases cs with
    | nil => rfl
    | cons T ts => simp only [CompactForest.retimeClocks,CompactForest.size,
        CompactTree.retimeClocks_size,CompactForest.retimeClocks_size]
  termination_by structural cs
end

def CompactTree.InsertionSupport (J : Set ClockLevel) (xs : List X) (T U : CompactTree X) : Prop :=
  U.orderedForks ∧ U.windowForks J = T.windowForks J ∧
    U.labels = (↑xs : Multiset X)+T.labels ∧ U.size ≤ T.size+2*xs.length

theorem CompactTree.run_congr_support (w : CompactWeights) (J : Set ClockLevel) (hJ : w.free J = 0)
    (a : ClockLevel) (xs : List X) (T : CompactTree X) (hT : T.orderedForks) (f g : CompactTree X → ℝ)
    (he : ∀ U, T.InsertionSupport J xs U → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  let f₁ (U : CompactTree X) := if U.orderedForks then f U else g U
  let f₂ (U : CompactTree X) := if U.windowForks J = T.windowForks J then f₁ U else g U
  let f₃ (U : CompactTree X) := if U.labels = (↑xs : Multiset X)+T.labels then f₂ U else g U
  calc
    _ = T.run w a xs f₁ := T.run_congr_ordered w a xs hT _ _ (fun U hU => (ite_eq_left hU).symm)
    _ = T.run w a xs f₂ := T.run_congr_window w J hJ a xs _ _ (fun U hU => (ite_eq_left hU).symm)
    _ = T.run w a xs f₃ := T.run_labels w a xs _ _ (fun U hU => (ite_eq_left hU).symm)
    _ = _ := T.run_congr_on_size w a xs _ _ (fun U hsz => by
      unfold f₃ f₂ f₁
      split_ifs with hL hW hO
      · exact he U ⟨hO,hW,hL,hsz⟩
      all_goals rfl)

theorem CompactTree.measurable_insertionSupport (J : Set ClockLevel) (hJ : MeasurableSet J)
    (xs : List X) (T : CompactTree X) (q : ClockLevel) (hTw : T.windowForks J = q ::ₘ 0)
    (S : CompactShape X) :
    MeasurableSet {r : clocks S | T.InsertionSupport J xs (realize S r)} := by
  simp only [CompactTree.InsertionSupport,hTw,CompactShape.labels_realize,CompactShape.size_realize]
  exact (measurable_ordered_realize S).inter ((measurable_window_single J hJ q S).inter
    ((MeasurableSet.const _).inter (MeasurableSet.const _)))

theorem TreeTestMeasurable.insertionCutoff {F : Z → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (J : Set ClockLevel) (hJ : MeasurableSet J) (xs : List X) (T : CompactTree X)
    (q : ClockLevel) (hTw : T.windowForks J = q ::ₘ 0) :
    TreeTestMeasurable (fun z U => if T.InsertionSupport J xs U then F z U else 0) := by
  intro S
  exact (hF S).ite (measurable_snd (T.measurable_insertionSupport J hJ xs q hTw S)) measurable_const

end
end SKSharp.Heat
