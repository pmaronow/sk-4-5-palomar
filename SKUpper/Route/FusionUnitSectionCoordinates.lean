module
public import SKUpper.Marked.NativeMoveSchedule
public import SKUpper.Assemblies.III.PairedExteriorChartsV5

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Route

private theorem measurable_discreteRead {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {i : X → ι} {r : X → Y} (hi : Measurable i) (hr : Measurable r)
    {f : ι → Y → ℝ} (hm : ∀ a, Measurable (f a)) : Measurable fun x => f (i x) (r x) := by
  have h : Measurable (fun z : Y × ι => f z.2 z.1) := measurable_from_prod_countable_left hm
  exact h.comp (hr.prodMk hi)

theorem fusionUnitMoveMeasurable_of_slotMeasurable {D : Trial} {k : ℕ} (H : HistoryTree k)
    (f : WithinMove H.vertices k → ℝ)
    (hm : ∀ s : MoveSlot H.vertices k, Measurable (fun w => f (s.sample w))) :
    FusionUnitMoveMeasurableV5 (D := D) H f := by
  let _ : MeasurableSpace (AddressSlot H.vertices) := ⊤
  let _ : DiscreteMeasurableSpace (AddressSlot H.vertices) := ⟨fun _ => trivial⟩
  have hs : Measurable (AddressSlot.ofChoice (v := H.vertices)) :=
    measurable_fun_sum (measurable_of_countable _) ((measurable_of_countable AddressSlot.free).comp measurable_fst)
  have hr : Measurable (AddressSlot.rank (v := H.vertices)) :=
    measurable_fun_sum measurable_const measurable_snd
  have e (a : AddressChoice H.vertices) : (AddressSlot.ofChoice a).sample (AddressSlot.rank a) = a :=
    AddressSlot.choice_ofChoice a
  constructor
  · intro i
    have h := measurable_discreteRead hs (hr.prodMk (measurable_const (a := (0:ℝ))))
      (f := fun a w => f ((MoveSlot.oldFresh i a).sample w)) (fun a => hm (.oldFresh i a))
    simpa only [Function.comp_def, MoveSlot.sample, e] using h
  refine ⟨?_,?_,?_⟩
  · have h := measurable_discreteRead ((hs.comp measurable_fst).prodMk (hs.comp measurable_snd))
      ((hr.comp measurable_fst).prodMk (hr.comp measurable_snd))
      (f := fun (i : AddressSlot H.vertices × AddressSlot H.vertices) w => f ((MoveSlot.separate i.1 i.2).sample w))
      (fun i => hm (.separate i.1 i.2))
    simpa only [MoveSlot.sample, Function.comp_apply, e] using h
  · have h := measurable_discreteRead hs (hr.prodMk (measurable_const (a := (0:ℝ))))
      (f := fun a w => f ((MoveSlot.same a).sample w)) (fun a => hm (.same a))
    simpa only [Function.comp_def, MoveSlot.sample, e] using h
  · have h := measurable_discreteRead (hs.comp measurable_fst) ((hr.comp measurable_fst).prodMk measurable_snd)
      (f := fun a w => f ((MoveSlot.branch a).sample w)) (fun a => hm (.branch a))
    have hF : Measurable (fun z : AddressChoice H.vertices × ℝ => f (.branch z.1 z.2)) := by
      simpa only [MoveSlot.sample, Function.comp_apply, e] using h
    have ht : Measurable (fun z : AddressChoice H.vertices × ℝ => ((choiceAddress D H.skeleton z.1).2 : ℝ)) := measurable_subtype_coe.comp ((measurable_choiceAddress D H.skeleton).snd.comp measurable_fst)
    have hw : Measurable (fun z : AddressChoice H.vertices × ℝ => (freeQuantile D z.2 : ℝ)) := measurable_subtype_coe.comp ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd)
    have hz : MeasurableSet {z : AddressChoice H.vertices × ℝ | ((choiceAddress D H.skeleton z.1).2 : ℝ) < (freeQuantile D z.2 : ℝ)} := measurableSet_lt ht hw
    exact hF.ite hz measurable_const

end SKUpper.Route
