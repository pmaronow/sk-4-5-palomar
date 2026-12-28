module
public import KChoiceFrameFubini
public import KCompactRunLinear

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X E : Type} [MeasurableSpace E]

def CompactTree.ClockMeasurable (f : E → CompactTree X) : Prop :=
  ∃ (S : CompactShape X) (q : E → clocks S),Measurable q ∧ ∀ z, f z=CompactShape.realize S (q z)

def CompactForest.ClockMeasurable (f : E → CompactForest X) : Prop :=
  ∃ (S : CompactForestShape X) (q : E → forestClocks S),Measurable q ∧ ∀ z, f z=realizeForest S (q z)

theorem CompactTree.ClockMeasurable.const (T : CompactTree X) :
    CompactTree.ClockMeasurable (fun _ : E => T) :=
  ⟨(shapeOf T).1,fun _ => (shapeOf T).2,measurable_const,fun _ => (realize_shapeOf T).symm⟩

theorem CompactForest.ClockMeasurable.const (cs : CompactForest X) :
    CompactForest.ClockMeasurable (fun _ : E => cs) :=
  ⟨(forestShapeOf cs).1,fun _ => (forestShapeOf cs).2,measurable_const,fun _ => (realize_forestShapeOf cs).symm⟩

theorem CompactTree.ClockMeasurable.comp {Z : Type} [MeasurableSpace Z] {f : E → CompactTree X}
    (h : CompactTree.ClockMeasurable f) {g : Z→E} (hg : Measurable g) :
    CompactTree.ClockMeasurable (f ∘ g) := by
  obtain ⟨S,q,hq,he⟩ := h
  exact ⟨S,q ∘ g,hq.comp hg,fun z => he (g z)⟩

theorem CompactTree.ClockMeasurable.test {f : E → CompactTree X} (hf : CompactTree.ClockMeasurable f)
    {F : CompactTree X → ℝ} (hF : TreeTestMeasurable (fun _ : Unit => F)) :
    Measurable (fun z => F (f z)) := by
  obtain ⟨S,q,hq,he⟩ := hf
  simp_rw [he]
  exact (hF.static S).comp hq

theorem CompactTree.ClockMeasurable.fork {q : E → ClockLevel} (hq : Measurable q)
    {f : E → CompactForest X} (hf : CompactForest.ClockMeasurable f) :
    CompactTree.ClockMeasurable (fun z => .fork (q z) (f z)) := by
  obtain ⟨S,r,hr,he⟩ := hf
  exact ⟨.fork S,fun z => (q z,r z),hq.prodMk hr,fun z => congrArg (CompactTree.fork (q z)) (he z)⟩

theorem CompactForest.ClockMeasurable.cons {f : E → CompactTree X} {g : E → CompactForest X}
    (hf : CompactTree.ClockMeasurable f) (hg : CompactForest.ClockMeasurable g) :
    CompactForest.ClockMeasurable (fun z => .cons (f z) (g z)) := by
  obtain ⟨S,q,hq,he⟩ := hf
  obtain ⟨T,r,hr,hf⟩ := hg
  exact ⟨.cons S T,fun z => (q z,r z),hq.prodMk hr,fun z => congrArg₂ CompactForest.cons (he z) (hf z)⟩

theorem CompactForest.ClockMeasurable.append {f g : E → CompactForest X}
    (hf : CompactForest.ClockMeasurable f) (hg : CompactForest.ClockMeasurable g) :
    CompactForest.ClockMeasurable (fun z => (f z).append (g z)) := by
  obtain ⟨B,k,hk,hE⟩ := hf
  simp_rw [hE]
  clear hE
  induction B using CompactForestShape.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => exact hg
  | cons A B _ ih =>
    have hA : CompactTree.ClockMeasurable (fun z => CompactShape.realize A (k z).1) :=
      ⟨A,fun z => (k z).1,hk.fst,fun _ => rfl⟩
    exact .cons hA (ih (fun z => (k z).2) hk.snd)

theorem CompactForest.ClockMeasurable.append_left (L : CompactForest X)
    {g : E → CompactForest X} (hg : CompactForest.ClockMeasurable g) :
    CompactForest.ClockMeasurable (fun z => L.append (g z)) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => exact hg
  | cons T ts _ ih => exact (CompactForest.ClockMeasurable.cons (.const T) ih)

theorem CompactTree.ClockMeasurable.branchAt {f : E → CompactTree X} (hf : CompactTree.ClockMeasurable f)
    {q : E → ClockLevel} (hq : Measurable q) (x : X) :
    CompactTree.ClockMeasurable (fun z => (f z).branchAt (q z) x) :=
  CompactTree.ClockMeasurable.fork hq
    (CompactForest.ClockMeasurable.cons hf (.const (.cons (.twig x) .nil)))

theorem Spine.plug_clockMeasurable (S : Spine X) {f : E → CompactTree X} (hf : CompactTree.ClockMeasurable f) :
    CompactTree.ClockMeasurable (fun z => S.plug (f z)) := by
  induction S with
  | hole => exact hf
  | fork q L S R ih =>
    exact CompactTree.ClockMeasurable.fork (measurable_const (a := q))
      ((CompactForest.ClockMeasurable.cons ih (.const R)).append_left L)

mutual
  theorem CompactTree.choiceFrames_clockMeasurable (w : CompactWeights) [IsFiniteMeasure w.free]
      (x : X) (a : ClockLevel) (T : CompactTree X) {C : ChoiceFrame (CompactTree X)}
      (hC : C∈T.choiceFrames w x a) (q : E → ClockLevel) (hq : Measurable q) :
      CompactTree.ClockMeasurable (fun z => C.result (q z)) := by
    cases T with
    | leaf A =>
      simp only [CompactTree.choiceFrames,List.mem_cons,List.not_mem_nil,or_false] at hC
      rcases hC with rfl|rfl
      · exact .const _
      · exact (CompactTree.ClockMeasurable.const _).branchAt hq x
    | fork p cs =>
      rw [CompactTree.choiceFrames,List.mem_append] at hC
      rcases hC with hC|hC
      · obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hC
        exact CompactTree.ClockMeasurable.fork (measurable_const (a := p))
          (CompactForest.forestChoiceFrames_clockMeasurable w x p cs hM q hq)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hC
        rcases hC with rfl|rfl
        · exact .const _
        · exact (CompactTree.ClockMeasurable.const _).branchAt hq x
  termination_by structural T

  theorem CompactForest.forestChoiceFrames_clockMeasurable (w : CompactWeights) [IsFiniteMeasure w.free]
      (x : X) (a : ClockLevel) (cs : CompactForest X) {C : ChoiceFrame (CompactForest X)}
      (hC : C∈cs.forestChoiceFrames w x a) (q : E → ClockLevel) (hq : Measurable q) :
      CompactForest.ClockMeasurable (fun z => C.result (q z)) := by
    cases cs with
    | nil => simp [CompactForest.forestChoiceFrames] at hC
    | cons T ts =>
      rw [CompactForest.forestChoiceFrames,List.mem_append] at hC
      rcases hC with hC|hC
      · obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hC
        exact CompactForest.ClockMeasurable.cons (CompactTree.choiceFrames_clockMeasurable w x a T hM q hq)
          (.const ts)
      · obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hC
        exact CompactForest.ClockMeasurable.cons (.const T)
          (CompactForest.forestChoiceFrames_clockMeasurable w x a ts hM q hq)
  termination_by structural cs
end

theorem Spine.outsideFrames_plug_clockMeasurable (w : CompactWeights) [IsFiniteMeasure w.free]
    (x : X) (a : ClockLevel) (S : Spine X) {C : ChoiceFrame (Spine X)} (hC : C∈S.outsideFrames w x a)
    {q : E → ClockLevel} (hq : Measurable q) {f : E → CompactTree X} (hf : CompactTree.ClockMeasurable f) :
    CompactTree.ClockMeasurable (fun z => (C.result (q z)).plug (f z)) := by
  induction S generalizing a C with
  | hole => simp [Spine.outsideFrames] at hC
  | fork p L S R ih =>
    simp only [Spine.outsideFrames,List.mem_append] at hC
    rcases hC with ((hC|hC)|hC)|hC
    · obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hC
      exact CompactTree.ClockMeasurable.fork (measurable_const (a := p))
        ((CompactForest.ClockMeasurable.cons (ih p hM) (.const R)).append_left L)
    · obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hC
      have hL := CompactForest.forestChoiceFrames_clockMeasurable w x p L hM q hq
      have hR := CompactForest.ClockMeasurable.cons (S.plug_clockMeasurable hf) (.const R)
      exact CompactTree.ClockMeasurable.fork (measurable_const (a := p)) (hL.append hR)
    · obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hC
      exact CompactTree.ClockMeasurable.fork (measurable_const (a := p)) ((CompactForest.ClockMeasurable.cons
        (S.plug_clockMeasurable hf) (CompactForest.forestChoiceFrames_clockMeasurable w x p R hM q hq)).append_left L)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hC
      rcases hC with rfl|rfl
      · exact (Spine.fork p (.cons (.twig x) L) S R).plug_clockMeasurable hf
      · exact ((Spine.fork p L S R).plug_clockMeasurable hf).branchAt hq x

theorem Spine.outside_choose_exchange_treeTest (w : CompactWeights) [IsFiniteMeasure w.free]
    (x y : X) (a b : ClockLevel) (S : Spine X) (T : CompactTree X) (f : CompactTree X → ℝ)
    {B : ℝ} (hB : ∀ U,‖f U‖≤B) (hf : TreeTestMeasurable (fun _ : Unit => f)) :
    T.choose w x b (fun U => S.outside w y a (fun P => f (P.plug U))) =
      S.outside w y a (fun P => T.choose w x b (fun U => f (P.plug U))) := by
  apply Spine.outside_choose_exchange w x y a b S T (fun U P => f (P.plug U)) (fun U P => hB _)
  intro C hC E hE
  exact (S.outsideFrames_plug_clockMeasurable w y a hE measurable_snd
    (T.choiceFrames_clockMeasurable w x b hC Prod.fst measurable_fst)).test hf

end
end SKSharp.Heat
