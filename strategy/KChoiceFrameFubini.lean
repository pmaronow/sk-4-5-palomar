module
public import KSpineChoiceFrames

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X Y Z : Type}

theorem ChoiceFrame.eval_measurable_from_left (C : ChoiceFrame Y) (E : ChoiceFrame Z)
    (f : Y→Z→ℝ) (hf : Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2))) :
    Measurable (fun a => E.eval (f (C.result a))) := by
  let _ : IsFiniteMeasure E.law := E.finite
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := E.law)).measurable.const_mul _

theorem ChoiceFrame.eval_integrable_from_left (C : ChoiceFrame Y) (E : ChoiceFrame Z)
    (f : Y→Z→ℝ) (hf : Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)))
    {B : ℝ} (hB : ∀ y z,‖f y z‖≤B) :
    Integrable (fun a => E.eval (f (C.result a))) C.law := by
  let _ : IsFiniteMeasure C.law := C.finite
  let _ : IsFiniteMeasure E.law := E.finite
  refine (integrable_const (‖E.coeff‖*(B*E.law.real univ))).mono'
    (C.eval_measurable_from_left E f hf).aestronglyMeasurable (.of_forall fun a => ?_)
  unfold ChoiceFrame.eval
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall fun b => hB _ _)) (norm_nonneg _)

theorem ChoiceFrame.eval_exchange (C : ChoiceFrame Y) (E : ChoiceFrame Z)
    (f : Y→Z→ℝ) (hf : Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)))
    {B : ℝ} (hB : ∀ y z,‖f y z‖≤B) :
    C.eval (fun y => E.eval (f y))=E.eval (fun z => C.eval (fun y => f y z)) := by
  let _ : IsFiniteMeasure C.law := C.finite
  let _ : IsFiniteMeasure E.law := E.finite
  have hi : Integrable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)) (C.law.prod E.law) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (.of_forall fun p => hB _ _)
  unfold ChoiceFrame.eval
  simp only [integral_const_mul]
  rw [integral_integral_swap hi]
  ring

private theorem integrable_list_sum {A B : Type} [MeasurableSpace A] {μ : Measure A}
    (cs : List B) (f : B→A→ℝ) (hf : ∀ c∈cs,Integrable (f c) μ) :
    Integrable (fun a => (cs.map (fun c => f c a)).sum) μ := by
  induction cs with
  | nil => exact integrable_zero _ _ _
  | cons c cs ih =>
    exact (hf c (List.mem_cons_self ..)).add (ih (fun d hd => hf d (List.mem_cons_of_mem _ hd)))

@[simp] theorem ChoiceFrame.eval_zero (C : ChoiceFrame Y) : C.eval (fun _ => 0)=0 := by
  simp [ChoiceFrame.eval]

@[simp] theorem ChoiceFrame.sum_zero (cs : List (ChoiceFrame Y)) : ChoiceFrame.sum (fun _ => 0) cs=0 := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp only [ChoiceFrame.sum_cons,ChoiceFrame.eval_zero,zero_add,ih]

theorem ChoiceFrame.eval_sum_right (C : ChoiceFrame Y) (es : List (ChoiceFrame Z)) (f : Y→Z→ℝ)
    (hf : ∀ E∈es,Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)))
    {B : ℝ} (hB : ∀ y z,‖f y z‖≤B) :
    C.eval (fun y => ChoiceFrame.sum (f y) es)=(es.map (fun E => C.eval (fun y => E.eval (f y)))).sum := by
  induction es with
  | nil => simp [ChoiceFrame.eval]
  | cons E es ih =>
    let _ : IsFiniteMeasure C.law := C.finite
    have hEm := C.eval_integrable_from_left E f (hf E (List.mem_cons_self ..)) hB
    have hSm : Integrable (fun a => ChoiceFrame.sum (f (C.result a)) es) C.law := by
      change Integrable (fun a => (es.map (ChoiceFrame.eval (f (C.result a)))).sum) _
      apply integrable_list_sum
      intro E' hE'
      exact C.eval_integrable_from_left E' f (hf E' (List.mem_cons_of_mem _ hE')) hB
    have hAdd : C.eval (fun y => E.eval (f y)+ChoiceFrame.sum (f y) es) =
        C.eval (fun y => E.eval (f y))+C.eval (fun y => ChoiceFrame.sum (f y) es) := by
      unfold ChoiceFrame.eval at ⊢
      rw [integral_add]
      · ring
      · exact hEm
      · exact hSm
    rw [show (fun y => ChoiceFrame.sum (f y) (E::es))=
      (fun y => E.eval (f y)+ChoiceFrame.sum (f y) es) from rfl,hAdd,List.map_cons,List.sum_cons,
      ih (fun F hF => hf F (List.mem_cons_of_mem _ hF))]

theorem ChoiceFrame.sum_exchange (cs : List (ChoiceFrame Y)) (es : List (ChoiceFrame Z)) (f : Y→Z→ℝ)
    (hf : ∀ C∈cs,∀ E∈es,Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)))
    {B : ℝ} (hB : ∀ y z,‖f y z‖≤B) :
    ChoiceFrame.sum (fun y => ChoiceFrame.sum (f y) es) cs =
      ChoiceFrame.sum (fun z => ChoiceFrame.sum (fun y => f y z) cs) es := by
  induction cs with
  | nil => simp only [ChoiceFrame.sum_nil,ChoiceFrame.sum_zero]
  | cons C cs ih =>
    have hm : ∀ E∈es,Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)) :=
      hf _ (List.mem_cons_self ..)
    rw [ChoiceFrame.sum_cons,C.eval_sum_right es f hm hB,ih (fun C hC => hf C (List.mem_cons_of_mem _ hC))]
    unfold ChoiceFrame.sum
    rw [←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro E hE
    have hME : Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2)) := hm E hE
    have hEq := C.eval_exchange E f hME hB
    rw [hEq]
    let _ : IsFiniteMeasure E.law := E.finite
    have h1 := E.eval_integrable_from_left C (fun z y => f y z) (hME.comp measurable_swap) (fun z y => hB y z)
    have h2 : Integrable (fun b => (cs.map (ChoiceFrame.eval (fun y => f y (E.result b)))).sum) E.law := by
      apply integrable_list_sum
      intro C' hC'
      exact E.eval_integrable_from_left C' (fun z y => f y z)
        ((hf C' (List.mem_cons_of_mem _ hC') E hE).comp measurable_swap) (fun z y => hB y z)
    change E.eval (fun z => C.eval (fun y => f y z))+
      E.eval (fun z => (cs.map (ChoiceFrame.eval (fun y => f y z))).sum)=
      E.eval (fun z => C.eval (fun y => f y z)+(cs.map (ChoiceFrame.eval (fun y => f y z))).sum)
    unfold ChoiceFrame.eval at ⊢
    rw [integral_add]
    · ring
    · exact h1
    · exact h2

theorem Spine.outside_choose_exchange (w : CompactWeights) [IsFiniteMeasure w.free]
    (x y : X) (a b : ClockLevel) (S : Spine X) (T : CompactTree X) (f : CompactTree X→Spine X→ℝ)
    {B : ℝ} (hB : ∀ U P,‖f U P‖≤B)
    (hf : ∀ C∈T.choiceFrames w x b,∀ E∈S.outsideFrames w y a,
      Measurable (fun p : ClockLevel×ClockLevel => f (C.result p.1) (E.result p.2))) :
    T.choose w x b (fun U => S.outside w y a (f U)) =
      S.outside w y a (fun P => T.choose w x b (fun U => f U P)) := by
  simp only [CompactTree.choose_eq_choiceFrames,Spine.outside_eq_outsideFrames]
  exact ChoiceFrame.sum_exchange _ _ f hf hB

end
end SKSharp.Heat
