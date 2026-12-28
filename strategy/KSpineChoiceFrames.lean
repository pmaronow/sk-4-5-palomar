module
public import KSpineOutsideSupport
public import KCompactIntegrate

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X Y Z : Type}

structure ChoiceFrame (Y : Type) where
  coeff : ℝ
  law : Measure ClockLevel
  finite : IsFiniteMeasure law
  result : ClockLevel→Y

def ChoiceFrame.atom (c : ℝ) (y : Y) : ChoiceFrame Y :=
  ⟨c,Measure.dirac 0,inferInstance,fun _ => y⟩

def ChoiceFrame.birth (w : CompactWeights) [IsFiniteMeasure w.free] (A : Set ClockLevel)
    (f : ClockLevel→Y) : ChoiceFrame Y :=
  ⟨-1,w.free.restrict A,inferInstance,f⟩

def ChoiceFrame.map (F : Y→Z) (C : ChoiceFrame Y) : ChoiceFrame Z :=
  ⟨C.coeff,C.law,C.finite,F ∘ C.result⟩

def ChoiceFrame.eval (f : Y→ℝ) (C : ChoiceFrame Y) : ℝ :=
  C.coeff*(∫ q,f (C.result q) ∂C.law)

def ChoiceFrame.sum (f : Y→ℝ) (cs : List (ChoiceFrame Y)) : ℝ :=
  (cs.map (ChoiceFrame.eval f)).sum

@[simp] theorem ChoiceFrame.eval_map (F : Y→Z) (C : ChoiceFrame Y) (f : Z→ℝ) :
    (C.map F).eval f=C.eval (f ∘ F) := rfl

@[simp] theorem ChoiceFrame.eval_atom (c : ℝ) (y : Y) (f : Y→ℝ) :
    (ChoiceFrame.atom c y).eval f=c*f y := by
  simp [ChoiceFrame.atom,ChoiceFrame.eval]

@[simp] theorem ChoiceFrame.eval_birth (w : CompactWeights) [IsFiniteMeasure w.free] (A : Set ClockLevel)
    (g : ClockLevel→Y) (f : Y→ℝ) :
    (ChoiceFrame.birth w A g).eval f= -(∫ q in A,f (g q) ∂w.free) := by
  simp [ChoiceFrame.birth,ChoiceFrame.eval]

@[simp] theorem ChoiceFrame.sum_map (F : Y→Z) (f : Z→ℝ) (cs : List (ChoiceFrame Y)) :
    ChoiceFrame.sum f (cs.map (ChoiceFrame.map F))=ChoiceFrame.sum (f ∘ F) cs := by
  simp only [ChoiceFrame.sum,List.map_map,Function.comp_def,ChoiceFrame.eval_map]

@[simp] theorem ChoiceFrame.sum_append (f : Y→ℝ) (cs ds : List (ChoiceFrame Y)) :
    ChoiceFrame.sum f (cs++ds)=ChoiceFrame.sum f cs+ChoiceFrame.sum f ds := by
  simp only [ChoiceFrame.sum,List.map_append,List.sum_append]

@[simp] theorem ChoiceFrame.sum_cons (f : Y→ℝ) (C : ChoiceFrame Y) (cs : List (ChoiceFrame Y)) :
    ChoiceFrame.sum f (C::cs)=C.eval f+ChoiceFrame.sum f cs := rfl

@[simp] theorem ChoiceFrame.sum_nil (f : Y→ℝ) : ChoiceFrame.sum f []=0 := rfl

mutual
  def CompactTree.choiceFrames (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
      (a : ClockLevel) : CompactTree X→List (ChoiceFrame (CompactTree X))
    | .leaf A => [ChoiceFrame.atom 1 (.leaf (x ::ₘ A)),
        ChoiceFrame.birth w (Ioc a 1) (fun q => (.leaf A : CompactTree X).branchAt q x)]
    | .fork p cs =>
      ((cs.forestChoiceFrames w x p).map (ChoiceFrame.map (CompactTree.fork p)))++
        [ChoiceFrame.atom (w.left p-cs.length*w.right p) (.fork p (.cons (.twig x) cs)),
          ChoiceFrame.birth w (Ioo a p) (fun q => (CompactTree.fork p cs).branchAt q x)]

  def CompactForest.forestChoiceFrames (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
      (a : ClockLevel) : CompactForest X→List (ChoiceFrame (CompactForest X))
    | .nil => []
    | .cons T ts =>
      ((T.choiceFrames w x a).map (ChoiceFrame.map (fun U => .cons U ts)))++
        ((ts.forestChoiceFrames w x a).map (ChoiceFrame.map (CompactForest.cons T)))
end

mutual
  theorem CompactTree.choose_eq_choiceFrames (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
      (a : ClockLevel) (T : CompactTree X) (f : CompactTree X→ℝ) :
      T.choose w x a f=ChoiceFrame.sum f (T.choiceFrames w x a) := by
    cases T with
    | leaf A =>
      simp only [CompactTree.choose,CompactTree.choiceFrames,ChoiceFrame.sum_cons,ChoiceFrame.eval_atom,
        ChoiceFrame.eval_birth,ChoiceFrame.sum_nil,add_zero,one_mul,sub_eq_add_neg]
    | fork p cs =>
      simp only [CompactTree.choose,CompactTree.choiceFrames,ChoiceFrame.sum_append,ChoiceFrame.sum_map,
        ← CompactForest.choose_eq_forestChoiceFrames,ChoiceFrame.sum_cons,ChoiceFrame.eval_atom,ChoiceFrame.eval_birth,
        ChoiceFrame.sum_nil,add_zero,sub_eq_add_neg,add_assoc,Function.comp_def]
  termination_by structural T

  theorem CompactForest.choose_eq_forestChoiceFrames (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
      (a : ClockLevel) (cs : CompactForest X) (f : CompactForest X→ℝ) :
      CompactTree.chooseChildren w x a cs f=ChoiceFrame.sum f (cs.forestChoiceFrames w x a) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.chooseChildren,CompactForest.forestChoiceFrames,ChoiceFrame.sum_append,ChoiceFrame.sum_map,
        ← CompactTree.choose_eq_choiceFrames,← CompactForest.choose_eq_forestChoiceFrames,Function.comp_def]
  termination_by structural cs
end

def Spine.outsideFrames (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
    (a : ClockLevel) : Spine X→List (ChoiceFrame (Spine X))
  | .hole => []
  | .fork p L S R =>
    ((S.outsideFrames w x p).map (ChoiceFrame.map (fun U => .fork p L U R)))++
    ((L.forestChoiceFrames w x p).map (ChoiceFrame.map (fun U => .fork p U S R)))++
    ((R.forestChoiceFrames w x p).map (ChoiceFrame.map (fun U => .fork p L S U)))++
    [ChoiceFrame.atom (w.left p-((L.length+(1+R.length):ℕ):ℝ)*w.right p) (.fork p (.cons (.twig x) L) S R),
      ChoiceFrame.birth w (Ioo a p) (fun q => (Spine.fork p L S R).lb x q)]

theorem Spine.outside_eq_outsideFrames (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
    (a : ClockLevel) (S : Spine X) (f : Spine X→ℝ) :
    S.outside w x a f=ChoiceFrame.sum f (S.outsideFrames w x a) := by
  induction S generalizing a f with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.outside,Spine.outsideFrames,ChoiceFrame.sum_append,ChoiceFrame.sum_map,
      ←ih,←CompactForest.choose_eq_forestChoiceFrames,Function.comp_def,ChoiceFrame.sum_cons,ChoiceFrame.eval_atom,
      ChoiceFrame.eval_birth,ChoiceFrame.sum_nil,add_zero,sub_eq_add_neg,add_assoc]

end
end SKSharp.Heat
