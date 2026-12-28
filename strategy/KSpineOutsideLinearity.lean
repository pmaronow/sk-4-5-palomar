module
public import KSpineOutsideSmooth
public import KCompactRunLinear

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type}

theorem CompactForest.choose_static_sub (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C : ℝ} (hw : w.Bounded b m) (hB₀ : 0≤B)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (a : ClockLevel) (T : CompactForest X) (f g : CompactForest X → ℝ)
    (hf : ForestTestMeasurable (fun _ : Unit => f)) (hg : ForestTestMeasurable (fun _ : Unit => g))
    (hB : ∀ P,‖f P‖≤B) (hC : ∀ P,‖g P‖≤C) :
    CompactTree.chooseChildren w x a T (fun V => f V-g V) =
      CompactTree.chooseChildren w x a T f-CompactTree.chooseChildren w x a T g := by
  let F (p : Bool) (U : CompactForest X) := if p then f U else (-1)*g U
  have hF : ForestTestMeasurable F := by
    intro S
    have hE : MeasurableSet {p : Bool×forestClocks S | p.1=true} := measurable_fst (measurableSet_singleton true)
    have h₁ : Measurable (fun p : Bool×forestClocks S => f (realizeForest S p.2)) :=
      (hf S).comp ((measurable_const (a := ())).prodMk measurable_snd)
    have h₂ : Measurable (fun p : Bool×forestClocks S => g (realizeForest S p.2)) :=
      (hg S).comp ((measurable_const (a := ())).prodMk measurable_snd)
    exact h₁.ite hE (h₂.const_mul _)
  have hFB (p : Bool) (U : CompactForest X) : ‖F p U‖ ≤ max B C := by
    cases p
    · simpa [F] using (hC U).trans (le_max_right B C)
    · simpa [F] using (hB U).trans (le_max_left B C)
  have he := CompactForest.choose_integral Measure.count w hw (hB₀.trans (le_max_left _ C)) hL hR x a T F hF hFB
  simp only [integral_count,Fintype.sum_bool,F,↓reduceIte,Bool.false_eq_true,CompactTree.chooseForest_mulConst] at he
  simpa only [neg_one_mul,sub_eq_add_neg] using he

set_option maxHeartbeats 1400000 in
theorem Spine.outside_static_sub (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C : ℝ} (hw : w.Bounded b m) (hB₀ : 0≤B)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (a : ClockLevel) (S : Spine X) (f g : Spine X → ℝ)
    (hf : SpineTestMeasurable (fun _ : Unit => f)) (hg : SpineTestMeasurable (fun _ : Unit => g))
    (hB : ∀ P,‖f P‖≤B) (hC : ∀ P,‖g P‖≤C) :
    S.outside w x a (fun P => f P-g P)=S.outside w x a f-S.outside w x a g := by
  induction S generalizing a f g with
  | hole => simp [Spine.outside]
  | fork p L S R ih =>
    let U := Spine.fork p L S R
    have hfi : Integrable (fun z => f (U.lb x z)) (w.free.restrict (Ioo a p)) :=
      (integrable_const B).mono' ((hf.birthFixed x U).comp ((measurable_const (a := ())).prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun z => hB _)
    have hgi : Integrable (fun z => g (U.lb x z)) (w.free.restrict (Ioo a p)) :=
      (integrable_const C).mono' ((hg.birthFixed x U).comp ((measurable_const (a := ())).prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun z => hC _)
    simp only [Spine.outside,ih p _ _ (hf.childFixed p L R) (hg.childFixed p L R)
      (fun P => hB _) (fun P => hC _)]
    rw [CompactForest.choose_static_sub w hw hB₀ hL hR x p L _ _
      (hf.leftFixed p S R) (hg.leftFixed p S R) (fun P => hB _) (fun P => hC _),
      CompactForest.choose_static_sub w hw hB₀ hL hR x p R _ _
      (hf.rightFixed p L S) (hg.rightFixed p L S) (fun P => hB _) (fun P => hC _),
      integral_sub hfi hgi]
    ring

theorem Spine.outside_static_sub_bySize (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (a : ClockLevel) (S : Spine X) (f g : Spine X → ℝ)
    (hf : SpineTestMeasurable (fun _ : Unit => f)) (hg : SpineTestMeasurable (fun _ : Unit => g))
    (hB₀ : 0≤B) (hC₀ : 0≤C)
    (hB : ∀ P,P.size≤S.size+2→‖f P‖≤B) (hC : ∀ P,P.size≤S.size+2→‖g P‖≤C) :
    S.outside w x a (fun P => f P-g P)=S.outside w x a f-S.outside w x a g := by
  let k := S.size+2
  let f' := Spine.sizeCut k (fun _ : Unit => f) ()
  let g' := Spine.sizeCut k (fun _ : Unit => g) ()
  have hF (P : Spine X) : ‖f' P‖≤B := by
    unfold f' Spine.sizeCut
    split_ifs with h
    · exact hB P h
    · exact norm_zero.trans_le hB₀
  have hG (P : Spine X) : ‖g' P‖≤C := by
    unfold g' Spine.sizeCut
    split_ifs with h
    · exact hC P h
    · exact norm_zero.trans_le hC₀
  have hmf : SpineTestMeasurable (fun _ : Unit => f') := hf.sizeCut k
  have hmg : SpineTestMeasurable (fun _ : Unit => g') := hg.sizeCut k
  calc
    _=S.outside w x a (fun P => f' P-g' P) := S.outside_congr_size w x a _ _ (fun P h => by
      simp only [f',g',Spine.sizeCut,k,h,ite_true])
    _=S.outside w x a f'-S.outside w x a g' := S.outside_static_sub w hw hB₀ hL hR x a f' g' hmf hmg hF hG
    _=_ := congrArg₂ (·-·) (S.outside_congr_size w x a _ _ (fun P h => ite_eq_left h))
      (S.outside_congr_size w x a _ _ (fun P h => ite_eq_left h))

theorem Spine.outside_sub_norm_le (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C M : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (a : ClockLevel) (S : Spine X) (f g : Spine X → ℝ)
    (hf : SpineTestMeasurable (fun _ : Unit => f)) (hg : SpineTestMeasurable (fun _ : Unit => g))
    (hB₀ : 0≤B) (hC₀ : 0≤C) (hM₀ : 0≤M)
    (hB : ∀ P,P.size≤S.size+2→‖f P‖≤B) (hC : ∀ P,P.size≤S.size+2→‖g P‖≤C)
    (hM : ∀ P,P.size≤S.size+2→‖f P-g P‖≤M) :
    ‖S.outside w x a f-S.outside w x a g‖≤(1+2*b+m)*(S.size:ℝ)^2*M := by
  rw [←S.outside_static_sub_bySize w hw hL hR x a f g hf hg hB₀ hC₀ hB hC]
  exact S.outside_bound w hw hM₀ x a _ hM

end
end SKSharp.Heat
