module
public import KSpinePairLocations
public import KBinaryScalarPayoff
public import KChoiceFrameMeas

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type}

theorem pairLocationTest_measurable (t : ClockLevel) (o x y : X) (b c : Bool)
    {F : CompactTree X → ℝ} (hF : TreeTestMeasurable (fun _ : Unit => F)) :
    TreeTestMeasurable (fun _ : Unit => pairLocationTest t o x y b c F) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  have h (z : X) : MeasurableSet {p : Unit×clocks S | t<(CompactShape.realize S p.2).sharedLevel o z} :=
    measurableSet_lt measurable_const ((continuous_sharedLevel o z S).measurable.comp measurable_snd)
  have hB (z : X) (v : Bool) : MeasurableSet {p : Unit×clocks S |
      decide (t<(CompactShape.realize S p.2).sharedLevel o z)=v} := by
    cases v
    · simpa only [decide_eq_false_iff_not,Set.compl_ofPred] using (h z).compl
    · simpa only [decide_eq_true_eq] using h z
  exact (hF S).ite ((hB x b).inter (hB y c)) measurable_const

theorem pairLocationTest_bound (t : ClockLevel) (o x y : X) (b c : Bool)
    (F : CompactTree X → ℝ) {B : ℝ} (hB : 0≤B) (hF : ∀ U,‖F U‖≤B) (U : CompactTree X) :
    ‖pairLocationTest t o x y b c F U‖≤B := by
  unfold pairLocationTest
  split_ifs
  · exact hF U
  · simpa only [norm_zero] using hB

theorem pairLocationTest_both (t : ClockLevel) (o x y : X) (F : CompactTree X → ℝ) :
    pairLocationTest t o x y true true F=descendantPairTest t o x y F := by
  funext U
  simp only [pairLocationTest,descendantPairTest,decide_eq_true_eq]

set_option maxHeartbeats 1600000 in
theorem Spine.run_pair_partition (w : CompactWeights) [IsFiniteMeasure w.free] {b m B : ℝ}
    (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (a : ClockLevel) (S : Spine X) (T : CompactTree X) (hV : S.ContinuationValid a T)
    (hn : (S.plug T).labels.Nodup) (o x y : X) (hO : o∈T.labels) (hx : x∉(S.plug T).labels)
    (hy : y∉(S.plug T).labels) (hxy : x≠y) (F : CompactTree X → ℝ)
    (hF : TreeTestMeasurable (fun _ : Unit => F)) (hB : 0≤B) (hFb : ∀ U,‖F U‖≤B) :
    (S.plug T).run w a [x,y] F =
      (S.plug T).run w a [x,y] (descendantPairTest (S.cut a) o x y F)+
      (S.outside w x a (fun P => P.outside w y a (fun R => F (R.plug T)))+
        S.outside w x a (fun P => T.choose w y (P.cut a) (fun U => F (P.plug U)))+
        S.outside w y a (fun P => T.choose w x (S.cut a) (fun U => F (P.plug U)))) := by
  let t := S.cut a
  let V := S.plug T
  let A := fun i j => pairLocationTest t o x y i j F
  have hA (i j : Bool) : TreeTestMeasurable (fun _ : Unit => A i j) :=
    pairLocationTest_measurable t o x y i j hF
  have hC (i j : Bool) (U : CompactTree X) : ‖A i j U‖≤B := pairLocationTest_bound t o x y i j F hB hFb U
  have hSum (U : CompactTree X) : F U = A true true U+(A false false U+A false true U)+A true false U := by
    unfold A pairLocationTest
    cases decide (t<U.sharedLevel o x) <;> cases decide (t<U.sharedLevel o y) <;> simp
  have hm (f g : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
      (hg : TreeTestMeasurable (fun _ : Unit => g)) :
      TreeTestMeasurable (fun _ : Unit => fun U => f U+g U) := fun P => (hf P).add (hg P)
  have hb {C D : ℝ} (f g : CompactTree X → ℝ) (hf : ∀ U,‖f U‖≤C) (hg : ∀ U,‖g U‖≤D) (U : CompactTree X) :
      ‖f U+g U‖≤C+D := (norm_add_le _ _).trans (add_le_add (hf U) (hg U))
  have hS := V.run_static_add w hw (add_nonneg hB (add_nonneg hB hB)) hL hR a [x,y]
    (fun U => A true true U+(A false false U+A false true U)) (A true false)
    (hm _ _ (hA true true) (hm _ _ (hA false false) (hA false true))) (hA true false)
    (hb _ _ (hC true true) (hb _ _ (hC false false) (hC false true))) (hC true false)
  have hS' := V.run_static_add w hw hB hL hR a [x,y] (A true true)
    (fun U => A false false U+A false true U) (hA true true) (hm _ _ (hA false false) (hA false true))
    (hC true true) (hb _ _ (hC false false) (hC false true))
  have hS'' := V.run_static_add w hw hB hL hR a [x,y] (A false false) (A false true)
    (hA false false) (hA false true) (hC false false) (hC false true)
  have hRoute (i j : Bool) : V.run w a [x,y] (A i j)=_ :=
    S.run_pairLocations w a T hV hn o x y hO hx hy hxy i j F
  change V.run w a [x,y] F=_
  nth_rw 1 [funext hSum]
  rw [hS,hS',hS'']
  rw [show A true true=descendantPairTest t o x y F from pairLocationTest_both t o x y F,
    hRoute false false,hRoute false true,hRoute true false]
  simp only [Spine.chooseLocation,ite_true,Bool.false_eq_true,ite_false]
  rw [S.outside_choose_exchange_treeTest w x y a t T F hFb hF]
  ring

end
end SKSharp.Heat
