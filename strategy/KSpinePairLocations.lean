module
public import KSpineDescendantGate

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree SKSharp.Scalar

variable {X : Type}

structure Spine.ContinuationValid (a : ClockLevel) (S : Spine X) (T : CompactTree X) : Prop where
  ordered : (S.plug T).orderedForks
  before : Sites.Before a (S.plug T)
  beforeCut : Sites.Before (S.cut a) T
  cut_lt_one : S.cut a < 1

def Spine.chooseLocation (S : Spine X) (T : CompactTree X) (w : CompactWeights) (x : X) (a : ClockLevel)
    (inside : Bool) (f : Spine X → CompactTree X → ℝ) : ℝ :=
  if inside then T.choose w x (S.cut a) (f S) else S.outside w x a (fun P => f P T)

structure Spine.LocationSupport (a : ClockLevel) (S : Spine X) (T : CompactTree X) (x : X)
    (inside : Bool) (P : Spine X) (U : CompactTree X) : Prop where
  valid : P.ContinuationValid a U
  cut : P.cut a = S.cut a
  spineLabels : P.labels=if inside then S.labels else x ::ₘ S.labels
  treeLabels : U.labels=if inside then x ::ₘ T.labels else T.labels

theorem Spine.LocationSupport.plug_labels {a : ClockLevel} {S P : Spine X} {T U : CompactTree X}
    {x : X} {inside : Bool} (h : S.LocationSupport a T x inside P U) :
    (P.plug U).labels=x ::ₘ (S.plug T).labels := by
  rw [P.plug_labels,S.plug_labels,h.spineLabels,h.treeLabels]
  cases inside <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_cons,cons_add]

theorem Spine.LocationSupport.mem_tree_old {a : ClockLevel} {S P : Spine X} {T U : CompactTree X}
    {x z : X} {inside : Bool} (h : S.LocationSupport a T x inside P U) (hz : z≠x) :
    z∈U.labels ↔ z∈T.labels := by
  rw [h.treeLabels]
  cases inside <;> simp only [Bool.false_eq_true,ite_false,ite_true,mem_cons,hz,false_or]

theorem Spine.LocationSupport.mem_tree_new {a : ClockLevel} {S P : Spine X} {T U : CompactTree X}
    {x : X} {inside : Bool} (h : S.LocationSupport a T x inside P U) (hx : x∉T.labels) :
    x∈U.labels ↔ inside=true := by
  rw [h.treeLabels]
  cases inside <;> simp [hx]

theorem Spine.chooseLocation_congr (S : Spine X) (T : CompactTree X) (w : CompactWeights) (x : X)
    (a : ClockLevel) (inside : Bool) (hST : S.ContinuationValid a T)
    (f g : Spine X → CompactTree X → ℝ)
    (he : ∀ P U,S.LocationSupport a T x inside P U→f P U=g P U) :
    S.chooseLocation T w x a inside f=S.chooseLocation T w x a inside g := by
  cases inside
  · simp only [Spine.chooseLocation,Bool.false_eq_true,ite_false]
    apply S.outside_congr_support w x a T hST.ordered hST.before
    intro P hP
    exact he P T ⟨⟨hP.ordered,hP.before,by rw [hP.cut]; exact hST.beforeCut,
      by rw [hP.cut]; exact hST.cut_lt_one⟩,hP.cut,hP.labels,rfl⟩
  · simp only [Spine.chooseLocation,ite_true]
    change T.run w (S.cut a) [x] (f S)=T.run w (S.cut a) [x] (g S)
    apply T.run_congr_chronology_labels w (S.cut a) [x] (S.strict_plug_split T hST.ordered) hST.beforeCut
    intro U hU hB hL
    exact he S U ⟨⟨S.strict_plug_replace T U a hST.ordered hU hB,S.before_plug_replace T U a hST.before hB,
      hB,hST.cut_lt_one⟩,rfl,rfl,by simpa only [ite_true,coe_singleton,Multiset.singleton_add] using hL⟩

theorem Spine.chooseLocation_zero (S : Spine X) (T : CompactTree X) (w : CompactWeights)
    (x : X) (a : ClockLevel) (b : Bool) :
    S.chooseLocation T w x a b (fun _ _ => 0)=0 := by
  cases b
  · exact S.outside_zero w x a
  · exact Spine.choose_zero w x (S.cut a) T

theorem Spine.chooseLocation_sum (S : Spine X) (T : CompactTree X) (w : CompactWeights)
    (x : X) (a : ClockLevel) (F : CompactTree X → ℝ) :
    (S.plug T).choose w x a F =
      S.chooseLocation T w x a true (fun P U => F (P.plug U))+
        S.chooseLocation T w x a false (fun P U => F (P.plug U)) := S.split w x a T F

theorem Spine.clock_descendant_iff (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (ho : S.ContinuationValid a T) (hn : (S.plug T).labels.Nodup) (o z : X)
    (hO : o∈T.labels) (hZ : z∈(S.plug T).labels) :
    S.cut a<(S.plug T).sharedLevel o z ↔ z∈T.labels := by
  by_cases hz : z∈T.labels
  · refine iff_of_true ?_ hz
    have hT := T.forksAfter_of_orderedForest_child (S.cut a) ⟨ho.beforeCut,S.strict_plug_split T ho.ordered,trivial⟩
    rw [S.sharedLevel_plug T o z hO hz (S.omitsOutside_of_plug_nodup T hn hz)]
    exact forksAfter_sharedLevel_gt _ ho.cut_lt_one _ _ _ hT
  · have hS := S.ordered_of_strict_plug a T ho.ordered ho.before
    exact iff_of_false (S.sharedLevel_cross_le_cut a T hS hn hO hz hZ).not_gt hz

def pairLocationTest (t : ClockLevel) (o x y : X) (b c : Bool)
    (F : CompactTree X → ℝ) (U : CompactTree X) : ℝ :=
  if decide (t<U.sharedLevel o x)=b ∧ decide (t<U.sharedLevel o y)=c then F U else 0

theorem pairLocationTest_eq_if (a : ClockLevel) (P : Spine X) (U : CompactTree X)
    (hV : P.ContinuationValid a U) (hn : (P.plug U).labels.Nodup) (t : ClockLevel) (ht : P.cut a=t)
    (o x y : X) (ho : o∈U.labels) (hx : x∈(P.plug U).labels) (hy : y∈(P.plug U).labels)
    (b c : Bool) (F : CompactTree X → ℝ) :
    pairLocationTest t o x y b c F (P.plug U)=
      if decide (x∈U.labels)=b ∧ decide (y∈U.labels)=c then F (P.plug U) else 0 := by
  unfold pairLocationTest
  simp only [←ht,P.clock_descendant_iff a U hV hn o x ho hx,P.clock_descendant_iff a U hV hn o y ho hy]

set_option maxHeartbeats 2200000 in
theorem Spine.run_pairLocations (w : CompactWeights) (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (hV : S.ContinuationValid a T) (hn : (S.plug T).labels.Nodup) (o x y : X)
    (hO : o∈T.labels) (hx : x∉(S.plug T).labels) (hy : y∉(S.plug T).labels) (hxy : x≠y)
    (b c : Bool) (F : CompactTree X → ℝ) :
    (S.plug T).run w a [x,y] (pairLocationTest (S.cut a) o x y b c F)=
      S.chooseLocation T w x a b (fun P U => P.chooseLocation U w y a c (fun R V => F (R.plug V))) := by
  let t := S.cut a
  let G := pairLocationTest t o x y b c F
  let K (P : Spine X) (U : CompactTree X) := P.chooseLocation U w y a c (fun R V => F (R.plug V))
  have hov (z : X) (hz : z∉(S.plug T).labels) : z∉T.labels := fun h => hz (S.mem_plug T h)
  have hoX : o≠x := fun h => hov x hx (h ▸ hO)
  have hoY : o≠y := fun h => hov y hy (h ▸ hO)
  have hn' : (y ::ₘ x ::ₘ (S.plug T).labels).Nodup :=
    nodup_cons.mpr ⟨fun h => (mem_cons.mp h).elim hxy.symm hy,nodup_cons.mpr ⟨hx,hn⟩⟩
  have hSecond (b' : Bool) (P : Spine X) (U : CompactTree X) (hP : S.LocationSupport a T x b' P U) :
      (P.plug U).choose w y a G=if b'=b then K P U else 0 := by
    have hY : y∉U.labels := fun h => hov y hy ((hP.mem_tree_old hxy.symm).mp h)
    have hInner (c' : Bool) :
        P.chooseLocation U w y a c' (fun R V => G (R.plug V)) =
          P.chooseLocation U w y a c' (fun R V => if b'=b ∧ c'=c then F (R.plug V) else 0) := by
      apply P.chooseLocation_congr U w y a c' hP.valid
      intro R V hR
      have hL : (R.plug V).labels=y ::ₘ x ::ₘ (S.plug T).labels := by rw [hR.plug_labels,hP.plug_labels]
      have hO' : o∈V.labels := (hR.mem_tree_old hoY).mpr ((hP.mem_tree_old hoX).mpr hO)
      have hX' : x∈(R.plug V).labels := hL.symm ▸ mem_cons_of_mem (mem_cons_self _ _)
      have hY' : y∈(R.plug V).labels := hL.symm ▸ mem_cons_self _ _
      have hXval : decide (x∈V.labels)=b' := by
        have he : x∈V.labels↔b'=true := (hR.mem_tree_old hxy).trans (hP.mem_tree_new (hov x hx))
        simpa only [Bool.decide_eq_true] using Bool.decide_congr he
      have hYval : decide (y∈V.labels)=c' := by
        simpa only [Bool.decide_eq_true] using Bool.decide_congr (hR.mem_tree_new hY)
      exact (pairLocationTest_eq_if a R V hR.valid (hL.symm ▸ hn') t (hR.cut.trans hP.cut) o x y
        hO' hX' hY' b c F).trans (by rw [hXval,hYval])
    rw [P.chooseLocation_sum U w y a G,hInner true,hInner false]
    by_cases hb : b'=b <;> cases c <;> simp only [hb,true_and,false_and,Bool.true_eq_false,
      Bool.false_eq_true,eq_self,ite_true,ite_false,Spine.chooseLocation_zero,K,add_zero,zero_add]
  change (S.plug T).choose w x a (fun V => V.choose w y a G)=_
  rw [S.chooseLocation_sum T w x a (fun V => V.choose w y a G)]
  have hFirst (d : Bool) : S.chooseLocation T w x a d (fun P U => (P.plug U).choose w y a G)=
      S.chooseLocation T w x a d (fun P U => if d=b then K P U else 0) :=
    S.chooseLocation_congr T w x a d hV _ _ (hSecond d)
  rw [hFirst true,hFirst false]
  cases b <;> simp only [Bool.true_eq_false,Bool.false_eq_true,eq_self,ite_true,ite_false,
    Spine.chooseLocation_zero,zero_add,add_zero,K]

end
end SKSharp.Heat
