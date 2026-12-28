module
public import KSitesSpineProjection
public import KMovingSpineChart

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree

variable {X : Type}

theorem CompactForest.chooseChildren_congr_ordered_labels (w : CompactWeights) (x : X) (p : ClockLevel)
    (cs : CompactForest X) (ho : orderedForest p cs) (f g : CompactForest X→ℝ)
    (he : ∀ ds, orderedForest p ds → forestLabels ds=x ::ₘ forestLabels cs → f ds=g ds) :
    chooseChildren w x p cs f=chooseChildren w x p cs g := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) generalizing f g with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T ts _ ih =>
    simp only [CompactTree.chooseChildren]
    congr 1
    · change T.run w p [x] (fun U => f (.cons U ts))=T.run w p [x] (fun U => g (.cons U ts))
      apply T.run_congr_chronology_labels w p [x] ho.2.1 ho.1
      intro U hU hb hUlabels
      refine he (.cons U ts) ⟨hb,hU,ho.2.2⟩ ?_
      simp only [forestLabels,hUlabels,coe_singleton,Multiset.singleton_add,cons_add]
    · apply ih ho.2.2
      intro ds hds hlabels
      refine he (.cons T ds) ⟨ho.1,ho.2.1,hds⟩ ?_
      simp only [forestLabels,hlabels,add_cons]

structure Spine.OutsideSupport (x : X) (a : ClockLevel) (S : Spine X) (T : CompactTree X) (P : Spine X) : Prop where
  ordered : (P.plug T).orderedForks
  before : Sites.Before a (P.plug T)
  cut : P.cut a=S.cut a
  labels : P.labels=x ::ₘ S.labels

set_option maxHeartbeats 1100000 in
theorem Spine.outside_congr_support (w : CompactWeights) (x : X) (a : ClockLevel)
    (S : Spine X) (T : CompactTree X) (ho : (S.plug T).orderedForks) (hb : Sites.Before a (S.plug T))
    (f g : Spine X→ℝ) (he : ∀ P,S.OutsideSupport x a T P→f P=g P) :
    S.outside w x a f=S.outside w x a g := by
  induction S generalizing a f g with
  | hole => rfl
  | fork q L S R ih =>
    let S₀ : Spine X := .fork q L S R
    have hq : a<q := hb _ _ rfl
    have hOrd : orderedForest q (L.append (.cons (S.plug T) R)) := ho
    obtain ⟨hL,hSbefore,hSo,hR⟩ := (orderedForest_append_iff q L (.cons (S.plug T) R)).mp hOrd
    have hBefore (L' : CompactForest X) (S' : Spine X) (R' : CompactForest X) :
        Sites.Before a ((Spine.fork q L' S' R').plug T) := by
      intro p cs h
      have h' : q=p := (CompactTree.fork.inj h).1
      exact h' ▸ hq
    have hMid (P : Spine X) (hP : S.OutsideSupport x q T P) :
        S₀.OutsideSupport x a T (.fork q L P R) := by
      refine ⟨(orderedForest_append_iff q L (.cons (P.plug T) R)).mpr ⟨hL,hP.before,hP.ordered,hR⟩,
        hBefore L P R,hP.cut,?_⟩
      simp only [S₀,Spine.labels,hP.labels,cons_add,add_cons]
    have hLeft (L' : CompactForest X) (hP : orderedForest q L') (hLab : forestLabels L'=x ::ₘ forestLabels L) :
        S₀.OutsideSupport x a T (.fork q L' S R) := by
      refine ⟨(orderedForest_append_iff q L' (.cons (S.plug T) R)).mpr ⟨hP,hSbefore,hSo,hR⟩,hBefore L' S R,rfl,?_⟩
      simp only [S₀,Spine.labels,hLab,cons_add]
    have hRight (R' : CompactForest X) (hP : orderedForest q R') (hLab : forestLabels R'=x ::ₘ forestLabels R) :
        S₀.OutsideSupport x a T (.fork q L S R') := by
      refine ⟨(orderedForest_append_iff q L (.cons (S.plug T) R')).mpr ⟨hL,hSbefore,hSo,hP⟩,hBefore L S R',rfl,?_⟩
      simp only [S₀,Spine.labels,hLab,add_cons]
    have hTwig (t : ClockLevel) : Sites.Before t (CompactTree.twig x) := by
      intro p ds h
      cases h
    have hJoin : S₀.OutsideSupport x a T (.fork q (.cons (.twig x) L) S R) := by
      apply hLeft
      · exact ⟨hTwig q,trivial,hL⟩
      · simp only [forestLabels,CompactTree.twig,CompactTree.labels,cons_add,zero_add]
    have hBorn (z : ClockLevel) (hz : z∈Ioo a q) : S₀.OutsideSupport x a T (S₀.lb x z) := by
      refine ⟨?_,?_,rfl,?_⟩
      · change orderedForest z (.cons (S₀.plug T) (.cons (.twig x) .nil))
        refine ⟨?_,ho,⟨hTwig z,trivial,trivial⟩⟩
        intro p cs h
        have hp : q=p := (CompactTree.fork.inj h).1
        exact hp ▸ hz.2
      · intro p cs h
        have hp : z=p := (CompactTree.fork.inj h).1
        exact hp ▸ hz.1
      · simp only [Spine.lb,Spine.labels,forestLabels,CompactTree.twig,CompactTree.labels,zero_add,add_zero,add_cons]
    simp only [Spine.outside]
    rw [ih q hSo hSbefore _ _ (fun P hP => he _ (hMid P hP)),
      L.chooseChildren_congr_ordered_labels w x q hL _ _ (fun P hP hLab => he _ (hLeft P hP hLab)),
      R.chooseChildren_congr_ordered_labels w x q hR _ _ (fun P hP hLab => he _ (hRight P hP hLab)),
      he _ hJoin]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun z hz => he _ (hBorn z hz))

theorem Spine.stemBefore_of_ordered_cut (a q : ClockLevel) (S : Spine X)
    (hS : S.ordered a) (hq : S.cut a<q) : S.stemBefore q := by
  induction S generalizing a with
  | hole => trivial
  | fork p L S R ih => exact ⟨(S.le_cut hS.2).trans_lt hq,ih p hS.2 hq⟩

theorem Spine.sharedLevel_cross_le_cut (a : ClockLevel) (S : Spine X) (T : CompactTree X)
    (hS : S.ordered a) (hn : (S.plug T).labels.Nodup) {x y : X}
    (hx : x∈T.labels) (hy : y∉T.labels) (hY : y∈(S.plug T).labels) :
    (S.plug T).sharedLevel x y≤S.cut a := by
  by_contra h
  have hq : S.cut a<(S.plug T).sharedLevel x y := lt_of_not_ge h
  exact (lt_irrefl _) (S.sharedLevel_cross_lt T _ (S.stemBefore_of_ordered_cut a _ hS hq) hn hx hy hY)

end
end SKSharp.Heat
