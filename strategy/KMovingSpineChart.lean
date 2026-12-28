module
public import KSitesSpineProjection
public import KSitesMovingGeometry
public import KScalarWindowPair

@[expose] public section

open Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Scalar

variable {X : Type}

def Spine.pairChart (S : Spine X) (a b : X) (q : ClockLevel) : CompactTree X :=
  S.plug (scalarPairTree a b q)

theorem Spine.avoidsWindow_mono (S : Spine X) {J I : Set ClockLevel}
    (hJI : J⊆I) (hS : S.avoidsWindow I) : S.avoidsWindow J := by
  have hForest (cs : CompactForest X) (h : cs.windowForks I=0) : cs.windowForks J=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro p hp
    have hf := (CompactForest.mem_windowForks J p cs).mp hp
    have e := (CompactForest.mem_windowForks I p cs).mpr ⟨hJI hf.1,hf.2⟩
    rw [h] at e
    exact Multiset.notMem_zero _ e
  induction S with
  | hole => trivial
  | fork q L S R ih => exact ⟨fun h => hS.1 (hJI h),hForest L hS.2.1,ih hS.2.2.1,hForest R hS.2.2.2⟩

theorem Spine.windowForks_plug (S : Spine X) (J : Set ClockLevel)
    (T : CompactTree X) (hS : S.avoidsWindow J) : (S.plug T).windowForks J=T.windowForks J := by
  induction S with
  | hole => rfl
  | fork q L S R ih =>
    simp only [Spine.plug,CompactTree.windowForks,hS.1,ite_false,CompactForest.windowForks_append,
      CompactForest.windowForks,hS.2.1,hS.2.2.2,zero_add,add_zero,ih hS.2.2.1]

theorem Spine.windowForks_pairChart (S : Spine X) (a b : X) (J : Set ClockLevel)
    (q : ClockLevel) (hS : S.avoidsWindow J) (hq : q∈J) :
    (S.pairChart a b q).windowForks J=q ::ₘ 0 := by
  rw [Spine.pairChart,S.windowForks_plug J _ hS]
  simp [scalarPairTree,CompactTree.windowForks,CompactForest.windowForks,hq]

theorem Spine.retimeWindow_pairChart (S : Spine X) (a b : X) (J : Set ClockLevel)
    (q : ClockLevel) (hS : S.avoidsWindow J) (hq : q∈J) (r : ℝ) :
    retimeWindow q r (S.pairChart a b q)=S.pairChart a b (kernelLevel r) := by
  let g := Function.update id q (kernelLevel r)
  have hg (z : ClockLevel) (hz : z∉J) : g z=z := by
    have hzq : z≠q := fun h => hz (h.symm ▸ hq)
    exact Function.update_of_ne hzq _ _
  unfold retimeWindow Spine.pairChart
  rw [S.retime_plug_of_avoidsWindow J g hg hS]
  simp [g,scalarPairTree,CompactTree.retimeClocks,CompactForest.retimeClocks,CompactTree.twig]

theorem Spine.reduced_plug_replace (S : Spine X) (T U : CompactTree X)
    (hT : (S.plug T).Reduced) (hU : U.Reduced) : (S.plug U).Reduced := by
  induction S with
  | hole => exact hU
  | fork q L S R ih =>
    have h := (reducedForest_append_iff L (.cons (S.plug T) R)).mp hT.2
    change 2≤(L.append (.cons (S.plug U) R)).length ∧ _
    refine ⟨?_,(reducedForest_append_iff L (.cons (S.plug U) R)).mpr ⟨h.1,ih h.2.1,h.2.2⟩⟩
    simpa only [Spine.length_append,CompactForest.length] using hT.1

theorem Spine.pairChart_at_least (S : Spine X) (a b : X) {p q : ClockLevel}
    (hp₀ : 0<p) (hpq : p≤q) (hT : (S.pairChart a b p).orderedForks)
    (hB : Sites.Before 0 (S.pairChart a b p)) (hR : (S.pairChart a b p).Reduced) :
    (S.pairChart a b q).orderedForks ∧ Sites.Before 0 (S.pairChart a b q) ∧
      (S.pairChart a b q).Reduced := by
  have hCut : S.cut 0<p := S.cut_lt_of_strict_plug_fork 0 p _ hT (fun _ => hp₀)
  have hUp : Sites.Before (S.cut 0) (scalarPairTree a b q) := by
    intro r cs h
    have e : q=r := (CompactTree.fork.inj h).1
    exact e ▸ hCut.trans_le hpq
  have hUo : (scalarPairTree a b q).orderedForks := by simp [scalarPairTree,CompactTree.orderedForks,
    CompactTree.orderedForest,CompactTree.twig]
  have hUr : (scalarPairTree a b q).Reduced := by
    simp [scalarPairTree,CompactTree.Reduced,CompactTree.ReducedForest,CompactForest.length,CompactTree.twig]
  exact ⟨S.strict_plug_replace _ _ 0 hT hUo hUp,S.before_plug_replace _ _ 0 hB hUp,
    S.reduced_plug_replace _ _ hR hUr⟩

theorem Spine.stemBefore_of_pairChart (S : Spine X) (a b : X) (p : ClockLevel)
    (hT : (S.pairChart a b p).orderedForks) : S.stemBefore p := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    have h := (orderedForest_append_iff q L (.cons (S.pairChart a b p) R)).mp hT
    have hh := ih h.2.2.1
    refine ⟨?_,hh⟩
    cases S with
    | hole => exact h.2.1 _ _ rfl
    | fork r L' S' R' => exact (h.2.1 _ _ rfl).trans hh.1

theorem Spine.pairChart_labels (S : Spine X) (a b : X) (p q : ClockLevel) :
    (S.pairChart a b p).labels=(S.pairChart a b q).labels := by
  simp only [Spine.pairChart,Spine.plug_labels,scalarPairTree_labels]

theorem Spine.pairChart_replacement (S : Spine X) (x y : X) (J : Set ClockLevel)
    (q : ClockLevel) (hS : S.avoidsWindow J) (hq : q∈J) (r : ℝ) :
    retimeWindow q r (S.plug (scalarPairTree x y q))=S.plug (scalarPairTree x y (kernelLevel r)) :=
  S.retimeWindow_pairChart x y J q hS hq r

mutual
  theorem continuous_mapClocks_at_fixed (g : ℝ → ClockLevel → ClockLevel)
      (hg : ∀ p, Continuous (fun r => g r p))
      (S : CompactShape X) (p : clocks S) :
      Continuous (fun r => mapClocks (g r) S p) := by
    cases S with
    | leaf A => exact continuous_const
    | fork cs =>
      exact (hg p.1).prodMk (continuous_mapForestClocks_at_fixed g hg cs p.2)
  theorem continuous_mapForestClocks_at_fixed (g : ℝ → ClockLevel → ClockLevel)
      (hg : ∀ p, Continuous (fun r => g r p))
      (S : CompactForestShape X) (p : forestClocks S) :
      Continuous (fun r => mapForestClocks (g r) S p) := by
    cases S with
    | nil => exact continuous_const
    | cons T ts =>
      exact (continuous_mapClocks_at_fixed g hg T p.1).prodMk
        (continuous_mapForestClocks_at_fixed g hg ts p.2)
end

theorem continuous_windowClock_at (q p : ClockLevel) :
    Continuous (fun r : ℝ => Function.update id q (kernelLevel r) p) := by
  by_cases h : p=q
  · subst p
    simpa only [Function.update_self] using
      (continuous_projIcc : Continuous kernelLevel)
  · simpa only [Function.update_of_ne h,id_eq] using continuous_const (y := p)

theorem continuous_retimeWindow_test (f : CompactTree X → ℝ)
    (hf : ∀ S : CompactShape X, Continuous (fun p : clocks S => f (CompactShape.realize S p)))
    (q : ClockLevel) (T : CompactTree X) : Continuous (fun r => f (retimeWindow q r T)) := by
  let S := (shapeOf T).1
  let z := (shapeOf T).2
  have he : CompactShape.realize S z=T := realize_shapeOf T
  let g (r : ℝ) := Function.update id q (kernelLevel r)
  have hc := (hf S).comp (continuous_mapClocks_at_fixed g (continuous_windowClock_at q) S z)
  simpa only [Function.comp_def,realize_mapClocks_retime,he,g,retimeWindow] using hc

end
end SKSharp.Heat
