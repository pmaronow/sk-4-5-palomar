module
public import SX.Short.Statements.MovingDistinct
public import KBinaryScalarPayoff
public import KSpineOutsideSupport
public import HeatCompactMarks

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar

namespace MovingPlacement
variable {s n} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h)

theorem change_shared (a b : Level) (e : Option Bool) (P : Spine (N h))
    (hn : (view d e P).labels.Nodup)
    (hs : (view d e P).shareLeaf (mark 0 false) (mark 0 true)) :
    change d a b e P = 0 := by
  have hm : level (view d e P) = 1 :=
    CompactTree.sharedLevel_eq_one_of_share _ _ _ hn hs
  have htop : (1 : Level) ∉ range d.v := by
    rintro ⟨i,hi⟩
    have hi' := (d.chart.2 (d.v i) (List.mem_append.mpr (.inl
      (List.mem_ofFn.mpr ⟨i,rfl⟩)))).1.2
    exact (ne_of_lt hi') hi
  rw [view, CompactTree.retime_shareLeaf] at hs
  rw [change, exteriorPhysicalWeight, scalarClockResponse,
    ite_eq_right (fun hh => hh.2 hs), hm, project, ite_eq_right htop, sub_self, zero_mul]

theorem ok_distinctPay (F : Pay h) (e : Option Bool) (hf : ok (F e)) :
    ok (distinctPay F e) := by
  obtain ⟨hm,B,hB⟩ := hf
  constructor
  · intro S
    obtain ⟨T,q,_,he⟩ := S.plug_clockMeasurable
      (Prod.snd : Unit × SpineShape.clocks S → SpineShape.clocks S) measurable_snd
      (CompactTree.ClockMeasurable.const (exteriorLeaf 0 e))
    simp only [distinctPay, he, CompactShape.labels_realize]
    exact Measurable.ite (MeasurableSet.const (CompactShape.shapeLabels T).Nodup)
      (hm S) measurable_const
  · refine ⟨max B 0, fun P => ?_⟩
    rw [distinctPay]
    split
    · exact (hB P).trans (le_max_left _ _)
    · rw [abs_zero]
      exact le_max_right _ _

theorem live_distinct_change (a b : Level) (ho : ∀ e, ok (change d a b e)) :
    live d (distinctPay (change d a b)) := by
  refine ⟨fun e => ok_distinctPay _ e (ho e), fun e P hs => ?_⟩
  rw [distinctPay]
  split
  · rename_i hn
    exact change_shared d a b e P (by rwa [view, CompactTree.retime_labels]) hs
  · rfl

theorem sum_distinctPay (F : Pay h) {k} {c : Grid h} (hc : Grid.Covers d c k) :
    c.sum x.D (distinctPay F) = c.sum x.D F := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [hc.2.2.2 i] with r hr
  apply integral_congr_ae
  filter_upwards [hr] with y hy
  by_cases h0 : c.a i (r,y) = 0
  · simp only [h0,zero_mul]
  · have hn := (hy h0).1.names
    rw [Grid.U, view, CompactTree.retime_labels] at hn
    rw [distinctPay, ite_eq_left hn]

theorem exterior_strict (hs : d.strict) :
    StrictAt 0 (d.spine.pairChart (mark 0 false) (mark 0 true) 1) := by
  have hm : StrictMono (varianceMap x.D) := f.hc.2.2.2.2.1
  have h₀ : varianceMap x.D 0 = 0 := f.hc.2.2.2.2.2.1
  have h₁ : varianceMap x.D 1 = 1 := f.hc.2.2.2.2.2.2.1
  have hv : List.Pairwise (· < ·) ((0 : Level) :: (List.ofFn d.v ++ [1])) := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_,hs,by simp,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · exact (d.chart.2 q (List.mem_append.mpr (.inl hq))).1.1
      · rw [List.mem_singleton.mp hq]
        exact zero_lt_one
    · intro q hq u hu
      rw [List.mem_singleton.mp hu]
      exact (d.chart.2 q (List.mem_append.mpr (.inl hq))).1.2
  have hr : List.Pairwise (· < ·)
      (((0 : Level) :: (List.ofFn d.v ++ [1])).map (varianceMap x.D)) :=
    List.pairwise_map.mpr (hv.imp (fun hlt => hm hlt))
  apply (comb_order _ _ (jointPast (fun i => varianceMap x.D (d.v i))) 0 1).mpr
  simpa only [jointPast,List.map_cons,List.map_append,List.map_nil,List.map_ofFn,
    h₀,h₁,Function.comp_def] using hr

theorem exterior_distinct :
    (mark 0 false ::ₘ mark 0 true ::ₘ d.spine.labels).Nodup := by
  have hlabels := comb_labels (mark 0 false) (mark 0 true)
    (jointPast (fun i => varianceMap x.D (d.v i))) 1
  change (d.spine.plug (scalarPairTree _ _ 1)).labels = _ at hlabels
  rw [Spine.plug_labels] at hlabels
  simp only [scalarPairTree,CompactTree.labels,CompactTree.forestLabels,CompactTree.twig,
    Multiset.add_cons,add_zero] at hlabels
  rw [Multiset.cons_swap, hlabels, jointPast, List.ofFn_eq_map, List.flatMap_map]
  simp [mark,List.mem_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => by simp, (List.nodup_finRange h).imp ?_⟩
  intro i j hij
  simp [Function.onFun,Ne.symm hij]

theorem outside_distinctPay (hs : d.strict) (F : Pay h) :
    outside d F = outside d (distinctPay F) := by
  let T : Tree h := scalarPairTree (mark 0 false) (mark 0 true) 1
  let w := nativeScalarWeights (imageProfile x.D) x.D.s
  have ho : StrictAt 0 (d.spine.plug T) := exterior_strict d hs
  have hn := exterior_distinct d
  have hn' := hn
  rw [Multiset.cons_swap] at hn'
  unfold outside
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply d.spine.outside_congr_support w (mark 0 false) 0 T ho.2 ho.1
    intro P hp
    apply P.outside_congr_support w (mark 0 true) 0 T hp.ordered hp.before
    intro Q hq
    symm
    apply ite_eq_left
    rw [Spine.plug_labels,hq.labels,hp.labels,exteriorLeaf,CompactTree.labels,add_zero]
    exact hn'
  · apply d.spine.outside_congr_support w (mark 0 false) 0 T ho.2 ho.1
    intro P hp
    symm
    apply ite_eq_left
    rw [Spine.plug_labels,hp.labels,exteriorLeaf,CompactTree.twig,CompactTree.labels,
      Multiset.add_cons,add_zero]
    exact hn'
  · apply d.spine.outside_congr_support w (mark 0 true) 0 T ho.2 ho.1
    intro P hp
    symm
    apply ite_eq_left
    rw [Spine.plug_labels,hp.labels,exteriorLeaf,CompactTree.twig,CompactTree.labels,
      Multiset.add_cons,add_zero]
    exact hn

theorem namedPrice_grid {k} (hp : namedPrice d k) : gridAgreement d k := by
  intro hs a ha b hb c hc
  have hok := (hp hs a ha b hb).2.2.1
  exact (outside_distinctPay d hs _).trans
    ((hc.2.2.1 _ (live_distinct_change d a b hok)).trans (sum_distinctPay d _ hc))

end MovingPlacement
end
end SKSharp
