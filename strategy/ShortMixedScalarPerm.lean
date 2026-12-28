module
public import ShortMixedScalarGrid

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

open CompactShape CompactRow SKRow.Schedule

set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem scalarMaskedEndpoint_eq (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (K : X → Bool) (T : CompactTree X) (ho : T.forward 0) :
    endpointValue (scalarRestartSpinModel β hβ) μ s id (scalarMaskedObservable K) T =
      scalarSelected β μ K T := by
  let P := (shapeOf T).1
  let q := (shapeOf T).2
  have he : CompactShape.realize P q = T := realize_shapeOf T
  have hq : clockOrdered 0 P q := ho
  have h := nativeScalarEndpoint_selectedProduct β hβ μ s id monotone_id rfl K P q
  rwa [clip_eq P 0 q hq,mapClocks_id,he] at h

theorem scalarSelected_gatedRun_perm (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Ioc (0:ℝ) 1) (hμ : μ ∈ scalarFloor s) (hν : ∀ r, parisiFreeMeasure μ s {r}=0)
    (q : ClockLevel) (hq₀ : 0<q) (hq₁ : q<1) (T : CompactTree X) (ho : T.orderedForks) (hBefore : Sites.Before 0 T)
    {xs ys : List X} (hxy : xs.Perm ys) (hd : ((↑xs : Multiset X)+T.labels).Nodup)
    (K : X → Bool) (gs : List (ClockGate X))
    (hgs : ∀ g∈gs, g.1∈(↑xs : Multiset X)+T.labels ∧ g.2.1∈(↑xs : Multiset X)+T.labels) :
    T.run (nativeScalarWeights μ s) 0 xs (fun V => clockGateProduct (hardClockGate q) gs V*scalarSelected β μ K V) =
      T.run (nativeScalarWeights μ s) 0 ys (fun V => clockGateProduct (hardClockGate q) gs V*scalarSelected β μ K V) := by
  let ν := parisiFreeMeasure μ s
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite μ s
  let nodes : Finset ClockLevel := insert q (insert 0 (insert 1 T.forkNodes))
  have h0 : 0∈nodes := by simp [nodes]
  have h1 : 1∈nodes := by simp [nodes]
  let R := FRSB.preservingRound nodes
  let profiles := FRSB.preservingMeasure μ nodes
  let grid k := GridLaw.preserving μ s hs hμ (hν 0) (hν 1) nodes h0 h1 k
  have hS (k : ℕ) : T.forkNodes ⊆ (grid k).nodes := by
    intro z hz
    apply GridLaw.mem_preservingNodes nodes h0 h1 k
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
  have hEmb (k : ℕ) : ∃ U : GridTree X ((grid k).steps+2), U.compact (grid k).clock=T := by
    obtain ⟨U,hU⟩ := CompactTree.GridNodes.embed_root (grid k).toGridNodes T (hS k) ho
    refine ⟨cast (congrArg (GridTree X) (grid k).steps_add_two.symm) U,?_⟩
    exact (GridTree.compact_cast (grid k).clock (grid k).steps_add_two.symm U).trans hU
  choose B hB using hEmb
  have hμlim : Tendsto profiles atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ nodes
  let J := scalarMaskedObservable K
  let Q := scalarRestartSpinModel β hβ
  let F := endpointTests Q s hμlim monotone_id rfl continuous_id (fun _ => J) J
    (fun _ _ _ => continuous_const) (fun _ => ⟨1,zero_le_one,fun _ t _ => scalarMaskedObservable_bound K t⟩)
    (fun _ _ _ _ _ => tendsto_const_nhds)
  let F₀ := endpointTests (l := atTop) Q s (tendsto_const_nhds (x := μ) (f := atTop))
    monotone_id rfl continuous_id (fun _ : ℕ => J) J
    (fun _ _ _ => continuous_const) (fun _ => ⟨1,zero_le_one,fun _ t _ => scalarMaskedObservable_bound K t⟩)
    (fun _ _ _ _ _ => tendsto_const_nhds)
  have hb (P : Paper.ParisiMeasure) (V : CompactTree X) : ‖endpointValue Q P s id J V‖ ≤ 1 := by
    let t := (shapeOf V).1
    let p := (shapeOf V).2
    have hV : CompactShape.realize t p=V := realize_shapeOf V
    rw [← hV,endpointValue_realize,mapClocks_id]
    let _ := spinLaw_probability Q P s t (CompactShape.clip 0 t p)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := spinLaw Q P s t (CompactShape.clip 0 t p)) (.of_forall (scalarMaskedObservable_bound K t p))
  let M := ((↑xs : Multiset X)+T.labels).toFinset
  let g (k : ℕ) (U : Signed.Tree X ((grid k).steps+2)) := finiteClockGateProduct (grid k) q gs U *
    finiteScalarMasked β hβ s hs (grid k) K M U
  have hF (k : ℕ) (U : GridTree X ((grid k).steps+2)) (hU : U.expLabels = ↑xs+(B k).expLabels) :
      g k U.expand = clockGateProduct (hardClockGate q) gs (U.compact (grid k).clock)*F.grid k (U.compact (grid k).clock) := by
    have hOld : (B k).expLabels=T.labels := ((GridTree.labels_compact (grid k).clock (B k)).symm.trans
      (congrArg CompactTree.labels (hB k)))
    have hM : U.expLabels=M.val := by
      rw [hU,hOld,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hd]
    have hc (x : X) (h : x ∈ (↑xs : Multiset X)+T.labels) : U.expLabels.count x=1 := by
      rw [hU,hOld]
      exact Multiset.count_eq_one_of_mem hd h
    have he := finiteScalarMasked_grid β hβ s hs (grid k) rfl K M U hM
    have hh := grid_clockGateProduct (grid k) q gs U (fun g hg => ⟨hc _ (hgs g hg).1,hc _ (hgs g hg).2⟩)
    have ho' : (U.compact (grid k).clock).forward 0 := by
      rw [← GridTree.realize_clockTuple (q := (grid k).clock)]
      unfold CompactTree.forward
      rw [shapeOf_realize]
      exact GridTree.ordered_clockTuple (grid k).clock_antitone U 0 ((grid k).clock _).property.1
    unfold g
    rw [hh,he,← scalarMaskedEndpoint_eq β hβ (grid k).profile s K (U.compact (grid k).clock) ho']
    rfl
  have hperm := F.run_perm_clockGate_of_grid hν R (FRSB.measurable_preservingRound nodes)
    (FRSB.tendsto_preservingRound nodes) s q hq₀ hq₁ hxy gs T zero_le_one (fun k U => hb (profiles k) U)
    (hb μ) (fun t => (F₀.measurable 0 t).comp measurable_snd) grid (fun _ => rfl) B hB g hF
  let f (U : CompactTree X) := clockGateProduct (hardClockGate q) gs U*scalarSelected β μ K U
  have hW (l : List X) : T.run (.ofFree s ν) 0 l f = T.run (nativeScalarWeights μ s) 0 l f :=
    CompactTree.run_eq_positive_weights (w := .ofFree s ν) (W := nativeScalarWeights μ s) rfl
      (fun r hr => (nativeScalarWeights_left_eq_ofFree μ s ⟨hs.1.le,hs.2⟩ hμ r hr).symm)
      (fun r _ => (nativeScalarWeights_right_eq_ofFree μ s ⟨hs.1.le,hs.2⟩ hμ r).symm)
      0 l T ho hBefore f
  have hE (l : List X) : T.run (.ofFree s ν) 0 l f =
      T.run (.ofFree s ν) 0 l (fun U => clockGateProduct (hardClockGate q) gs U*F.limit U) := by
    apply Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) 0 T ho
    intro U hU _ _
    exact congrArg (clockGateProduct (hardClockGate q) gs U * ·)
      (scalarMaskedEndpoint_eq β hβ μ s K U (Sites.forward 0 U (Deletion.from_strict hU))).symm
  exact (hW xs).symm.trans ((hE xs).trans (hperm.trans ((hE ys).symm.trans (hW ys))))

end
end SKSharp.Scalar
