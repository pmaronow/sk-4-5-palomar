module
public import HeatPruneEndpoint
public import HeatJointFourth

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} {X : Type}

theorem GridTree.trim_pair_geometry {h : ℕ} (q : ℕ → ClockLevel) (hq : q 0=1)
    (keep : X → Prop) (t : GridTree X h) {x y : X} (hx : keep x) (hy : keep y)
    (hxt : (labels h t.expand).count x=1) (hyt : (labels h t.expand).count y=1) (U : CompactTree X)
    (hU : (t.compact q).trimKeep keep = some U) :
    ((t.compact q).shareLeaf x y ↔ U.shareLeaf x y) ∧ (t.compact q).sharedLevel x y = U.sharedLevel x y := by
  obtain ⟨B,hBc,hBp⟩ := GridTree.trim_witness keep q t U hU
  have hxb : (labels h B.expand).count x=1 := by rw [hBp,labels_prune,count_filter,ite_eq_left hx]; exact hxt
  have hyb : (labels h B.expand).count y=1 := by rw [hBp,labels_prune,count_filter,ite_eq_left hy]; exact hyt
  have he : prune keep h t.expand = prune keep h B.expand := by rw [hBp,prune_idempotent]
  have hP := pairHeight_invariant_prune keep hx hy he hxt hyt hxb hyb
  have hT := GridTree.compact_pairHeight q hq x y t hxt hyt
  have hB := GridTree.compact_pairHeight q hq x y B hxb hyb
  rw [hBc] at hB
  exact ⟨hT.1.trans ((congrArg (· = 0) hP).to_iff.trans hB.1.symm),
    hT.2.trans ((congrArg q hP).trans hB.2.symm)⟩

namespace CompactRow

variable (Q : CompactRow n)

theorem trimmed_pair_geometry (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (keep : X → Prop)
    (T U : CompactTree X) (ho : T.orderedForks) {x y : X} (hx : keep x) (hy : keep y)
    (hxt : T.labels.count x=1) (hyt : T.labels.count y=1) (hU : T.trimKeep keep = some U) :
    (T.shareLeaf x y ↔ U.shareLeaf x y) ∧ T.sharedLevel x y = U.sharedLevel x y := by
  let S := insert 0 (insert 1 T.forkNodes)
  let G := GridLaw.preserving μ Q.floor Q.floor_range hμ (hν 0) (hν 1) S (by simp [S]) (by simp [S]) 0
  have hS : T.forkNodes ⊆ G.nodes := by
    intro q hq
    exact GridLaw.mem_preservingNodes S (by simp [S]) (by simp [S]) 0 (by simp [S,hq])
  obtain ⟨t,ht⟩ := CompactTree.GridNodes.embed_root G.toGridNodes T hS ho
  have hq : G.clock 0 = 1 := by rw [← G.schemeClock_eq]; rfl
  have h := GridTree.trim_pair_geometry G.clock hq keep t hx hy
    (by rwa [← GridTree.labels_compact G.clock t,ht]) (by rwa [← GridTree.labels_compact G.clock t,ht]) U (by rwa [ht])
  rwa [ht] at h

variable {O : Type} [Fintype O]

def pairPowerTest (H : (O → Configuration n) → ℝ) (i m : ℕ) (T : CompactTree (Name O))
    (a : Assignment (Configuration (n+1)) (active (O := O) {i})) : ℝ :=
  H (oldReadOn _ a) *
    |compactRestPair Q.alpha Q.center i T (fun x => SKRow.restConfiguration (readAssignment a x))|^m

theorem pairPowerTest_congr (H : (O → Configuration n) → ℝ) (i m : ℕ) {T U : CompactTree (Name O)}
    (hg : (T.shareLeaf (mark i false) (mark i true) ↔ U.shareLeaf (mark i false) (mark i true)) ∧
      T.sharedLevel (mark i false) (mark i true) = U.sharedLevel (mark i false) (mark i true)) :
    Q.pairPowerTest H i m T = Q.pairPowerTest H i m U := by
  funext a
  unfold pairPowerTest compactRestPair
  rw [propext hg.1,hg.2]

set_option backward.isDefEq.respectTransparency false in
theorem powerMoment_single_named (μ : Paper.ParisiMeasure) (H : (O → Configuration n) → ℝ)
    {A : Labels} {i : ℕ} (hi : i∈A) (m : ℕ) (T : CompactTree (Name O)) :
    Q.powerMoment μ H A (singlePower i m) T =
      Q.namedEndpoint μ (active (O := O) {i}) (Q.pairPowerTest H i m T) T := by
  unfold powerMoment namedEndpoint endpointValue
  dsimp only
  apply integral_congr_ae
  filter_upwards [] with σ
  unfold powerObservable pairPowerTest oldReadOn
  dsimp only
  rw [realize_shapeOf]
  have hOld : (fun x => SKRow.restConfiguration (readAssignment (readNames (active (O := O) {i}) (shapeOf T).1 σ) (Sum.inl x))) =
      (fun x => SKRow.restConfiguration (readName (shapeOf T).1 σ (Sum.inl x))) :=
    funext fun x => congrArg SKRow.restConfiguration (read_mem _ (active_original {i} x))
  rw [hOld]
  congr 1
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [singlePower,hj]) (fun hn => (hn hi).elim)]
  dsimp only [singlePower,compactRestPair]
  rw [ite_eq_left rfl]
  have h₁ := read_mem (readNames (active (O := O) {i}) (shapeOf T).1 σ)
    ((active_mark {i} i false).mpr (Finset.mem_singleton_self i))
  have h₂ := read_mem (readNames (active (O := O) {i}) (shapeOf T).1 σ)
    ((active_mark {i} i true).mpr (Finset.mem_singleton_self i))
  rw [h₁,h₂]

theorem trimmed_powerMoment_single (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (H : (O → Configuration n) → ℝ)
    {A : Labels} {i : ℕ} (hi : i∈A) (m : ℕ) (T U : CompactTree (Name O)) (ho : T.orderedForks)
    (hT : T.labels=(active (O := O) A).val)
    (hU : T.trimKeep (fun x => x∈active (O := O) {i}) = some U) :
    Q.powerMoment μ H A (singlePower i m) T = Q.powerMoment μ H {i} (singlePower i m) U := by
  let M := active (O := O) {i}
  have hCt (x : Name O) (hx : x∈M) : @Multiset.count (Name O) (Classical.decEq _) x T.labels=1 := by
    have hSub : ({i} : Labels) ⊆ A := Finset.singleton_subset_iff.mpr hi
    have hh := active_mono (O := O) hSub hx
    rw [hT]
    exact @Multiset.count_eq_one_of_mem (Name O) (Classical.decEq _) x (active A).val (active A).nodup hh
  have hx : mark (O := O) i false ∈ M := (active_mark {i} i false).mpr (Finset.mem_singleton_self i)
  have hy : mark (O := O) i true ∈ M := (active_mark {i} i true).mpr (Finset.mem_singleton_self i)
  have hg := Q.trimmed_pair_geometry μ hμ hν (fun x => x∈M) T U ho hx hy (hCt _ hx) (hCt _ hy) hU
  rw [Q.powerMoment_single_named μ H hi,Q.powerMoment_single_named μ H (Finset.mem_singleton_self i)]
  rw [Q.trimmed_namedEndpoint μ hμ hν M (Q.pairPowerTest H i m T) T U ho hCt hU,Q.pairPowerTest_congr H i m hg]

end CompactRow
end
end SKSharp.Heat
