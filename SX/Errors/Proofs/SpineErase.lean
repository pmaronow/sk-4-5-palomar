module
public import SX.Errors.Statements.Current
public import ShortMixedScalarSpine
public import KSitesScalarMask

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Errors.Proofs

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Scalar SKSharp.Heat.CompactRow

private lemma notMem_spine {X : Type} (S : Spine X) (T : CompactTree X)
    (h : (S.plug T).labels.Nodup) {x : X} (hx : x ∈ T.labels) : x ∉ S.labels := by
  rw [Spine.plug_labels, Multiset.nodup_add] at h
  exact fun hs => Multiset.disjoint_left.mp h.2.2 hs hx

private lemma keepPair_false_of {X : Type} (x y z : X) (h1 : z ≠ x) (h2 : z ≠ y) :
    keepPair x y z = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  rcases Finset.mem_insert.mp ((keepPair_iff x y z).mp h) with e | e
  · exact h1 e
  · exact h2 (Finset.mem_singleton.mp e)

private lemma ab_ne (r : ErrRow) : r.a ≠ r.b := by
  intro h
  have hs := congrArg Prod.snd h
  exact Bool.false_ne_true hs

private lemma scalarPairTree_left_label {X : Type} (u v : X) (p : Level) :
    u ∈ (scalarPairTree u v p).labels := by
  simp [scalarPairTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]

private lemma scalarPairTree_right_label {X : Type} (u v : X) (p : Level) :
    v ∈ (scalarPairTree u v p).labels := by
  simp [scalarPairTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]

private lemma coeff_three (r : ErrRow) (i l : ℕ) (hil : i ≠ l) (T : CompactTree r.X)
    (ho : T.orderedForks) (hl : T.labels = (active (O := JointName r.j) {i,l}).val) :
    r.coeff i l T = scalarThreeConnected (Real.sqrt (scalarSpeed r.D)) (imageProfile r.D)
      (keepPair r.u r.v) (keepPair (mark (O := JointName r.j) i false) (mark i true))
      (keepPair (mark (O := JointName r.j) l false) (mark l true))
      (T.retimeClocks (varianceMap r.D)) := by
  have hQ : r.Q = ofTrial r.D r.hm r.ht r.hc := rfl
  have hF := scalarFactor_two_selected r.Q r.D.profile.val r.a r.b (ab_ne r) i l hil T
    (Sites.forward 0 T (Deletion.from_strict ho)) hl
  unfold ErrRow.coeff ErrRow.obs
  rw [hF, hQ, ofTrial_scalarRate r.D r.hm r.hN r.ht r.hc,
    ofTrial_levelClock r.D r.hm r.ht r.hc]
  rfl

public theorem SpineErase : SKSharp.ErrSpineEraseStatement := by
  intro r hF i l hil U hO hA
  have hφ : StrictMono (varianceMap r.D) := (trialVarianceClock_properties r.D r.hc).2.1
  have hβ : Real.sqrt (scalarSpeed r.D) ≠ 0 := (Real.sqrt_pos.mpr r.hc.2.2.1).ne'
  have hTo : (r.S.plug (CompactTree.fork r.p U)).orderedForks := hA.ordered
  have hnames : (r.S.plug (CompactTree.fork r.p U)).labels.Nodup := by
    rw [hA.names]
    exact (active (O := JointName r.j) {i,l}).nodup
  have hTreeNodup : (r.S.plug (scalarPairTree r.u r.v r.p)).labels.Nodup := by
    have e : r.S.plug (scalarPairTree r.u r.v r.p) = r.tree := rfl
    rw [e, hF.names]
    exact (active (O := JointName r.j) (∅ : Finset ℕ)).nodup
  have huMem : r.u ∈ (scalarPairTree r.u r.v r.p).labels :=
    scalarPairTree_left_label r.u r.v r.p
  have hvMem : r.v ∈ (scalarPairTree r.u r.v r.p).labels :=
    scalarPairTree_right_label r.u r.v r.p
  have hu : r.u ∉ r.S.labels := notMem_spine r.S _ hTreeNodup huMem
  have hv : r.v ∉ r.S.labels := notMem_spine r.S _ hTreeNodup hvMem
  have hm : ∀ k ∈ ({i,l} : Finset ℕ), ∀ b : Bool,
      mark (O := JointName r.j) k b ∉ r.S.labels := fun k hk b =>
    notMem_spine r.S (CompactTree.fork r.p U) hnames (hA.members k hk b)
  have hi0 := hm i (by simp) false
  have hi1 := hm i (by simp) true
  have hl0 := hm l (by simp) false
  have hl1 := hm l (by simp) true
  have hO' : ((r.S.retimeClocks (varianceMap r.D)).plug
      ((CompactTree.fork r.p U).retimeClocks (varianceMap r.D))).orderedForks := by
    rw [← Spine.retime_plug]
    exact CompactTree.ordered_retime hφ _ hTo
  have hK : ∀ z ∈ (r.S.retimeClocks (varianceMap r.D)).labels,
      keepPair r.u r.v z = false ∧
      keepPair (mark (O := JointName r.j) i false) (mark i true) z = false ∧
      keepPair (mark (O := JointName r.j) l false) (mark l true) z = false := by
    intro z hz
    rw [spineRetime_labels] at hz
    exact ⟨keepPair_false_of r.u r.v z (fun h => hu (h ▸ hz)) (fun h => hv (h ▸ hz)),
      keepPair_false_of _ _ z (fun h => hi0 (h ▸ hz)) (fun h => hi1 (h ▸ hz)),
      keepPair_false_of _ _ z (fun h => hl0 (h ▸ hz)) (fun h => hl1 (h ▸ hz))⟩
  rw [coeff_three r i l hil _ hTo hA.names, Spine.retime_plug]
  unfold ErrRow.connected ErrRow.maskA ErrRow.maskI
  exact scalarThreeConnected_plug_omit _ hβ _ _ _ _ _ hK _ hO'

end SKSharp.Errors.Proofs
