module
public import SKUpper.Assemblies.VI.ReservedReplacementPhaseTransportV13
public import SKUpper.Assemblies.VI.ReservedSinglePaddingAppendNextV12

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace SKUpper

theorem ReservedMoveTransportV6.hasRankInverse_transV13
    {D : Trial} {k l m : ℕ} {H : HistoryTree k} {I : HistoryTree l} {J : HistoryTree m}
    (M : ReservedMoveTransportV6 D H I) (N : ReservedMoveTransportV6 D I J)
    (hM : M.HasRankInverseV13) (hN : N.HasRankInverseV13) :
    (M.transV10 N).HasRankInverseV13 := by
  obtain ⟨im,hm,em⟩ := hM
  obtain ⟨in_,hn,en⟩ := hN
  have ep := ae_of_ae_map M.measurableRank.aemeasurable (M.rankLaw.symm ▸ en)
  refine ⟨im ∘ in_,hm.comp hn,?_⟩
  filter_upwards [em,ep] with x h₁ h₂
  change im (in_ (N.rank (M.rank x))) = x
  rw [h₂,h₁]

namespace Subdivision

theorem nativePromotion_hasRankInverseV13
    (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1) :
    (nativePromotion_moveTransportV6 D H a lo hi).HasRankInverseV13 := by
  let lift : AddressChoice H.vertices → AddressChoice (H.vertices+1) :=
    Sum.elim (fun i => .inl (keep a.1 i)) (fun x => .inr
      ((point a.1 a.2 (x.1,freeQuantile D x.2)).1,x.2))
  have cut : MeasurableSet {x : Fin (H.vertices+1) × ℝ |
      x.1 = a.1 ∧ freeQuantile D x.2 ≤ a.2} := by
    change MeasurableSet {x : Fin (H.vertices+1) × ℝ |
      x.1 = a.1 ∧ (freeQuantile D x.2 : ℝ) ≤ (a.2 : ℝ)}
    exact ((measurable_fst (α := Fin (H.vertices+1)) (β := ℝ))
      (measurableSet_singleton a.1)).inter
      (measurableSet_le (measurable_subtype_coe.comp
        ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd))
        measurable_const)
  have first : Measurable (fun x : Fin (H.vertices+1) × ℝ =>
      (point a.1 a.2 (x.1,freeQuantile D x.2)).1) := by
    change Measurable (fun x => if x ∈ {x : Fin (H.vertices+1) × ℝ |
      x.1 = a.1 ∧ freeQuantile D x.2 ≤ a.2} then pivot a.1 else keep a.1 x.1)
    exact Measurable.ite cut measurable_const
      ((measurable_of_finite (keep a.1)).comp measurable_fst)
  refine ⟨lift, (measurable_inl.comp (measurable_of_finite (keep a.1))).sumElim
    (measurable_inr.comp (first.prodMk measurable_snd)),?_⟩
  change ∀ᵐ x ∂addressRankMeasure D (skeleton H.skeleton a.1 a.2 lo hi),
    lift (dropRankChoiceV6 a.1 x) = x
  filter_upwards [ae_dropSubdivision_addressV12 D H.skeleton hk a.1 a.2 lo hi] with x h
  cases x with
  | inl j =>
    have hp := h.2
    change point a.1 a.2 (a.1.predAbove j,H.skeleton.level (a.1.predAbove j)) = _ at hp
    rw [point_vertex H.skeleton a.1 a.2 hi] at hp
    exact congrArg Sum.inl (congrArg Prod.fst hp)
  | inr pair =>
    obtain ⟨j,w⟩ := pair
    have hp := h.2
    change point a.1 a.2 (a.1.predAbove j,freeQuantile D w) = (j,freeQuantile D w) at hp
    have hj : (point a.1 a.2 (a.1.predAbove j,freeQuantile D w)).1 = j := congrArg Prod.fst hp
    exact congrArg Sum.inr (Prod.ext hj rfl)

end Subdivision

theorem reservedSinglePaddingAppendNextInverse_of_relabelV13
    (relabeled : ReservedSinglePaddingAppendRelabelV12Statement)
    (D : Trial) {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l) (hk : 0 < k) (hl : 0 < l)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G) :
    let omitPad := Subdivision.nativePromotion_moveTransportV6 D J a lo hi
    let base := pre.moveTransport.transV10 omitPad
    ReservedWithinMoveAEV6 D H (fun u =>
      ∃ next : ReservedPaddingNextRankV12 (D := D) base.name (u.apply F) ((base.move u).apply G),
        next.moves.HasRankInverseV13) := by
  intro omitPad base
  have addr := pre.moveTransport.ae_pull (Subdivision.nativePromotion_moveAddressesV12 D J hl a lo hi)
  apply ReservedWithinMoveAEV6.of_and (reservedWithinMove_ae_legalV9 D H hk) addr
  intro u hu addresses
  have paid : ReservedMoveLegalV4 D J (base.move u) := by
    change ReservedMoveLegalV4 D J ((pre.moveTransport.transV10 omitPad).move u)
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact Subdivision.paddingMoveAddresses_legalV12 D J a lo hi _ addresses
  have each := relabeled D k l H J a lo hi pre F G hF hG u True.intro hu addresses paid
  change (if site : a ∈ (base.move u).oldSitesV12 (D := D) (H := J) then
    Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) ((base.move u).apply G) ((base.move u).apply G).after)
    else Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) ((base.move u).apply G)
      (reservedCanonicalUnusedSite_promotionV12 G hG (base.move u) paid a lo hi site).after)) at each
  by_cases used : a ∈ (base.move u).oldSitesV12 (D := D) (H := J)
  · rw [dite_eq_left used] at each
    obtain ⟨E⟩ := each
    exact ⟨⟨E.graph.moveTransport,E.old,E.first,E.second,E.meetsV12⟩,E.graph.hasRankInverseV13⟩
  · rw [dite_eq_right used] at each
    obtain ⟨E⟩ := each
    let M := reservedCanonicalUnusedSite_rankTransportV12 G hG (base.move u) paid a lo hi used
    let Y := (base.move u).apply G
    let cut := Y.keep.point a
    have interior := reservedCanonicalUnusedSite_interiorV12 G hG (base.move u) paid a lo hi used
    have arity : 0 < Y.arity := Nat.zero_lt_of_lt Y.first.isLt
    have inverse : M.HasRankInverseV13 :=
      Subdivision.nativePromotion_hasRankInverseV13 D Y.after arity cut interior.1 interior.2
    let N := E.graph.moveTransport.transV10 M
    refine ⟨⟨N,E.old,E.first,E.second,?_⟩,E.graph.moveTransport.hasRankInverse_transV13 M
      E.graph.hasRankInverseV13 inverse⟩
    intro i j
    exact (E.meetsV12 i j).trans
      (Subdivision.nativePromotion_pairMeetV6 Y.after cut interior.1 interior.2 (E.graph.spin i) (E.graph.spin j)).symm

def ReservedInvertibleConnectedTransportV13.transV13 {D : Trial} {strict : Bool}
    {A B C : ConnectedAppends D 4}
    (R : ReservedInvertibleConnectedTransportV13 D strict A B)
    (S : ReservedInvertibleConnectedTransportV13 D strict B C) :
    ReservedInvertibleConnectedTransportV13 D strict A C where
  first := R.first.transV10 S.first
  firstInverse := R.first.hasRankInverse_transV13 S.first R.firstInverse S.firstInverse
  second := by
    apply ReservedWithinMoveAEV6.of_and R.second (R.first.ae_pull S.second)
    intro u ra rb
    obtain ⟨M,mi,hM⟩ := ra
    obtain ⟨N,ni,hN⟩ := rb
    rw [ReservedMoveTransportV6.trans_moveV12]
    refine ⟨M.transV10 N,M.hasRankInverse_transV13 N mi ni,?_⟩
    apply ReservedWithinMoveAEV6.of_and hM (M.ae_pull hN)
    intro v p q
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact ⟨p.some.transV12 q.some⟩

theorem reservedInvertibleStrictTransport_of_samePaddingV13 {D : Trial} {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (A B : protectedAppendsChoice D p q)
    (S : ReservedProtectedStrictShapeV10 A.val.base p q)
    (T : ReservedProtectedStrictShapeV10 B.val.base p q)
    (same : ∀ j, S.reduced.bare j ↔ T.reduced.bare j) :
    Nonempty (ReservedInvertibleConnectedTransportV13 D true A.val B.val) := by
  obtain ⟨R,names,_,_,_⟩ := S.reduced.related T.reduced hq hqp hp same
  exact ⟨reservedInvertibleConnectedTransport_of_canonicalV13 A.val B.val R names true
    (reservedProtectedConnectedTestLawsV11 A B R names true (fun _ => hqp) 6)⟩

end SKUpper
