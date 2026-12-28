module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Assemblies.III.ActiveRowMixedCornerAssembly
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
public import SKUpper.Assemblies.III.PairedProtectedRestTransportV5
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import SKUpper.Marked.GenealogySourceLeaves
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import SKUpper.Marked.GenealogyRanks
import SKUpper.Marked.ComparisonJetMass
import all SKUpper.Joint.ContractedMeets
import SKUpper.Marked.GenealogyAttach
import SKUpper.Marked.SubdivisionSchedule
import SKUpper.Marked.GenealogySourceAssembly
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.Marked.GenealogyAppendPoints
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.Marked.GenealogyRankMarks
import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import Batteries.Tactic.OpenPrivate
import SKUpper.Statements.VI.ReservedExteriorAnalyticV4
import all SKUpper.Statements.VI.ReservedClassChoiceSpanV6
import all SKUpper.Marked.SubdivisionSkeleton
import all SKUpper.Marked.SubdivisionAddresses
import all SKUpper.Assemblies.VI.ReservedUnaryRankTransportV6
import all SKUpper.Assemblies.VI.ReservedRankedSourceTransportV6
import all SKUpper.Assemblies.VI.ReservedClassChoiceTransportV6
import all SKUpper.Assemblies.VI.ReservedSkeletonRankRelabelV7
import all SKUpper.Assemblies.VI.ReservedInvertibleRankTransportV13
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import all SKUpper.Assemblies.VI.ReservedAppendLocatedParentsV8
import all SKUpper.Assemblies.VI.ReservedAppendReducedUniquenessV8
import all SKUpper.Assemblies.VI.ReservedAppendOldPairRelabelV8
import all SKUpper.Assemblies.VI.ReservedAppendOldFreshRelabelV8
import all SKUpper.Assemblies.VI.ReservedAppendCandidateCoverV9
import all SKUpper.Assemblies.VI.ReservedAppendTwoFreshLabelsV9
import all SKUpper.Assemblies.VI.ReservedAppendTwoOnOldRelabelV9
import all SKUpper.Assemblies.VI.ReservedAppendFutureRelabelV9
import all SKUpper.Assemblies.VI.ReservedCanonicalMoveRelabelV9
import all SKUpper.Assemblies.VI.ReservedCanonicalSummandRelabelV9
import all SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
import all SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Marked.SubdivisionMeets
import all SKUpper.Marked.SubdivisionPromotion
import all SKUpper.Marked.SubdivisionPaths
import all SKUpper.Marked.SubdivisionOrigins
import all SKUpper.Marked.SubdivisionSegments
import all SKUpper.Marked.SubdivisionPathOrder
import all SKUpper.Marked.SubdivisionPointLocations
import all SKUpper.Marked.SubdivisionZeroCluster
import all SKUpper.Marked.SubdivisionTerminals
import all SKUpper.Marked.SubdivisionPathEdges
import all SKUpper.Marked.SubdivisionContraction
import all SKUpper.Marked.NativePromotion
import all SKUpper.Assemblies.VI.ReservedNativeClassPromotionV6
import all SKUpper.Marked.FutureStem
import all SKUpper.Assemblies.VI.ReservedProtectedTiedSkeletonV8
import all SKUpper.Assemblies.VI.ReservedUnaryRankAddressV12
import all SKUpper.Assemblies.VI.ReservedCanonicalAttachmentSitesV12
import all SKUpper.Assemblies.VI.ReservedCanonicalPaddingReceiverV12
import all SKUpper.Assemblies.VI.ReservedProtectedStrictShapeV10
import all SKUpper.Assemblies.VI.ReservedProtectedStrictReducedV10
import all SKUpper.Assemblies.VI.ReservedProtectedStrictRelabelV10
import all SKUpper.Assemblies.VI.ReservedProtectedStrictReferenceV10
import all SKUpper.Statements.VI.ReservedSinglePaddingAppendRelabelV12
import all SKUpper.Assemblies.VI.ReservedConnectedTransportCompositionV12
import all SKUpper.Assemblies.VI.ReservedSinglePaddingAppendNextV12
import all SKUpper.Assemblies.VI.ReservedPaddingRankInverseV13
import all SKUpper.Assemblies.VI.ReservedSubdivisionPointInverseV13
import all SKUpper.Assemblies.VI.ReservedPaddedBaseEmbeddingV13
import all SKUpper.Assemblies.VI.ReservedUnaryAppendReceiverV13
import all SKUpper.Assemblies.VI.ReservedSubdivisionRelabelV12
import all SKUpper.Assemblies.VI.ReservedSinglePaddingOldPairV12
import all SKUpper.Assemblies.VI.ReservedOldFreshSiteRelabelV13
import all SKUpper.Assemblies.VI.ReservedFutureSiteRelabelV13
import all SKUpper.Assemblies.VI.ReservedSinglePaddingFreshRelabelV13
import all SKUpper.Assemblies.VI.ReservedPaddingAppendMatchV14
import all SKUpper.Assemblies.VI.ReservedConnectedPaddingGeometryV14
import all SKUpper.Assemblies.VI.ReservedConnectedPaddingMarkedV15

@[expose] public section

noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper

open private response_scalar_clock from SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3

private theorem packetTerminalIntegral_relabel {m k l : ℕ} (row : CascadeRow m)
    (hrow : AdmissibleRow row) (G : OriginalTree k) (J : OriginalTree l) (e : Fin k ≃ Fin l)
    (hmeet : ∀ i j, pairMeet G (i, j) = pairMeet J (e i, e j))
    (P : (Fin k → Configuration m) → ℝ) (Q : (Fin l → Configuration m) → ℝ)
    (hpay : ∀ σ, P (σ ∘ e) = Q σ) :
    (∫ z, P (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2)
      ∂rawLaw row G.level G.tree) =
    ∫ z, Q (fun i => spinAt (E := VectorBrownianSample m) (J.labels i) z.2)
      ∂rawLaw row J.level J.tree := by
  let J' : OriginalTree k :=
    ⟨J.depth, J.tree, J.level, J.schedule, e.trans J.labels⟩
  let read (T : OriginalTree k) (z : Marked.RawSample m T.tree) :
      Fin k → Configuration m := fun i => spinAt (T.labels i) z.2
  have hread (T : OriginalTree k) : Measurable (read T) :=
    Measurable.of_eval fun i =>
      (measurable_observationLeafSpin T.tree (T.labels i)).comp measurable_snd
  have laws : (rawLaw row G.level G.tree).map (read G) =
      (rawLaw row J'.level J'.tree).map (read J') :=
    Marked.rawSpinLaw_eq_of_sameMeetsV3 row hrow G J' hmeet
  have hP : Measurable P := measurable_of_finite P
  calc
    _ = ∫ σ, P σ ∂(rawLaw row G.level G.tree).map (read G) :=
      (integral_map (hread G).aemeasurable hP.aestronglyMeasurable).symm
    _ = ∫ σ, P σ ∂(rawLaw row J'.level J'.tree).map (read J') := by rw [laws]
    _ = ∫ z, P (read J' z) ∂rawLaw row J'.level J'.tree :=
      integral_map (hread J').aemeasurable hP.aestronglyMeasurable
    _ = _ :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => hpay (fun i => spinAt (J.labels i) z.2))

private def packetRestTerm (D : Trial) {H : HistoryTree 4} (q : Level) (x : ℝ)
    (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
    (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
    (appendRestMoment X false) x

private theorem packetScalarCumulant_relabel
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {H J : HistoryTree 4}
    {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedConnectedSummandGeometryV14 X Y) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  have variance := Marked.trialVarianceTransportV4
  obtain ⟨hm, hzero, hone, hfloor⟩ := response_scalar_clock variance domain
  let row := responseScalarRow D
  have hs : 0 ≤ scalarSpeed D :=
    add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (Marked.incidentVariance_nonneg D)
  have hrow : AdmissibleRow row := by
    refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, hfloor, fun _ => le_rfl, ?_⟩
    intro i
    change scalarSpeed D * ((0 : Level) : ℝ) = 0 ∧
      Monotone (fun q : Level => scalarSpeed D * (q : ℝ)) ∧ _
    have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    exact ⟨by simp, fun _ _ h => mul_le_mul_of_nonneg_left h hs,
      ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hlin⟩⟩
  let retime {k : ℕ} (G : OriginalTree k) : OriginalTree k :=
    { G with level := varianceMap D ∘ G.level
             schedule := ⟨hm.comp_antitone G.schedule.1,
               by simp only [Function.comp_apply, G.schedule.2.1, hone],
               by simp only [Function.comp_apply, G.schedule.2.2, hzero]⟩ }
  have pairs (b : Fin 3) :
      (R.spin (X.pair 0 1 b).1, R.spin (X.pair 0 1 b).2) = Y.pair 0 1 b := by
    fin_cases b
    · exact Prod.ext (R.original 0) (R.original 1)
    · exact R.first
    · exact R.second
  have moment (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarPairMoment D Y 0 1 B := by
    let P (σ : Fin X.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (X.pair 0 1 b).1 0) * Paper.spinSign (σ (X.pair 0 1 b).2 0)
    let Q (σ : Fin Y.arity → Configuration 1) :=
      ∏ b ∈ B, Paper.spinSign (σ (Y.pair 0 1 b).1 0) * Paper.spinSign (σ (Y.pair 0 1 b).2 0)
    refine packetTerminalIntegral_relabel row hrow
      (retime X.history.original) (retime Y.history.original) R.spin
      (fun i j => congrArg (varianceMap D) (R.meets i j)) P Q ?_
    intro σ
    apply Finset.prod_congr rfl
    intro b _
    have left : R.spin (X.pair 0 1 b).1 = (Y.pair 0 1 b).1 := congrArg Prod.fst (pairs b)
    have right : R.spin (X.pair 0 1 b).2 = (Y.pair 0 1 b).2 := congrArg Prod.snd (pairs b)
    simp only [Function.comp_apply, left, right]
  simp only [scalarSourceCumulant, moment]

private theorem packetRestTerm_relabel
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (q : Level) (x : ℝ) {H J : HistoryTree 4}
    {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedConnectedSummandGeometryV14 X Y) :
    packetRestTerm D q x X = packetRestTerm D q x Y := by
  have hrow := (Marked.physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceFace 0 x)
  let F (σ : Fin X.arity → SourceSpin D) :=
    rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))
  let F' (σ : Fin Y.arity → SourceSpin D) :=
    rawProtectedTest D q false (σ (Y.original 2)) (σ (Y.original 3))
  have hF (σ : Fin Y.arity → SourceSpin D) : F (σ ∘ R.spin) = F' σ := by
    simp only [F, F', Function.comp_apply, R.original]
  have hfirst := R.meets X.first.1 X.first.2
  have hsecond := R.meets X.second.1 X.second.2
  rw [R.first] at hfirst
  rw [R.second] at hsecond
  have ha : R.spin X.first.1 = Y.first.1 := congrArg Prod.fst R.first
  have hb : R.spin X.first.2 = Y.first.2 := congrArg Prod.snd R.first
  have hc : R.spin X.second.1 = Y.second.1 := congrArg Prod.fst R.second
  have hd : R.spin X.second.2 = Y.second.2 := congrArg Prod.snd R.second
  have hM (σ : Fin Y.arity → SourceSpin D) :
      appendRestMoment X false (σ ∘ R.spin) = appendRestMoment Y false σ := by
    change restoredDefect D false (pairMeet X.history.original X.first)
        (σ (R.spin X.first.1)) (σ (R.spin X.first.2)) *
      restoredDefect D false (pairMeet X.history.original X.second)
        (σ (R.spin X.second.1)) (σ (R.spin X.second.2)) = _
    rw [hfirst, hsecond, ha, hb, hc, hd]
    rfl
  have moment (P : SourceTest D X.arity) (Q : SourceTest D Y.arity)
      (hP : ∀ σ, P (σ ∘ R.spin) = Q σ) :
      originalTestValue D (sourceFace 0 x) X.history.original P =
        originalTestValue D (sourceFace 0 x) Y.history.original Q :=
    packetTerminalIntegral_relabel _ hrow X.history.original Y.history.original R.spin R.meets P Q hP
  change scalarSourceCumulant D X 0 1 *
      restCovarianceAt X.history F (appendRestMoment X false) x =
    scalarSourceCumulant D Y 0 1 *
      restCovarianceAt Y.history F' (appendRestMoment Y false) x
  rw [packetScalarCumulant_relabel domain R]
  unfold restCovarianceAt
  rw [moment F F' hF, moment _ _ hM,
    moment (fun σ => F σ * appendRestMoment X false σ)
      (fun σ => F' σ * appendRestMoment Y false σ) (fun σ => by
        rw [hF, hM])]

private theorem packetRestQuadratic_eq_of_rankTransport {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {A B : ConnectedAppends D 4} (q : Level) (x : ℝ)
    (first : ReservedMoveTransportV6 D A.base B.base)
    (firstInverse : first.HasRankInverseV13)
    (second : ReservedWithinMoveAEV6 D A.base (fun u =>
      ∃ next : ReservedMoveTransportV6 D (u.apply A.first).after ((first.move u).apply B.first).after,
        next.HasRankInverseV13 ∧
          ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
            Nonempty (ReservedConnectedSummandGeometryV14 (A.summand u v)
              (B.summand (first.move u) (next.move v)))))) :
    protectedPacketRestQuadraticV5 D q A x = protectedPacketRestQuadraticV5 D q B x := by
  unfold protectedPacketRestQuadraticV5 connectedQuadraticWith
  apply congrArg (sourcePrefactor D true * ·)
  unfold ConnectedAppends.integral
  apply first.within_eq_of_inverse_congrV13 firstInverse
  apply second.mono
  intro u receipt
  obtain ⟨next, inverse, same⟩ := receipt
  apply next.within_eq_of_inverse_congrV13 inverse
  exact same.mono fun v ⟨names⟩ => packetRestTerm_relabel domain q x names

private theorem packetRestQuadratic_eq_of_relabel {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A B : ConnectedAppends D 4) (q : Level) (x : ℝ)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (names : ∀ i, R.spin i = i) :
    protectedPacketRestQuadraticV5 D q A x = protectedPacketRestQuadraticV5 D q B x := by
  apply packetRestQuadratic_eq_of_rankTransport domain q x R.moveTransport R.hasRankInverseV13
  apply (reservedWithinMove_ae_legalV9 D A.base (by decide)).mono
  intro u hu
  let U := reservedCanonicalFirstRelabelV9 A B R u hu
  refine ⟨U.geometry.moveTransport, U.geometry.hasRankInverseV13, ?_⟩
  have positive : 0 < (u.apply A.first).arity := Nat.zero_lt_of_lt ((u.apply A.first).first).isLt
  apply (reservedWithinMove_ae_legalV9 D (u.apply A.first).after positive).mono
  intro v hv
  let V := reservedCanonicalSecondRelabelV9 A B R u hu v hv
  obtain ⟨old, first, second, meets⟩ := reservedCanonicalSummand_namesAndMeetsV9 A B R names u hu v hv
  exact ⟨⟨V.geometry.spin, old, first, second, meets⟩⟩

private theorem packetRestQuadratic_eq_of_padding {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (A B : ConnectedAppends D 4) (q : Level) (x : ℝ)
    (a : TreeAddress B.base.vertices)
    (lo : B.base.skeleton.level (B.base.skeleton.parent a.1) < a.2)
    (hi : a.2 < B.base.skeleton.level a.1)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton (Subdivision.nativePromotion B.base a lo hi).after.skeleton)
    (names : ∀ i, R.spin i = i) :
    protectedPacketRestQuadraticV5 D q A x = protectedPacketRestQuadraticV5 D q B x := by
  let G := reservedConnectedPaddingGeometryV14 A B a lo hi R names
  let dropPad := Subdivision.nativePromotion_moveTransportV6 D B.base a lo hi
  have inverse : G.first.HasRankInverseV13 :=
    R.moveTransport.hasRankInverse_transV13 dropPad R.hasRankInverseV13
      (Subdivision.nativePromotion_hasRankInverseV13 D B.base (by decide) a lo hi)
  apply packetRestQuadratic_eq_of_rankTransport domain q x G.first inverse
  apply G.second.mono
  intro u ⟨M, hM⟩
  refine ⟨(M.nextV14 D).moves, M.hasRankInverseV15, ?_⟩
  exact hM.mono fun v ⟨N⟩ => ⟨G.summandV14 u M v N⟩

private theorem packetRestQuadratic_strictReference {D : Trial}
    {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (A : protectedAppendsChoice D p q) (x : ℝ) :
    protectedPacketRestQuadraticV5 D q A.val x =
      protectedPacketRestQuadraticV5 D q
        (Marked.connectedAppendsOfRealized (reservedProtectedStrictBaseV10 hq hqp hp)
          (by decide) source realized) x := by
  classical
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp A.val.base
    A.property.1 A.property.2.1 A.property.2.2.1
  let initial := ReservedStrictReferenceV10.initial D hq hqp hp
  let appends (R : ReservedStrictReferenceV10 D hq hqp hp) :=
    Marked.connectedAppendsOfRealized R.history (by decide) source realized
  let value (R : ReservedStrictReferenceV10 D hq hqp hp) :=
    protectedPacketRestQuadraticV5 D q (appends R) x
  have pad (R : ReservedStrictReferenceV10 D hq hqp hp) (j : Fin 2) (bare : R.graph.bare j) :
      value (R.pad j bare) = value R := by
    let a : TreeAddress R.history.vertices :=
      (R.history.skeleton.terminal (protectedStrictRightSpinV10 j), p)
    let lo := R.graph.pad_lower j bare hqp
    let hi := R.graph.pad_upper j hp
    let T := (Subdivision.nativePromotion R.history a lo hi).after.skeleton
    let same : ReservedSkeletonRelabelV7 T T :=
      ⟨Equiv.refl _, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact packetRestQuadratic_eq_of_padding domain (appends (R.pad j bare)) (appends R)
      q x a lo hi same (fun _ => rfl)
  have bareInitial (j : Fin 2) : initial.graph.bare j := rfl
  let left := if bare : S.reduced.bare 0 then initial else initial.pad 0 (bareInitial 0)
  have leftValue : value left = value initial := by
    by_cases bare : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left bare]
    · rw [show left = initial.pad 0 (bareInitial 0) from dite_eq_right bare]
      exact pad initial 0 (bareInitial 0)
  have sameLeft : S.reduced.bare 0 ↔ left.graph.bare 0 := by
    by_cases bare : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left bare]
      exact ⟨fun _ => bareInitial 0, fun _ => bare⟩
    · rw [show left = initial.pad 0 (bareInitial 0) from dite_eq_right bare,
        initial.pad_bare_iff 0 0 (bareInitial 0)]
      simp [bare]
  have bareRight : left.graph.bare 1 := by
    by_cases bare : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left bare]
      exact bareInitial 1
    · rw [show left = initial.pad 0 (bareInitial 0) from dite_eq_right bare,
        initial.pad_bare_iff 0 1 (bareInitial 0)]
      exact ⟨by decide, bareInitial 1⟩
  let both := if bare : S.reduced.bare 1 then left else left.pad 1 bareRight
  have bothValue : value both = value left := by
    by_cases bare : S.reduced.bare 1
    · rw [show both = left from dite_eq_left bare]
    · rw [show both = left.pad 1 bareRight from dite_eq_right bare]
      exact pad left 1 bareRight
  have sameSides (j : Fin 2) : S.reduced.bare j ↔ both.graph.bare j := by
    by_cases bare : S.reduced.bare 1
    · rw [show both = left from dite_eq_left bare]
      fin_cases j
      · exact sameLeft
      · exact ⟨fun _ => bareRight, fun _ => bare⟩
    · rw [show both = left.pad 1 bareRight from dite_eq_right bare, left.pad_bare_iff 1 j bareRight]
      fin_cases j
      · exact ⟨fun h => ⟨by decide, sameLeft.mp h⟩, fun h => sameLeft.mpr h.2⟩
      · simp [bare]
  obtain ⟨R, names, _, _, _⟩ := S.reduced.related both.graph hq hqp hp sameSides
  exact (packetRestQuadratic_eq_of_relabel domain A.val (appends both) q x R names).trans
    (bothValue.trans leftValue)

private theorem protectedPacketRestQuadratic_choice_eq
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    {p q : Level} (originals : orderedOriginals D p q)
    (A B : protectedAppendsChoice D p q) (x : ℝ) :
    protectedPacketRestQuadraticV5 D q A.val x = protectedPacketRestQuadraticV5 D q B.val x := by
  have hq : 0 < q := originals.2.1.1.1
  have hp : p < 1 := originals.1.1.2
  rcases originals.2.2.eq_or_lt with rfl | hlt
  · obtain ⟨R, names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq hp A B
    exact packetRestQuadratic_eq_of_relabel domain A.val B.val q x R names
  · exact (packetRestQuadratic_strictReference domain source realized hq hlt hp A x).trans
      (packetRestQuadratic_strictReference domain source realized hq hlt hp B x).symm

end SKUpper

public theorem SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.main :
    SKUpper.CompensatedSourceRepeatedSourceJetStatement →
    SKUpper.ActiveConnectedQuadraticCornerStatement →
    SKUpper.ActiveCoefficientSmoothnessStatement →
    SKUpper.ActiveQuadraticRestorationDerivativeStatement →
    SKUpper.RawNormalizationStatement →
    SKUpper.PairedProtectedRestEndpointV6Statement := by
  intro _ _ _ _ _ D K tag domain p q originals source realized A _
  have available : Nonempty (SKUpper.protectedAppendsChoice D p q) := ⟨A⟩
  rw [SKUpper.activeQuadratic, dite_eq_left available]
  exact SKUpper.protectedPacketRestQuadratic_choice_eq domain source realized originals A
    (Classical.choice available) 1

end
