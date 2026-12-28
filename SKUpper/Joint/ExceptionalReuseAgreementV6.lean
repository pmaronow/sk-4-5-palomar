module
public import SKUpper.Joint.DistinctCreationLegacyAgreementV5
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import all SKUpper.MarkedAdapters.PhysicalReuseTransportV2
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.Assemblies.VI.ReservedProtectedInitialMarkMatchV11

@[expose] public section
noncomputable section

open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open SKUpper.Marked
open scoped Classical

namespace SKUpper

private theorem repeatedCreation_code (strict : Bool) (O Q : TestedOrigin) :
    repeatedCreation (reservedOriginCodeV11 strict O) (reservedOriginCodeV11 strict Q) =
      repeatedCreation O Q := by
  cases strict <;> cases O <;> cases Q <;> rfl

private theorem creationRanks_mapNames {m n k l : ℕ} (e : Fin k ≃ Fin l)
    (f : AddressChoice m → AddressChoice n)
    (ranks : ∀ a, choiceRanks (f a) = choiceRanks a) (u : WithinMove m k) :
    (u.mapNamesV6 e f).creationRanks = u.creationRanks := by
  cases u <;> simp [WithinMove.mapNamesV6, WithinMove.creationRanks, ranks]

private theorem rankEquiv_choiceRanks {m n k l : ℕ} {H : MarkedSkeleton m k} {J : MarkedSkeleton n l}
    (R : ReservedSkeletonRelabelV7 H J) (a : AddressChoice m) :
    choiceRanks (R.rankEquiv a) = choiceRanks a := by
  cases a <;> rfl

private theorem dropRankChoice_choiceRanks {m : ℕ} (i : Fin (m + 1)) (a : AddressChoice (m + 1)) :
    choiceRanks (Subdivision.dropRankChoiceV6 i a) = choiceRanks a := by
  cases a <;> rfl

private theorem spinIntegral_eq_of_namedMeets (D : Trial) {m n : ℕ}
    (G : OriginalTree m) (J : OriginalTree n) (hm : 0 < m) (e : Fin m ≃ Fin n)
    (meets : ∀ i j, pairMeet G (i,j) = pairMeet J (e i,e j))
    (testG : (Fin m → Configuration D.N) → ℝ)
    (testJ : (Fin n → Configuration D.N) → ℝ)
    (read : ∀ σ, testJ (σ ∘ e.symm) = testG σ) :
    (∫ σ, testG σ ∂nativeSpinLaw (physicalRow D) G) =
      ∫ σ, testJ σ ∂nativeSpinLaw (physicalRow D) J := by
  let K : OriginalTree m := { J with labels := e.trans J.labels }
  have law : nativeSpinLaw (physicalRow D) G = nativeSpinLaw (physicalRow D) K :=
    matchLabelledAncestorLevelsV3 D.N m (physicalRow D) (physicalSourceRow_admissible D) hm G K meets
  have hG : Measurable testG := measurable_of_finite _
  have hJ : Measurable testJ := measurable_of_finite _
  rw [law]
  unfold nativeSpinLaw
  rw [integral_map (measurable_spinRead _ K).aemeasurable hG.aestronglyMeasurable,
    integral_map (measurable_spinRead _ J).aemeasurable hJ.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← read]
  have named : spinRead D.N K y ∘ e.symm = spinRead D.N J y := by
    funext i
    change spinAt (J.labels (e (e.symm i))) y.2 = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [named]

private theorem rawReuseMoment_eq_of_relabel {D : Trial} {strict : Bool} {c : Fin 13}
    {A B : ConnectedAppends D 4} (q : Level)
    {u : A.FirstChoice} {v : A.SecondChoice u} {u' : B.FirstChoice} {v' : B.SecondChoice u'}
    (R : ReservedClassTermRelabelV6 D strict c (A.summand u v) (B.summand u' v')) :
    rawReuseMoment D q A u v = rawReuseMoment D q B u' v' := by
  rw [rawReuseMoment_eq_nativeSpinIntegral D q, rawReuseMoment_eq_nativeSpinIntegral D q]
  exact spinIntegral_eq_of_namedMeets D _ _ (Nat.zero_lt_of_lt ((A.summand u v).original 0).isLt)
    R.spin R.meets _ _ (by
      intro σ
      have f := R.meets (A.summand u v).first.1 (A.summand u v).first.2
      have s := R.meets (A.summand u v).second.1 (A.summand u v).second.2
      rw [R.first] at f
      rw [R.second] at s
      simp only [reuseSpinTest, protectedValue, physicalRawPair, Function.comp_apply,
        ← R.original, ← congrArg Prod.fst R.first, ← congrArg Prod.snd R.first,
        ← congrArg Prod.fst R.second, ← congrArg Prod.snd R.second, Equiv.symm_apply_apply]
      rw [← f, ← s])

private theorem collapsedReuseMoment_eq_of_relabel {D : Trial} {strict : Bool} {c : Fin 13}
    {A B : ConnectedAppends D 4} (p q : Level) (hp : p < 1)
    {u : A.FirstChoice} {v : A.SecondChoice u} {u' : B.FirstChoice} {v' : B.SecondChoice u'}
    (R : ReservedClassTermRelabelV6 D strict c (A.summand u v) (B.summand u' v')) :
    collapsedReuseMoment D p q A u v = collapsedReuseMoment D p q B u' v' := by
  rw [collapsedReuseMoment_eq_nativeSpinIntegral D p q hp, collapsedReuseMoment_eq_nativeSpinIntegral D p q hp]
  exact spinIntegral_eq_of_namedMeets D
    (retimedOriginalV2 p q hp (A.summand u v).history.original)
    (retimedOriginalV2 p q hp (B.summand u' v').history.original)
    (Nat.zero_lt_of_lt ((A.summand u v).original 0).isLt)
    R.spin (fun i j => congrArg (retimeExterior p q) (R.meets i j)) _ _ (by
      intro σ
      have f := R.meets (A.summand u v).first.1 (A.summand u v).first.2
      have s := R.meets (A.summand u v).second.1 (A.summand u v).second.2
      rw [R.first] at f
      rw [R.second] at s
      simp only [collapsedSpinTest, protectedValue, Function.comp_apply,
        ← R.original, ← congrArg Prod.fst R.first, ← congrArg Prod.snd R.first,
        ← congrArg Prod.fst R.second, ← congrArg Prod.snd R.second, Equiv.symm_apply_apply]
      rw [← f, ← s])

private theorem scalarSourceCumulant_eq_of_trial {D : Trial}
    {strict : Bool} {c : Fin 13} {H J : HistoryTree 4}
    {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedClassTermRelabelV6 D strict c X Y)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  have clock := Marked.trialVarianceTransportV4 D K tag domain
  have matchLaw := Marked.matchLabelledAncestorLevelsV3
  cases tag
  · exact R.scalar_eq_identityV14 clock matchLaw
  · exact R.scalar_eq clock.1 (responseScalarRow_admissibleV4 D clock.1 clock.2) matchLaw
  · exact R.scalar_eq clock.1 (responseScalarRow_admissibleV4 D clock.1 clock.2) matchLaw

private def repeatedMask {H : HistoryTree 4} (X : ConnectedSummand H) : Bool :=
  repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)

private theorem repeatedMask_eq_of_codes {strict : Bool} {H J : HistoryTree 4}
    {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (first : reservedOriginCodeV11 strict (X.history.testedOrigin X.first) =
      reservedOriginCodeV11 strict (Y.history.testedOrigin Y.first))
    (second : reservedOriginCodeV11 strict (X.history.testedOrigin X.second) =
      reservedOriginCodeV11 strict (Y.history.testedOrigin Y.second)) :
    repeatedMask X = repeatedMask Y := by
  unfold repeatedMask
  rw [← repeatedCreation_code strict (X.history.testedOrigin X.first)
    (X.history.testedOrigin X.second), first, second, repeatedCreation_code]

private def KeepsFreeRanks {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (M : ReservedMoveTransportV6 D H J) : Prop :=
  ∀ a, choiceRanks (M.rank a) = choiceRanks a

private theorem KeepsFreeRanks.move {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {M : ReservedMoveTransportV6 D H J} (h : KeepsFreeRanks M) (u : WithinMove H.vertices k) :
    (M.move u).creationRanks = u.creationRanks :=
  creationRanks_mapNames M.name M.rank h u

private theorem KeepsFreeRanks.trans {D : Trial} {k l m : ℕ}
    {H : HistoryTree k} {I : HistoryTree l} {J : HistoryTree m}
    {M : ReservedMoveTransportV6 D H I} {N : ReservedMoveTransportV6 D I J}
    (hM : KeepsFreeRanks M) (hN : KeepsFreeRanks N) : KeepsFreeRanks (M.transV10 N) :=
  fun a => (hN (M.rank a)).trans (hM a)

private structure ReuseTransport (D : Trial) (strict : Bool) (A B : ConnectedAppends D 4) where
  first : ReservedMoveTransportV6 D A.base B.base
  firstInverse : first.HasRankInverseV13
  firstRanks : KeepsFreeRanks first
  second : ReservedWithinMoveAEV6 D A.base (fun u =>
    ∃ next : ReservedMoveTransportV6 D (u.apply A.first).after ((first.move u).apply B.first).after,
      next.HasRankInverseV13 ∧ KeepsFreeRanks next ∧
        ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
          Nonempty (ReservedClassTermRelabelV6 D strict 11 (A.summand u v)
            (B.summand (first.move u) (next.move v))) ∧
          repeatedMask (A.summand u v) = repeatedMask (B.summand (first.move u) (next.move v))))

namespace ReuseTransport

variable {D : Trial} {strict : Bool} {A B C : ConnectedAppends D 4}

private def trans (R : ReuseTransport D strict A B) (S : ReuseTransport D strict B C) :
    ReuseTransport D strict A C where
  first := R.first.transV10 S.first
  firstInverse := R.first.hasRankInverse_transV13 S.first R.firstInverse S.firstInverse
  firstRanks := R.firstRanks.trans S.firstRanks
  second := by
    apply ReservedWithinMoveAEV6.of_and R.second (R.first.ae_pull S.second)
    intro u ra rb
    obtain ⟨M,mi,mw,hM⟩ := ra
    obtain ⟨N,ni,nw,hN⟩ := rb
    rw [ReservedMoveTransportV6.trans_moveV12]
    refine ⟨M.transV10 N,M.hasRankInverse_transV13 N mi ni,mw.trans nw,?_⟩
    apply ReservedWithinMoveAEV6.of_and hM (M.ae_pull hN)
    intro v p q
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact ⟨⟨p.1.some.transV12 q.1.some⟩,p.2.trans q.2⟩

private theorem integral_eq (R : ReuseTransport D strict A B)
    {F : (u : A.FirstChoice) → A.SecondChoice u → ℝ}
    {G : (u : B.FirstChoice) → B.SecondChoice u → ℝ}
    (same : ∀ {u : A.FirstChoice} {v : A.SecondChoice u}
      {u' : B.FirstChoice} {v' : B.SecondChoice u'},
      u'.creationRanks = u.creationRanks → v'.creationRanks = v.creationRanks →
      ReservedClassTermRelabelV6 D strict 11 (A.summand u v) (B.summand u' v') →
      repeatedMask (A.summand u v) = repeatedMask (B.summand u' v') → F u v = G u' v') :
    A.integral F = B.integral G := by
  apply R.first.within_eq_of_inverse_congrV13 R.firstInverse
  apply R.second.mono
  intro u receipt
  obtain ⟨next,inverse,ranks,law⟩ := receipt
  apply next.within_eq_of_inverse_congrV13 inverse
  exact law.mono fun v ⟨⟨r⟩,repeated⟩ => same (R.firstRanks.move u) (ranks.move v) r repeated

private theorem rawReuseValue_eq (R : ReuseTransport D strict A B)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag)
    (select : List ℝ → List ℝ → Prop)
    {payA : (u : A.FirstChoice) → A.SecondChoice u → ℝ}
    {payB : (u : B.FirstChoice) → B.SecondChoice u → ℝ}
    (pay : ∀ {u : A.FirstChoice} {v : A.SecondChoice u}
      {u' : B.FirstChoice} {v' : B.SecondChoice u'},
      ReservedClassTermRelabelV6 D strict 11 (A.summand u v) (B.summand u' v') →
      payA u v = payB u' v') :
    rawReuseValue D A (fun u v => select u.creationRanks v.creationRanks) payA =
      rawReuseValue D B (fun u v => select u.creationRanks v.creationRanks) payB := by
  apply congrArg (sourcePrefactor D true * ·)
  apply R.integral_eq
  intro u v u' v' hu hv r hm
  change (if repeatedMask (A.summand u v) ∧ select u.creationRanks v.creationRanks then
    scalarSourceCumulant D (A.summand u v) 0 1 * payA u v else 0) =
    (if repeatedMask (B.summand u' v') ∧ select u'.creationRanks v'.creationRanks then
      scalarSourceCumulant D (B.summand u' v') 0 1 * payB u' v' else 0)
  rw [hu,hv,hm,scalarSourceCumulant_eq_of_trial r domain,pay r]

private theorem firstCrossing_eq (R : ReuseTransport D strict A B)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) (p q : Level) :
    firstCrossingReuseWith D p q A = firstCrossingReuseWith D p q B :=
  R.rawReuseValue_eq domain (fun u _ => isCrossing D p q u) (rawReuseMoment_eq_of_relabel q)

private theorem secondCrossing_eq (R : ReuseTransport D strict A B)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) (p q : Level) :
    secondCrossingReuseWith D p q A = secondCrossingReuseWith D p q B :=
  R.rawReuseValue_eq domain (fun u v => ¬ isCrossing D p q u ∧ isCrossing D p q v)
    (rawReuseMoment_eq_of_relabel q)

private theorem offStripRaw_eq (R : ReuseTransport D strict A B)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) (p q : Level) :
    offStripReuseWith D p q A (rawReuseMoment D q A) =
      offStripReuseWith D p q B (rawReuseMoment D q B) :=
  R.rawReuseValue_eq domain (fun u v => ¬ isCrossing D p q u ∧ ¬ isCrossing D p q v)
    (rawReuseMoment_eq_of_relabel q)

private theorem offStripCollapsed_eq (R : ReuseTransport D strict A B)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) {p : Level}
    (q : Level) (hp : p < 1) :
    offStripReuseWith D p q A (collapsedReuseMoment D p q A) =
      offStripReuseWith D p q B (collapsedReuseMoment D p q B) :=
  R.rawReuseValue_eq domain (fun u v => ¬ isCrossing D p q u ∧ ¬ isCrossing D p q v)
    (collapsedReuseMoment_eq_of_relabel p q hp)

private theorem offStripMatched_eq (R : ReuseTransport D strict A B)
    {K : Constants D.β} {tag : TrialClass} (domain : SectionFive D K tag) {p : Level}
    (q : Level) (hp : p < 1) :
    offStripReuseWith D p q A (fun u v => collapsedReuseMoment D p q A u v - rawReuseMoment D q A u v) =
      offStripReuseWith D p q B (fun u v => collapsedReuseMoment D p q B u v - rawReuseMoment D q B u v) :=
  R.rawReuseValue_eq domain (fun u v => ¬ isCrossing D p q u ∧ ¬ isCrossing D p q v)
    (fun r => congrArg₂ (· - ·) (collapsedReuseMoment_eq_of_relabel p q hp r) (rawReuseMoment_eq_of_relabel q r))

end ReuseTransport

private theorem keepsFreeRanks_canonical {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) :
    KeepsFreeRanks (R.moveTransport (D := D)) :=
  rankEquiv_choiceRanks R

private theorem keepsFreeRanks_promotion {D : Trial} {k : ℕ} (H : HistoryTree k)
    (a : TreeAddress H.vertices) (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2)
    (hi : a.2 < H.skeleton.level a.1) :
    KeepsFreeRanks (Subdivision.nativePromotion_moveTransportV6 D H a lo hi) :=
  dropRankChoice_choiceRanks a.1

private theorem keepsFreeRanks_paddingNext {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {names : Fin k ≃ Fin l} {X : AddressedAppend H} {Y : AddressedAppend J}
    (M : ReservedPaddingAppendMatchV14 names X Y) : KeepsFreeRanks (M.nextV14 D).moves := by
  cases M with
  | matched E => exact keepsFreeRanks_canonical E.graph
  | retained cut lo hi E =>
    exact (keepsFreeRanks_canonical E.graph).trans (keepsFreeRanks_promotion Y.after cut lo hi)

private def canonicalReuseTransport {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton)
    (names : ∀ i, R.spin i = i) (strict : Bool)
    (base : ReservedMatchedMarksV11 strict R) (creation : A.base.nextMark = B.base.nextMark) :
    ReuseTransport D strict A B where
  first := R.moveTransport
  firstInverse := R.hasRankInverseV13
  firstRanks := keepsFreeRanks_canonical R
  second := by
    apply (reservedWithinMove_ae_legalV9 D A.base (by decide)).mono
    intro u hu
    let first := reservedCanonicalFirstRelabelV9 A B R u hu
    refine ⟨first.geometry.moveTransport,first.geometry.hasRankInverseV13,
      keepsFreeRanks_canonical first.geometry,?_⟩
    have arity : 0 < (u.apply A.first).arity := Nat.zero_lt_of_lt ((u.apply A.first).keep.spin 0).isLt
    apply (reservedWithinMove_ae_legalV9 D (u.apply A.first).after arity).mono
    intro v hv
    let last := reservedCanonicalSecondRelabelV9 A B R u hu v hv
    let u' := (R.moveTransport (D := D)).move u
    let v' := (first.geometry.moveTransport (D := D)).move v
    let X := A.summand u v
    let Y := B.summand u' v'
    let E : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton := last.geometry
    have named := reservedCanonicalSummand_namesAndMeetsV9 A B R names u hu v hv
    have laws := reservedCanonicalConnectedTestLaws_of_marksV11 A B R names strict 11 base creation u hu v hv
    have initial := reservedCanonicalAppendMarksV11 R A.first B.first A.firstGeometry B.firstGeometry
      strict base creation u hu first
    have final := reservedCanonicalAppendMarksV11 first.geometry (A.second u) (B.second u')
      (A.secondGeometry u) (B.secondGeometry u') strict initial.1 initial.2 v hv last
    have code {i : Fin X.arity × Fin X.arity} {j : Fin Y.arity × Fin Y.arity}
        (eq : (E.spin i.1,E.spin i.2) = j) :
        reservedOriginCodeV11 strict (X.history.testedOrigin i) =
          reservedOriginCodeV11 strict (Y.history.testedOrigin j) :=
      (reservedMatchedMarks_originCodeV15 E strict final.1 i.1 i.2).trans
        (congrArg (fun pair => reservedOriginCodeV11 strict (Y.history.testedOrigin pair)) eq)
    exact ⟨⟨⟨E.spin,named.1,named.2.1,named.2.2.1,named.2.2.2,laws.1,laws.2⟩⟩,
      repeatedMask_eq_of_codes (code named.2.1) (code named.2.2.1)⟩

private def singlePaddingReuseTransport {D : Trial} (A B : ConnectedAppends D 4)
    (a : TreeAddress B.base.vertices)
    (lo : B.base.skeleton.level (B.base.skeleton.parent a.1) < a.2)
    (hi : a.2 < B.base.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 A.base.skeleton (Subdivision.nativePromotion B.base a lo hi).after.skeleton)
    (names : ∀ i, pre.spin i = i) (strict : Bool)
    (prior : ReservedMatchedMarksV11 strict pre) (next : A.base.nextMark = B.base.nextMark) :
    ReuseTransport D strict A B := by
  let G := reservedConnectedPaddingGeometryV14 A B a lo hi pre names
  let dropPad := Subdivision.nativePromotion_moveTransportV6 D B.base a lo hi
  refine ⟨G.first,?_,?_,?_⟩
  · exact pre.moveTransport.hasRankInverse_transV13 dropPad pre.hasRankInverseV13
      (Subdivision.nativePromotion_hasRankInverseV13 D B.base (by decide) a lo hi)
  · exact (keepsFreeRanks_canonical pre).trans (keepsFreeRanks_promotion B.base a lo hi)
  · have hd := reservedSinglePaddingAppendMarkedV15 D A.base B.base (by decide) (by decide)
      a lo hi pre A.first B.first A.firstGeometry B.firstGeometry strict prior next
    apply hd.mono
    intro u ⟨M,marked⟩
    let u' := G.first.move u
    let T := (M.nextV14 D).moves
    refine ⟨T,M.hasRankInverseV15,keepsFreeRanks_paddingNext M,?_⟩
    have hw := M.ae_nextMarkedV15 (A.second u) (B.second u') (A.secondGeometry u) (B.secondGeometry u')
      (Nat.zero_lt_of_lt ((u.apply A.first).first).isLt)
      (Nat.zero_lt_of_lt ((u'.apply B.first).first).isLt) strict marked
    apply hw.mono
    intro v ⟨N,final⟩
    let v' := T.move v
    let X := A.summand u v
    let Y := B.summand u' v'
    let E := G.summandV14 u M v N
    have code (i : Fin X.arity × Fin X.arity) (j : Fin Y.arity × Fin Y.arity)
        (eq : (E.spin i.1,E.spin i.2) = j) :
        reservedOriginCodeV11 strict (X.history.testedOrigin i) =
          reservedOriginCodeV11 strict (Y.history.testedOrigin j) :=
      (N.originCodeV15 (D := D) strict final i.1 i.2).trans
        (congrArg (fun pair => reservedOriginCodeV11 strict (Y.history.testedOrigin pair)) eq)
    have first := code X.first Y.first E.first
    have second := code X.second Y.second E.second
    refine ⟨⟨E.termRelabelV14 (D := D) (c := 11) ?_⟩,repeatedMask_eq_of_codes first second⟩
    intro a b p
    rw [← reservedComponentClass_originCodeV11 strict (X.history.testedOrigin X.first)
      (X.history.testedOrigin X.second) a b p,first,second,reservedComponentClass_originCodeV11]
    rfl

private theorem tiedReuseTransport {D : Trial} {q : Level} (hq : 0 < q) (h1 : q < 1)
    (A B : protectedAppendsChoice D q q) : Nonempty (ReuseTransport D false A.val B.val) := by
  obtain ⟨R,names⟩ := reservedProtectedTiedSkeletonRelabelV8 hq h1 A B
  have sep : false = true → q < q := fun h => (Bool.false_ne_true h).elim
  obtain ⟨marks,creation⟩ := reservedProtectedInitialMarkMatchV11 A B R names false sep
  exact ⟨canonicalReuseTransport A.val B.val R names false marks creation⟩

private structure StrictStageMarks (H : HistoryTree 4) (early late : Fin (H.vertices+1)) : Prop where
  exactMarks : H.marks = [⟨0,none,early⟩,⟨1,none,late⟩] ∨
    H.marks = [⟨1,none,late⟩,⟨0,none,early⟩]
  next : H.nextMark = 2

private theorem StrictStageMarks.find {H : HistoryTree 4} {early late : Fin (H.vertices+1)}
    (M : StrictStageMarks H early late) (distinct : early ≠ late) (i : Fin (H.vertices+1)) :
    reservedMarkFindV11 true H.marks i =
      if early = i then some .earlier else if late = i then some .later else none := by
  rw [twoMarkFindV11 true _ ⟨0,none,early⟩ ⟨1,none,late⟩ M.exactMarks
    (fun e => (distinct e).elim)]
  rfl

private theorem StrictStageMarks.matchRelabel {H J : HistoryTree 4}
    {a b : Fin (H.vertices+1)} {c d : Fin (J.vertices+1)}
    (M : StrictStageMarks H a b) (N : StrictStageMarks J c d)
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (distinct : a ≠ b) (he : R.vertex a = c) (hl : R.vertex b = d) :
    ReservedMatchedMarksV11 true R := by
  have other : c ≠ d := fun e => distinct (R.vertex.injective (he.trans (e.trans hl.symm)))
  intro i
  rw [M.find distinct, N.find other, ← he, ← hl]
  simp only [R.vertex.apply_eq_iff_eq]

private theorem protectedStrict_marksV15 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (S : ReservedProtectedStrictShapeV10 A.val.base p q) :
    StrictStageMarks A.val.base S.early S.late := by
  obtain ⟨a,ha,an,ar,ap⟩ := A.property.2.1
  obtain ⟨b,hb,bn,br,bp⟩ := A.property.2.2.1
  have ea : a = ⟨0,none,S.early⟩ := by
    have hv : a.vertex = S.early := congrArg Prod.fst (ap.symm.trans S.earlyPoint)
    cases a
    simp_all
  have eb : b = ⟨1,none,S.late⟩ := by
    have hv : b.vertex = S.late := congrArg Prod.fst (bp.symm.trans S.latePoint)
    cases b
    simp_all
  refine ⟨?_,A.property.2.2.2⟩
  rw [← ea,← eb]
  apply list_two_namedV11 a b
    (fun e => (by decide : (0 : ℕ) ≠ 1) (an.symm.trans ((congrArg HistoryMark.name e).trans bn)))
    _ _ ha hb A.val.base.marksNodup
  intro x hx
  have h := A.val.base.marksBelow x hx
  rw [A.property.2.2.2] at h
  have name : x.name = 0 ∨ x.name = 1 := by omega
  exact name.imp (fun e => A.val.base.marksNamed x hx a ha (e.trans an.symm))
    (fun e => A.val.base.marksNamed x hx b hb (e.trans bn.symm))

private def identityRelabel {v k : ℕ} (T : MarkedSkeleton v k) : ReservedSkeletonRelabelV7 T T :=
  ⟨Equiv.refl _,Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private def stageAppends {D : Trial} {p q : Level} {hq : 0 < q} {hqp : q < p} {hp : p < 1}
    (R : ReservedStrictReferenceV10 D hq hqp hp) : ConnectedAppends D 4 :=
  SourceConstruction.connectedNative D R.history (by decide)

private structure StrictReuseStage (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) where
  reference : ReservedStrictReferenceV10 D hq hqp hp
  marked : StrictStageMarks reference.history reference.graph.early reference.graph.late
  toBare : Nonempty (ReuseTransport D true
    (stageAppends reference) (stageAppends (ReservedStrictReferenceV10.initial D hq hqp hp)))

namespace StrictReuseStage

private def initial (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    StrictReuseStage D hq hqp hp := by
  let R := ReservedStrictReferenceV10.initial D hq hqp hp
  let A := stageAppends R
  let E := identityRelabel A.base.skeleton
  have hm : StrictStageMarks R.history R.graph.early R.graph.late := ⟨Or.inl rfl,rfl⟩
  refine ⟨R,hm,?_⟩
  exact ⟨canonicalReuseTransport A A E (fun _ => rfl) true (fun _ => rfl) rfl⟩

private def pad
    {D : Trial} {p q : Level} {hq : 0 < q} {hqp : q < p} {hp : p < 1}
    (S : StrictReuseStage D hq hqp hp) (j : Fin 2) (bare : S.reference.graph.bare j) :
    StrictReuseStage D hq hqp hp := by
  let R := S.reference
  let a : TreeAddress R.history.vertices := (R.history.skeleton.terminal (protectedStrictRightSpinV10 j),p)
  let lo := R.graph.pad_lower j bare hqp
  let hi := R.graph.pad_upper j hp
  let promotion := Subdivision.nativePromotion R.history a lo hi
  let padded := R.pad j bare
  let E := identityRelabel promotion.after.skeleton
  have hm : StrictStageMarks padded.history padded.graph.early padded.graph.late := by
    have hmark := promotion.marks
    have hnext := promotion.nextMark.trans S.marked.next
    refine ⟨?_,hnext⟩
    change promotion.after.marks = _ ∨ promotion.after.marks = _
    rw [hmark]
    rcases S.marked.exactMarks with marks | marks
    · rw [marks]
      exact Or.inl rfl
    · rw [marks]
      exact Or.inr rfl
  refine ⟨padded,hm,?_⟩
  let P := singlePaddingReuseTransport (stageAppends padded) (stageAppends R) a lo hi E (fun _ => rfl)
    true (fun _ => rfl) promotion.nextMark
  obtain ⟨T⟩ := S.toBare
  exact ⟨P.trans T⟩

end StrictReuseStage

private theorem protectedStrictReuse_toBare
    {D : Trial} {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (A : protectedAppendsChoice D p q) :
    Nonempty (ReuseTransport D true A.val
      (stageAppends (ReservedStrictReferenceV10.initial D hq hqp hp))) := by
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp A.val.base
    A.property.1 A.property.2.1 A.property.2.2.1
  let initial := StrictReuseStage.initial D hq hqp hp
  have initBare (j : Fin 2) : initial.reference.graph.bare j := rfl
  let left := if bare : S.reduced.bare 0 then initial else initial.pad 0 (initBare 0)
  have left0 : left.reference.graph.bare 0 ↔ S.reduced.bare 0 := by
    by_cases hb : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left hb]
      exact ⟨fun _ => hb,fun _ => initBare 0⟩
    · rw [show left = initial.pad 0 (initBare 0) from dite_eq_right hb]
      change (initial.reference.pad 0 (initBare 0)).graph.bare 0 ↔ _
      rw [initial.reference.pad_bare_iff 0 0 (initBare 0)]
      exact ⟨fun e => (e.1 rfl).elim,fun e => (hb e).elim⟩
  have left1 : left.reference.graph.bare 1 := by
    by_cases hb : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left hb]
      exact initBare 1
    · rw [show left = initial.pad 0 (initBare 0) from dite_eq_right hb]
      change (initial.reference.pad 0 (initBare 0)).graph.bare 1
      rw [initial.reference.pad_bare_iff 0 1 (initBare 0)]
      exact ⟨by decide,initBare 1⟩
  let both := if bare : S.reduced.bare 1 then left else left.pad 1 left1
  have matchSides (j : Fin 2) : S.reduced.bare j ↔ both.reference.graph.bare j := by
    by_cases hb : S.reduced.bare 1
    · rw [show both = left from dite_eq_left hb]
      fin_cases j
      · exact left0.symm
      · exact ⟨fun _ => left1,fun _ => hb⟩
    · rw [show both = left.pad 1 left1 from dite_eq_right hb]
      change _ ↔ (left.reference.pad 1 left1).graph.bare j
      rw [left.reference.pad_bare_iff 1 j left1]
      fin_cases j
      · exact ⟨fun he => ⟨by decide,left0.mpr he⟩,fun he => left0.mp he.2⟩
      · exact ⟨fun e => (hb e).elim,fun e => (e.1 rfl).elim⟩
  obtain ⟨E,names,early,late,_⟩ := S.reduced.related both.reference.graph hq hqp hp matchSides
  have markA := protectedStrict_marksV15 A S
  have distinct : S.early ≠ S.late := by
    intro h
    exact hqp.ne (S.earlyLevel.symm.trans ((congrArg A.val.base.skeleton.level h).trans S.lateLevel))
  have hmark := markA.matchRelabel both.marked E distinct early late
  let R := canonicalReuseTransport A.val (stageAppends both.reference) E names true hmark
    (markA.next.trans both.marked.next.symm)
  obtain ⟨T⟩ := both.toBare
  exact ⟨R.trans T⟩

theorem exceptionalSignedClassIntegrand_eq_selectedV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : SectionFive D K tag) {p q : Level} (hq : 0 < q) (sep : q < p) (hp : p < 1)
    (A : ProtectedReuseChoiceV2 D p q) :
    signedClassIntegrand D 11 (p,q) = A.signedClass 11 ∧
      signedClassIntegrand D 12 (p,q) = A.signedClass 12 := by
  have strictChoice : Nonempty (protectedAppendsChoice D p q) := ⟨A.strict⟩
  have tiedChoice : Nonempty (protectedAppendsChoice D q q) := ⟨A.tied⟩
  let S := Classical.choice strictChoice
  let T := Classical.choice tiedChoice
  obtain ⟨SR⟩ := protectedStrictReuse_toBare hq sep hp S
  obtain ⟨AR⟩ := protectedStrictReuse_toBare hq sep hp A.strict
  obtain ⟨TR⟩ := tiedReuseTransport hq (sep.trans hp) T A.tied
  have s0 := (SR.firstCrossing_eq domain p q).trans (AR.firstCrossing_eq domain p q).symm
  have s1 := (SR.secondCrossing_eq domain p q).trans (AR.secondCrossing_eq domain p q).symm
  have sf := (SR.offStripCollapsed_eq domain q hp).trans (AR.offStripCollapsed_eq domain q hp).symm
  have sm := (SR.offStripMatched_eq domain q hp).trans (AR.offStripMatched_eq domain q hp).symm
  have t0 := TR.firstCrossing_eq domain p q
  have t1 := TR.secondCrossing_eq domain p q
  have tf := TR.offStripRaw_eq domain p q
  constructor
  · simp only [signedClassIntegrand, sep.ne', ite_false, ite_true,
      crossingReuseDifference, Bool.false_eq_true, fusionReuseDifference, withProtectedAppends,
      dite_eq_left strictChoice, dite_eq_left tiedChoice, ProtectedReuseChoiceV2.signedClass,
      ProtectedReuseChoiceV2.crossing, ProtectedReuseChoiceV2.fusion]
    rw [show Classical.choice strictChoice = S from rfl,show Classical.choice tiedChoice = T from rfl,
      s0,s1,sf,t0,t1,tf]
  · simp only [signedClassIntegrand, sep.ne', ite_false, ite_true, matchedReuseDifference,
      withProtectedAppends, dite_eq_left strictChoice, ProtectedReuseChoiceV2.signedClass,
      ProtectedReuseChoiceV2.matched, show (12 : Fin 13) ≠ 11 by decide]
    exact sm

private theorem exceptionalSignedClassAgreement {D : Trial} {K : Constants D.β} {tag : TrialClass}
    {i : ℕ} {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg)
    (selection : ProtectedReuseSelectionV2 D) (c : Fin 13) (exceptional : c = 11 ∨ c = 12) :
    (fun z => responseWeight D z * signedClassIntegrand D c z) =ᵐ[orderedTest (extractIndexedV2 D E Kext)]
      (fun z => responseWeight D z * pairedSignedClassV2 selection c z) := by
  obtain ⟨trial, _, _, _, _, _, _, _, _, _, pairs, _, _⟩ := domain.1
  filter_upwards [pairs] with z hz
  have hq : 0 < z.2 := hz.2.1.2.1
  have sep : z.2 < z.1 := hz.2.2.1
  have hp : z.1 < 1 := hz.1.2.2
  have interior := And.intro hq (And.intro sep hp)
  have same := exceptionalSignedClassIntegrand_eq_selectedV6 trial hq sep hp (selection z.1 z.2 hq sep hp)
  apply congrArg (responseWeight D z * ·)
  rw [pairedSignedClassV2,protectedReuseOnV2,dite_eq_left interior]
  rcases exceptional with rfl | rfl
  · exact same.1
  · exact same.2

theorem signedClassIntegral_eq_pairedV2_of_nativePaddingV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    {i : ℕ} {E : ExtractionInput} {Kext Δ Cw Cg : ℝ}
    (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg)
    (selection : ProtectedReuseSelectionV2 D) (c : Fin 13) :
    signedClassIntegral D c (orderedTest (extractIndexedV2 D E Kext)) =
      pairedSignedClassIntegralV2 selection c (orderedTest (extractIndexedV2 D E Kext)) := by
  apply integral_congr_ae
  by_cases h11 : c = 11
  · exact exceptionalSignedClassAgreement domain selection c (Or.inl h11)
  by_cases h12 : c = 12
  · exact exceptionalSignedClassAgreement domain selection c (Or.inr h12)
  exact signedClassAgreementV5_of_protectedChoiceTransports
    reservedStrictClassTransportSpanV14_of_nativePaddingV15 Marked.trialVarianceTransportV4
    Marked.matchLabelledAncestorLevelsV3 domain selection c h11 h12

end SKUpper
