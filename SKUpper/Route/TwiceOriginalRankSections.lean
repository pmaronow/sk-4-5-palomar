module
public import SKUpper.Statements.III.SingleForkMixedPartsV4
public import SKUpper.Assemblies.III.SingleForkRestoredBindingV4
import SKUpper.Assemblies.III.SingleForkPrefixObservation
import SKUpper.Assemblies.III.ReservedPrivateForkChargeV6
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

noncomputable section
open MeasureTheory Set Filter FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open private SourceRow SourceRow.input HistoryMatch HistoryMatch.fixed HistoryMatch.rebase
  HistoryMatch.meet HistoryMatch.move HistoryMatch.leafRankEquiv HistoryMatch.legalMove
  HistoryMatch.integral_transport HistoryMatch.retimedPay AppendMatch
  LegalMove legalValue measurable_legalValue measurable_legalInput measurable_on_moveCells
  retimeSkeleton retimeOriginal MoveCell moveKey_left moveKey_right rebasedMove rebasedChoice
  MoveChoiceMatch MoveMatch matchAppends choiceAddress_owner rankEval_congr
  rankSections_of_inputs ae_rankChoice ae_freeRank
  MeasurableSourceFamily measurable_rankedEvaluation pairPayment pairPayment_summand
  pairCumulant spinLaw imageSchedule integral_spinLaw measurable_pairPayment
  from SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.Main
open private jointTaggedRead_law singleFork_stemEntryLaw_native measurable_nativeEnteringState
  centeredEntering nativeEnteringState centeredEntering_native measurable_centeredEntering
  TagAnchor TagAnchor.keep TagAnchor.tag_iff singleFork_tagAnchor
  from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks
open private keptPairMeet from SKUpper.Assemblies.III.TaggedEarlierV3
open private responseScalarRow_admissibleV4 scalarCumulant_abs_leV4
  physicalPairPart_abs_leV4 realIntegral_abs_le_of_prob
  from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

@[expose] public def taggedPrefixTest {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if singleForkTaggedV4 q X then
    scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X
  else 0

@[expose] public def taggedGapTest {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  singleForkOriginalRankedTestV4 A q u v - taggedPrefixTest A q u v

private def taggedTest {D : Trial} (A : ConnectedAppends D 2) (q : Level) (gap : Bool)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  if gap then taggedGapTest A q u v else taggedPrefixTest A q u v

private theorem nativePrefix_eq {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (hq : q ∈ physicalInterior) (hρ : 0 < D.ρ) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : LegalMove D A.val.base.skeleton u)
    (hv : LegalMove D (u.apply A.val.first).after.skeleton v)
    (ht : singleForkTaggedV4 q (A.val.summand u v)) :
    singleForkPhysicalPrefixProduct D (A.val.summand u v) = singleForkPrefixVariance D q := by
  let law := Marked.compensatedSourcePrunedRecordV3
  let X := A.val.summand u v
  obtain ⟨hr, hl⟩ := jointTaggedRead_law law.2.2.2.2.1 law.2.2.2.2.2 D
    (physicalSourceRow_admissible D) q A u v (by cases u <;> exact hu)
    (by cases v <;> exact hv) ht.1 ht.2
  rw [singleFork_stemEntryLaw_native D hρ q hq.1 A.val.base.original A.property.1,
    Measure.map_map ((measurable_centeredEntering D q).prodMk (measurable_centeredEntering D q))
      (measurable_nativeEnteringState D q)] at hl
  have he : (fun z => (centeredEntering D q z, centeredEntering D q z)) ∘ nativeEnteringState D q =
      fun z => (centeredSelf D q z, centeredSelf D q z) := by
    funext z
    simp only [Function.comp_apply, centeredEntering_native]
  rw [he] at hl
  exact singleForkPhysicalPrefixProduct_eq_variance_of_map D q X hr.aemeasurable hl

private theorem originalMeet_eq {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u) :
    let X := A.val.summand u v
    pairMeet X.history.original (X.original 0,X.original 1) = q := by
  change pairMeet (v.apply (A.val.second u)).after.original
    ((v.apply (A.val.second u)).keep.spin ((u.apply A.val.first).keep.spin 0),
     (v.apply (A.val.second u)).keep.spin ((u.apply A.val.first).keep.spin 1)) = _
  rw [keptPairMeet, keptPairMeet]
  rw [A.property.1.2]
  rfl

private def namedPairTest {k : ℕ} (H : HistoryTree k) (p a : Fin k × Fin k) : Prop :=
  pairMeet H.original a = pairMeet H.original p ∧
    pairMeet H.original p ≤ pairMeet H.original (p.1,a.1)

private theorem tagged_iff_namedPairTest {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : LegalMove D A.val.base.skeleton u)
    (hv : LegalMove D (u.apply A.val.first).after.skeleton v) :
    let X := A.val.summand u v
    let p := (X.original 0,X.original 1)
    singleForkTaggedV4 q X ↔ namedPairTest X.history p X.first ∧ namedPairTest X.history p X.second := by
  let X := A.val.summand u v
  have h₀ := singleFork_tagAnchor A
  have h₁ := TagAnchor.keep A.val.firstGeometry u (by cases u <;> exact hu) h₀
  have h₂ : TagAnchor X.history q (X.original 0) :=
    TagAnchor.keep (A.val.secondGeometry u) v (by cases v <;> exact hv) h₁
  simpa only [singleForkTaggedV4, namedPairTest, originalMeet_eq A u v] using
    and_congr (TagAnchor.tag_iff sameOriginalTerminal_of_contraction h₂ X.first)
      (TagAnchor.tag_iff sameOriginalTerminal_of_contraction h₂ X.second)

private theorem namedPairTest_retimed {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (p a : Fin k × Fin k) :
    namedPairTest J (Prod.map C.spin C.spin p) (Prod.map C.spin C.spin a) ↔
      namedPairTest H p a := by
  rcases p with ⟨i,j⟩
  rcases a with ⟨s,t⟩
  change (pairMeet J.original (C.spin s,C.spin t) = pairMeet J.original (C.spin i,C.spin j) ∧
    pairMeet J.original (C.spin i,C.spin j) ≤ pairMeet J.original (C.spin i,C.spin s)) ↔
      pairMeet H.original (s,t) = pairMeet H.original (i,j) ∧
      pairMeet H.original (i,j) ≤ pairMeet H.original (i,s)
  simp only [C.meet, e.injective.eq_iff, e.le_iff_le]

private theorem scalar_retimed {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (p : Fin 3 → Fin k × Fin k) :
    pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal H.original e))) =
      pairCumulant (fun i => Prod.map C.spin C.spin (p i))
        (spinLaw (responseScalarRow D) (imageSchedule D clock J.original)) := by
  let G := imageSchedule D clock (retimeOriginal H.original e)
  let L := imageSchedule D clock J.original
  let L' : OriginalTree k := ⟨L.depth,L.tree,L.level,L.schedule,C.spin.trans L.labels⟩
  have hMeet (i j : Fin k) : pairMeet G (i,j) = pairMeet L' (i,j) :=
    congrArg (varianceMap D) (C.meet i j).symm
  have h := Marked.rawSpinLaw_eq_of_sameMeetsV3 (responseScalarRow D)
    (responseScalarRow_admissibleV4 D clock mass) G L' hMeet
  change spinLaw (responseScalarRow D) G = spinLaw (responseScalarRow D) L' at h
  change pairCumulant _ (spinLaw _ G) = pairCumulant _ (spinLaw _ L)
  rw [h]
  simp only [pairCumulant, integral_spinLaw]
  rfl

private theorem scalar_summand {D : Trial} (clock : VarianceClockGeometry D)
    {H : HistoryTree 2} (X : ConnectedSummand H) :
    pairCumulant (X.pair 0 1) (spinLaw (responseScalarRow D)
      (imageSchedule D clock X.history.original)) = scalarSourceCumulant D X 0 1 := by
  simp only [pairCumulant, integral_spinLaw]
  rfl

private def retimedTest (D : Trial) (clock : VarianceClockGeometry D) {H : HistoryTree 2}
    (X : ConnectedSummand H) (gap : Bool) (c : ℝ) (e : Level ≃o Level) : ℝ :=
  if namedPairTest X.history (X.original 0,X.original 1) X.first ∧
      namedPairTest X.history (X.original 0,X.original 1) X.second then
    let G := retimeOriginal X.history.original e
    let p := X.pair 0 1
    let F := pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock G)) * c
    if gap then pairPayment D clock G p - F else F
  else 0

private theorem measurable_retimedTest {I : Type} [MeasurableSpace I]
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {H : HistoryTree 2} (X : ConnectedSummand H) (gap : Bool) (c : ℝ)
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r)) :
    Measurable (fun x => retimedTest D clock X gap c (e x)) := by
  by_cases ht : namedPairTest X.history (X.original 0,X.original 1) X.first ∧
      namedPairTest X.history (X.original 0,X.original 1) X.second
  · simp only [retimedTest, ite_eq_left ht]
    let G := X.history.original
    let p := X.pair 0 1
    have hS := measurable_reservedScalarCumulantOnScheduleV5 D
      (responseScalarRow_admissibleV4 D clock mass) clock.2.2.2.2.1.monotone.measurable
      G.tree (fun x => e x ∘ G.level) (fun j => he (G.level j))
      (fun i => (G.labels (p i).1, G.labels (p i).2))
    have hP := measurable_pairPayment D clock mass G p (fun x => e x ∘ G.level)
      (fun j => he (G.level j)) (fun x => (retimeOriginal G (e x)).schedule)
    have heq (x : I) :
        pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal G (e x)))) =
          reservedScalarCumulantOnScheduleV5 D G.tree (e x ∘ G.level)
            (fun i => (G.labels (p i).1, G.labels (p i).2)) := by
      simp only [pairCumulant, integral_spinLaw]
      rfl
    change Measurable (fun x => if gap then pairPayment D clock (retimeOriginal G (e x)) p -
      pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal G (e x)))) * c
      else pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal G (e x)))) * c)
    simp_rw [heq]
    cases gap
    · exact hS.mul_const _
    · exact hP.sub (hS.mul_const _)
  · simp only [retimedTest, ite_eq_right ht, measurable_const]

set_option backward.isDefEq.respectTransparency false in
private theorem taggedTest_retimed {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (hq : q ∈ physicalInterior) (gap : Bool)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {u₀ u : A.val.FirstChoice} {v₀ : A.val.SecondChoice u₀} {v : A.val.SecondChoice u}
    {e : Level ≃o Level}
    {C : HistoryMatch (u₀.apply A.val.first).after (u.apply A.val.first).after e}
    (M : AppendMatch C (v₀.apply (A.val.second u₀)) (v.apply (A.val.second u)))
    (hOld : ∀ i, C.spin ((u₀.apply A.val.first).keep.spin i) = (u.apply A.val.first).keep.spin i)
    (hFirst : C.spin (u₀.apply A.val.first).first = (u.apply A.val.first).first)
    (hSecond : C.spin (u₀.apply A.val.first).second = (u.apply A.val.first).second)
    (hu : LegalMove D A.val.base.skeleton u)
    (hv : LegalMove D (u.apply A.val.first).after.skeleton v) :
    taggedTest A.val q gap u v =
      retimedTest D clock (A.val.summand u₀ v₀) gap (singleForkPrefixVariance D q) e := by
  let X := A.val.summand u₀ v₀
  let Y := A.val.summand u v
  have mo (i : Fin 2) : M.after.spin (X.original i) = Y.original i := by
    change M.after.spin ((v₀.apply (A.val.second u₀)).keep.spin ((u₀.apply A.val.first).keep.spin i)) = _
    rw [M.old,hOld]
    rfl
  have mf : Prod.map M.after.spin M.after.spin X.first = Y.first := by
    apply Prod.ext
    · change M.after.spin ((v₀.apply (A.val.second u₀)).keep.spin (u₀.apply A.val.first).first) = _
      rw [M.old,hFirst]
      rfl
    · change M.after.spin ((v₀.apply (A.val.second u₀)).keep.spin (u₀.apply A.val.first).second) = _
      rw [M.old,hSecond]
      rfl
  have ms : Prod.map M.after.spin M.after.spin X.second = Y.second := Prod.ext M.first M.second
  have mp : Prod.map M.after.spin M.after.spin (X.original 0,X.original 1) =
      (Y.original 0,Y.original 1) := Prod.ext (mo 0) (mo 1)
  have hp : (fun i => Prod.map M.after.spin M.after.spin (X.pair 0 1 i)) = Y.pair 0 1 := by
    funext i
    fin_cases i
    · exact mp
    · exact mf
    · exact ms
  have hTag := tagged_iff_namedPairTest A u v hu hv
  have hm₁ := namedPairTest_retimed M.after (X.original 0,X.original 1) X.first
  have hm₂ := namedPairTest_retimed M.after (X.original 0,X.original 1) X.second
  rw [mp,mf] at hm₁
  rw [mp,ms] at hm₂
  change singleForkTaggedV4 q Y ↔ _ at hTag
  have ht : singleForkTaggedV4 q Y ↔
      namedPairTest X.history (X.original 0,X.original 1) X.first ∧
      namedPairTest X.history (X.original 0,X.original 1) X.second :=
    hTag.trans (and_congr hm₁ hm₂)
  change taggedTest A.val q gap u v = retimedTest D clock X gap (singleForkPrefixVariance D q) e
  unfold taggedTest taggedGapTest taggedPrefixTest singleForkOriginalRankedTestV4 retimedTest
  change (if gap then
    (if singleForkTaggedV4 q Y then singleForkRawTestV4 (D := D) Y else 0) -
      (if singleForkTaggedV4 q Y then scalarSourceCumulant D Y 0 1 * singleForkPhysicalPrefixProduct D Y else 0)
    else (if singleForkTaggedV4 q Y then scalarSourceCumulant D Y 0 1 * singleForkPhysicalPrefixProduct D Y else 0)) =
    if namedPairTest X.history (X.original 0,X.original 1) X.first ∧
      namedPairTest X.history (X.original 0,X.original 1) X.second then
      let G := retimeOriginal X.history.original e
      let p := X.pair 0 1
      let F := pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock G)) *
        singleForkPrefixVariance D q
      if gap then pairPayment D clock G p - F else F
    else 0
  by_cases hy : singleForkTaggedV4 q Y
  · simp only [ite_eq_left hy, ite_eq_left (ht.mp hy)]
    have hs :
        pairCumulant (X.pair 0 1)
          (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal X.history.original e))) =
          scalarSourceCumulant D Y 0 1 := by
      refine (scalar_retimed (D := D) clock mass M.after (X.pair 0 1)).trans ?_
      exact (congrArg (fun p => pairCumulant p
        (spinLaw (responseScalarRow D) (imageSchedule D clock Y.history.original))) hp).trans
          (scalar_summand clock Y)
    have hpay := M.after.retimedPay D clock mass (Nat.zero_lt_of_lt X.first.1.isLt) (X.pair 0 1)
    change pairPayment D clock (retimeOriginal X.history.original e) (X.pair 0 1) =
      pairPayment D clock Y.history.original (fun i => Prod.map M.after.spin M.after.spin (X.pair 0 1 i)) at hpay
    rw [hp] at hpay
    have hps := hpay.trans (pairPayment_summand D clock Y 0 1)
    have hpre : singleForkPhysicalPrefixProduct D Y = singleForkPrefixVariance D q :=
      nativePrefix_eq A hq clock.1.1 u v hu hv hy
    simp only [hpre, hs, hps, singleForkRawTestV4]
  · have hm := fun hh => hy (ht.mpr hh)
    simp only [ite_eq_right hy, ite_eq_right hm, sub_zero, ite_self]

set_option maxHeartbeats 1000000 in
private theorem measurable_innerInput {I : Type} [MeasurableSpace I] {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (hq : q ∈ physicalInterior) (gap : Bool)
    (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D)
    (base : A.val.FirstChoice) (u : I → A.val.FirstChoice)
    (hu : ∀ x, LegalMove D A.val.base.skeleton (u x))
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r))
    (C : ∀ x, HistoryMatch (base.apply A.val.first).after ((u x).apply A.val.first).after (e x))
    (hO : ∀ x i, (C x).spin ((base.apply A.val.first).keep.spin i) = ((u x).apply A.val.first).keep.spin i)
    (hL : ∀ x, (C x).spin (base.apply A.val.first).first = ((u x).apply A.val.first).first)
    (hR : ∀ x, (C x).spin (base.apply A.val.first).second = ((u x).apply A.val.first).second)
    (row : SourceRow (base.apply A.val.first).arity)
    {a b : I → AddressChoice (base.apply A.val.first).after.vertices} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    let T (x : I) := retimeSkeleton (base.apply A.val.first).after.skeleton (e x)
    Measurable (legalValue {x | LegalMove D (T x) (row.input (a x) (b x) (w x))}
      (fun x => taggedTest A.val q gap (u x) ((C x).move (row.input (a x) (b x) (w x))))) := by
  classical
  let H := (base.apply A.val.first).after
  let T (x : I) := retimeSkeleton H.skeleton (e x)
  let L := {x | LegalMove D (T x) (row.input (a x) (b x) (w x))}
  have hl (i : Fin (H.vertices+1)) : Measurable (fun x => (T x).level i) := he (H.skeleton.level i)
  have hLset : MeasurableSet L :=
    measurable_legalInput D T row hl (fun i => hl (H.skeleton.parent i)) ha hb hw
  apply measurable_legalValue L hLset
  let Ta (x : L) := T x
  let aa (x : L) := a x
  let bb (x : L) := b x
  let ww (x : L) := w x
  let v (x : L) : A.val.SecondChoice (u x) := (C x).move (row.input (aa x) (bb x) (ww x))
  apply measurable_on_moveCells D Ta (fun i => (hl i).comp measurable_subtype_coe)
    (a := aa) (b := bb) (w := ww) (ha.comp measurable_subtype_coe) (hb.comp measurable_subtype_coe)
    (hw.comp measurable_subtype_coe) (fun x => taggedTest A.val q gap (u x) (v x))
  intro c x₀ E hE hme
  let Q := MoveCell D Ta aa bb ww c
  have hTime (x : Q) (i : Fin (H.vertices+1)) :
      E x (e x₀.1 (H.skeleton.level i)) = e x.1 (H.skeleton.level i) := hE x (.inl i)
  let B (x : Q) := (C x₀.1).rebase (C x.1) (E x) (hTime x)
  have aMatch (x : Q) := moveKey_left (x₀.2.trans x.2.symm)
  have bMatch (x : Q) := moveKey_right (x₀.2.trans x.2.symm)
  have mv (x : Q) : MoveMatch D (B x) (v x₀.1) (v x.1) :=
    rebasedMove (C x₀.1) (C x.1) (hTime x) D row
      (rebasedChoice (C x₀.1) (C x.1) (hTime x) D (aMatch x).1 (aMatch x).2 (hE x (.inr 2)))
      (rebasedChoice (C x₀.1) (C x.1) (hTime x) D (bMatch x).1 (bMatch x).2 (hE x (.inr 3)))
      (hE x (.inr 4))
  have hv (x : L) : LegalMove D ((u x).apply A.val.first).after.skeleton (v x) :=
    ((C x).legalMove D _).2 x.property
  let M (x : Q) := Classical.choice (matchAppends (B x) _ _ (A.val.secondGeometry (u x₀.1))
    (A.val.secondGeometry (u x.1)) (mv x) (hv x₀.1) (hv x.1))
  have eq (x : Q) :
      taggedTest A.val q gap (u x.1) (v x.1) =
        retimedTest D clock (A.val.summand (u x₀.1) (v x₀.1))
          gap (singleForkPrefixVariance D q) (E x) := by
    have hi (i : Fin (base.apply A.val.first).arity) :
        (B x).spin ((C x₀.1).spin i) = (C x.1).spin i := by
      simp [B, HistoryMatch.rebase]
    apply taggedTest_retimed A hq gap clock mass (M x) _ _ _ (hu x.1) (hv x.1)
    · intro i
      rw [← hO x₀.1 i, hi, hO]
    · rw [← hL x₀.1, hi, hL]
    · rw [← hR x₀.1, hi, hR]
  change Measurable (fun x : Q => taggedTest A.val q gap (u x.1) (v x.1))
  simp_rw [eq]
  exact measurable_retimedTest D clock mass _ gap _ E hme

set_option maxHeartbeats 1000000 in
private theorem measurable_integral_on_firstCell {I : Type} [MeasurableSpace I] {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (hq : q ∈ physicalInterior) (gap : Bool)
    (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D)
    (base : A.val.FirstChoice) (u : I → A.val.FirstChoice)
    (hu : ∀ x, LegalMove D A.val.base.skeleton (u x))
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r))
    (C : ∀ x, HistoryMatch (base.apply A.val.first).after ((u x).apply A.val.first).after (e x))
    (hO : ∀ x i, (C x).spin ((base.apply A.val.first).keep.spin i) = ((u x).apply A.val.first).keep.spin i)
    (hL : ∀ x, (C x).spin (base.apply A.val.first).first = ((u x).apply A.val.first).first)
    (hR : ∀ x, (C x).spin (base.apply A.val.first).second = ((u x).apply A.val.first).second) :
    Measurable (fun x => withinMoveIntegral (D := D) ((u x).apply A.val.first).after
      (taggedTest A.val q gap (u x))) := by
  classical
  let H := (base.apply A.val.first).after
  let T (x : I) := retimeSkeleton H.skeleton (e x)
  let f (x : I) (v : WithinMove H.vertices (base.apply A.val.first).arity) : ℝ :=
    if LegalMove D (T x) v then taggedTest A.val q gap (u x) ((C x).move v) else 0
  have meas {J : Type} [MeasurableSpace J] (g : J → I) (hg : Measurable g)
      (row : SourceRow (base.apply A.val.first).arity)
      {a b : J → AddressChoice H.vertices} {w : J → ℝ}
      (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
      Measurable (fun x => f (g x) (row.input (a x) (b x) (w x))) := by
    have hm := measurable_innerInput A hq gap clock mass base (u ∘ g) (fun x => hu (g x)) (e ∘ g)
      (fun r => (he r).comp hg) (fun x => C (g x)) (fun x => hO (g x))
      (fun x => hL (g x)) (fun x => hR (g x)) row ha hb hw
    convert hm using 1
    funext x
    simp only [f, legalValue, indicator_apply, mem_ofPred_eq, T, H, Function.comp_apply]
  let bad : AddressChoice H.vertices := .inl 0
  have measF : MeasurableSourceFamily (fun x => singleForkWithinTests (f x)) := by
    refine ⟨?_,?_,?_,?_,?_,measurable_const⟩
    · intro i j
      by_cases h : i ≠ j
      · simp only [singleForkWithinTests, dite_eq_left h]
        exact meas id measurable_id (.old i j h) (a := fun _ => bad) (b := fun _ => bad)
          (w := fun _ => 0) measurable_const measurable_const measurable_const
      · simp only [singleForkWithinTests, dite_eq_right h]
        exact measurable_const
    · intro i
      exact meas Prod.fst measurable_fst (.fresh i) (a := Prod.snd) (b := fun _ => bad)
        (w := fun _ => 0) measurable_snd measurable_const measurable_const
    · exact meas (J := I × AddressChoice H.vertices × AddressChoice H.vertices)
        Prod.fst measurable_fst .separate (a := fun z => z.2.1) (b := fun z => z.2.2)
        (w := fun _ => 0) measurable_snd.fst measurable_snd.snd measurable_const
    · exact meas Prod.fst measurable_fst .same (a := Prod.snd) (b := fun _ => bad)
        (w := fun _ => 0) measurable_snd measurable_const measurable_const
    · exact meas (J := I × AddressChoice H.vertices × ℝ)
        Prod.fst measurable_fst .branch (a := fun z => z.2.1) (b := fun _ => bad)
        (w := fun z => z.2.2) measurable_snd.fst measurable_const measurable_snd.snd
  have hk : 0 < (base.apply A.val.first).arity := Nat.zero_lt_of_lt (base.apply A.val.first).first.isLt
  have eq (x : I) :
      withinMoveIntegral (D := D) ((u x).apply A.val.first).after (taggedTest A.val q gap (u x)) =
        rankedSourceEvaluation D (T x) (singleForkWithinTests (f x)) := by
    rw [(C x).integral_transport D]
    apply rankEval_congr D (T x) hk
    intro v hv
    simp only [Function.comp_apply, f, ite_eq_left hv]
  simp_rw [eq]
  have hm (i : Fin (H.vertices+1)) : Measurable (fun x => outgoingCount (T x) i) := by
    change Measurable (fun _ : I => outgoingCount H.skeleton i)
    exact measurable_const
  exact measurable_rankedEvaluation D hk T (fun i => he (H.skeleton.level i))
    (fun i => he (H.skeleton.level (H.skeleton.parent i))) hm _ measF

set_option maxHeartbeats 1000000 in
private theorem measurable_outerInput {I : Type} [MeasurableSpace I] {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (hq : q ∈ physicalInterior) (gap : Bool)
    (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (row : SourceRow 2)
    {a b : I → AddressChoice A.val.base.vertices} {w : I → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    Measurable (legalValue {x | LegalMove D A.val.base.skeleton (row.input (a x) (b x) (w x))}
      (fun x =>
        let u := row.input (a x) (b x) (w x)
        withinMoveIntegral (D := D) (u.apply A.val.first).after (taggedTest A.val q gap u))) := by
  let L := {x | LegalMove D A.val.base.skeleton (row.input (a x) (b x) (w x))}
  let T (_ : I) := A.val.base.skeleton
  have hL : MeasurableSet L := measurable_legalInput D T row
    (fun i => measurable_const (a := A.val.base.skeleton.level i))
    (fun i => measurable_const (a := A.val.base.skeleton.level (A.val.base.skeleton.parent i))) ha hb hw
  apply measurable_legalValue L hL
  let TS (_ : L) := A.val.base.skeleton
  let aa (x : L) := a x
  let bb (x : L) := b x
  let ww (x : L) := w x
  let u (x : L) : A.val.FirstChoice := row.input (aa x) (bb x) (ww x)
  apply measurable_on_moveCells D TS (fun i => measurable_const (a := A.val.base.skeleton.level i))
    (a := aa) (b := bb) (w := ww) (ha.comp measurable_subtype_coe) (hb.comp measurable_subtype_coe)
    (hw.comp measurable_subtype_coe) (fun x =>
      withinMoveIntegral (D := D) ((u x).apply A.val.first).after (taggedTest A.val q gap (u x)))
  intro c x₀ e he hme
  let Q := MoveCell D TS aa bb ww c
  let C (x : Q) := HistoryMatch.fixed A.val.base (e x) (fun i => he x (.inl i))
  have aMatch (x : Q) : MoveChoiceMatch D (C x) (aa x₀) (aa x) := by
    have hx := moveKey_left (x₀.2.trans x.2.symm)
    refine ⟨Prod.ext ?_ (he x (.inr 2)),hx.2⟩
    change (choiceAddress D A.val.base.skeleton (aa x₀)).1 = (choiceAddress D A.val.base.skeleton (aa x)).1
    rw [choiceAddress_owner,choiceAddress_owner,hx.1]
  have bMatch (x : Q) : MoveChoiceMatch D (C x) (bb x₀) (bb x) := by
    have hx := moveKey_right (x₀.2.trans x.2.symm)
    refine ⟨Prod.ext ?_ (he x (.inr 3)),hx.2⟩
    change (choiceAddress D A.val.base.skeleton (bb x₀)).1 = (choiceAddress D A.val.base.skeleton (bb x)).1
    rw [choiceAddress_owner,choiceAddress_owner,hx.1]
  have um (x : Q) : MoveMatch D (C x) (u x₀.1) (u x.1) := by
    have hq : e x (freeQuantile D (ww x₀)) = freeQuantile D (ww x) := he x (.inr 4)
    cases row
    · exact .old _ _ _
    · exact .fresh _ (aMatch x)
    · exact .separate (aMatch x) (bMatch x)
    · exact .same (aMatch x)
    · exact .branch (aMatch x) hq
  let P (x : Q) := Classical.choice (matchAppends (C x) A.val.first A.val.first A.val.firstGeometry A.val.firstGeometry
    (um x) x₀.1.property x.1.property)
  exact measurable_integral_on_firstCell A hq gap clock mass (u x₀.1) (fun x : Q => u x.1)
    (fun x => x.1.property) e hme (fun x => (P x).after) (fun x i => (P x).old i) (fun x => (P x).first) (fun x => (P x).second)

private theorem measurable_innerSection {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q) (hq : q ∈ physicalInterior) (gap : Bool)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (u : A.val.FirstChoice) (hu : LegalMove D A.val.base.skeleton u) :
    Marked.RankedSourceSections D (u.apply A.val.first).after.skeleton
      (singleForkWithinTests (taggedTest A.val q gap u)) := by
  let H := (u.apply A.val.first).after
  apply rankSections_of_inputs D H.skeleton (Nat.zero_lt_of_lt (u.apply A.val.first).first.isLt)
  intro I _ row a b w ha hb hw
  let e := OrderIso.refl Level
  let C := HistoryMatch.fixed H e (fun _ => rfl)
  have hid (v : WithinMove H.vertices (u.apply A.val.first).arity) : C.move v = v := by
    cases v with
    | oldPair i j h => rfl
    | oldFresh i a => cases a <;> rfl
    | separate a b => cases a <;> cases b <;> rfl
    | same a => cases a <;> rfl
    | branch a w => cases a <;> rfl
  have hs : retimeSkeleton H.skeleton e = H.skeleton := by
    cases H.skeleton
    rfl
  have h := measurable_innerInput A hq gap clock mass u (fun _ : I => u) (fun _ => hu)
    (fun _ => e) (fun _ => measurable_const) (fun _ => C)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) row ha hb hw
  change Measurable (legalValue {x | LegalMove D (retimeSkeleton H.skeleton e)
    (row.input (a x) (b x) (w x))}
    (fun x => taggedTest A.val q gap u (C.move (row.input (a x) (b x) (w x))))) at h
  simpa only [hs, hid] using h

private theorem taggedTest_abs_le {D : Trial} {q : Level} (A : ConnectedAppends D 2) (gap : Bool)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (u : A.FirstChoice) (v : A.SecondChoice u) : |taggedTest A q gap u v| ≤ 48 := by
  let X := A.summand u v
  let G := X.history.original
  let μ := physicalSummandLaw D X 0 1
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _
    ((Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  have hp : |singleForkPhysicalPrefixProduct D X| ≤ 4 := by
    apply realIntegral_abs_le_of_prob (μ := μ)
    intro y
    rw [abs_mul]
    exact (mul_le_mul
      (physicalPairPart_abs_leV4 D G X.first y.1 y.2.1 (y.2.2 1) .prefix)
      (physicalPairPart_abs_leV4 D G X.second y.1 y.2.1 (y.2.2 2) .prefix)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hc := scalarCumulant_abs_leV4 D Marked.normalizedRowLawsV3.1 clock mass X 0 1
  have bound (x : ℝ) (hx : |x| ≤ 4) : |scalarSourceCumulant D X 0 1 * x| ≤ 24 := by
    rw [abs_mul]
    exact (mul_le_mul hc hx (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hb₁ : |taggedPrefixTest A q u v| ≤ 24 := by
    change |if singleForkTaggedV4 q X then
      scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X else 0| ≤ 24
    split_ifs
    · exact bound _ hp
    · norm_num
  have hb₂ : |singleForkOriginalRankedTestV4 A q u v| ≤ 24 := by
    change |if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0| ≤ 24
    split_ifs
    · exact bound _ (Marked.physicalSourceMoment_one_abs_le_four D X 0 1)
    · norm_num
  cases gap
  · exact hb₁.trans (by norm_num)
  · exact (abs_sub _ _).trans ((add_le_add hb₂ hb₁).trans_eq (by norm_num))

private theorem legalFirst_ae {D : Trial} (H : HistoryTree 2) :
    SingleForkWithinAE (D := D) H (LegalMove D H.skeleton) := by
  let ν := addressRankMeasure D H.skeleton
  let _ := Marked.finite_addressRankMeasure D H.skeleton
  let _ := Marked.freeRanks_finite D
  have ha := ae_rankChoice D H.skeleton (by decide)
  have hm := measurable_legalChoice D H.skeleton
  refine ⟨fun _ _ _ => trivial, fun _ => ha, ?_, ha, ?_⟩
  · exact (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {z : AddressChoice H.vertices × AddressChoice H.vertices |
        legalChoice D H.skeleton z.1 ∧ legalChoice D H.skeleton z.2} from
        (measurable_fst hm).inter (measurable_snd hm))).2
      (ha.mono (fun _ h₁ => ha.mono fun _ h₂ => ⟨h₁,h₂⟩))
  · apply Filter.Eventually.mono
      ((Measure.ae_prod_iff_ae_ae (show MeasurableSet {z : AddressChoice H.vertices × ℝ |
        legalChoice D H.skeleton z.1 ∧ z.2 ∈ Ioo 0 (1-D.s)} from
        (measurable_fst hm).inter (measurable_snd measurableSet_Ioo))).2
      (ha.mono fun _ h₁ => (ae_freeRank D).mono fun _ h₂ => ⟨h₁,h₂⟩))
    intro z hz hfuture
    exact ⟨hz.1,hz.2,hfuture⟩

private theorem taggedTest_integrable {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (hq : q ∈ physicalInterior) (gap : Bool)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    singleForkRankedIntegrableV4 A.val (taggedTest A.val q gap) := by
  let A' := A.val
  let f := taggedTest A' q gap
  have hb (u : A'.FirstChoice) (v : A'.SecondChoice u) : |f u v| ≤ 48 :=
    taggedTest_abs_le A' gap clock mass u v
  have hi (u : A'.FirstChoice) (hu : LegalMove D A'.base.skeleton u) :
      RankedSourceIntegrable D (u.apply A'.first).after.skeleton (singleForkWithinTests (f u)) :=
    PrivateForkGeometry.withinMoveRankedIntegrableV6_of_bounded_sections _
      (by norm_num : (0 : ℝ) ≤ 48) (hb u) (measurable_innerSection A hq gap clock mass u hu)
  obtain ⟨hOld,hFresh,hSeparate,hSame,hBranch⟩ := legalFirst_ae (D := D) A'.base
  refine ⟨⟨fun i j hij => hi _ (hOld i j hij),
    fun i => (hFresh i).mono (fun u hu => hi _ hu),
    hSeparate.mono (fun u hu => hi _ hu), hSame.mono (fun u hu => hi _ hu),
    hBranch.mono (fun u hu h => hi _ (hu h))⟩,?_⟩
  let outer (u : A'.FirstChoice) := withinMoveIntegral (D := D) (u.apply A'.first).after (f u)
  have hOuter : Marked.RankedSourceSections D A'.base.skeleton (singleForkWithinTests outer) := by
    apply rankSections_of_inputs D A'.base.skeleton (by decide)
    intro I _ row a b w ha hb hw
    exact measurable_outerInput A hq gap clock mass row ha hb hw
  apply PrivateForkGeometry.withinMoveRankedIntegrableV6_of_bounded_sections _
    (B := 73 * 48) (by norm_num) _ hOuter
  intro u
  let U := u.apply A'.first
  have hb' := Marked.withinMoveIntegral_abs_le (D := D) U.after (Nat.zero_lt_of_lt U.first.isLt)
    (f u) 48 (by norm_num) (hb u)
  refine hb'.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
  have hU : (U.arity : ℝ) ≤ 4 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
  have hSq := pow_le_pow_left₀ (Nat.cast_nonneg U.arity) hU 2
  linarith only [hU, hSq]

public theorem twiceOriginalRankSections_at
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (htag : tag ≠ .ordinary)
    (hD : SectionFive D K tag) (B : SingleForkRestoredBindingV4 D)
    (q : Level) (hq : q ∈ physicalInterior) :
    let A := B.source.appends q
    singleForkRankedIntegrableV4 A (taggedPrefixTest A q) ∧
      singleForkRankedIntegrableV4 A (taggedGapTest A q) := by
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  let A := Marked.singleForkRealizedAppendsV4 q B.source.choices B.source.realized
  exact ⟨taggedTest_integrable A hq false clock mass, taggedTest_integrable A hq true clock mass⟩

public theorem twiceOriginalRankSections
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (htag : tag ≠ .ordinary)
    (hD : SectionFive D K tag) (B : SingleForkRestoredBindingV4 D) :
    ∀ᵐ q ∂(freeMeasure D).restrict physicalInterior,
      let A := B.source.appends q
      singleForkRankedIntegrableV4 A (taggedPrefixTest A q) ∧
        singleForkRankedIntegrableV4 A (taggedGapTest A q) := by
  have hI : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  filter_upwards [ae_restrict_mem (μ := freeMeasure D) hI] with q hq
  exact twiceOriginalRankSections_at D K tag htag hD B q hq

end SKUpper.Route
