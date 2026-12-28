module
public import SKUpper.Assemblies.III.SingleForkMixedPriceV4
import SKUpper.Route.MixedRankPhysical
import all SKUpper.Route.MixedRankReranking
import all SKUpper.Route.TwiceOriginalRankSections
import all SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.Main
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5

noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route

open private MixedRank.RetimedRead MixedRank.retimedRead_integrable from SKUpper.Route.MixedRankReranking
open private tagged_iff_namedPairTest namedPairTest namedPairTest_retimed scalar_retimed scalar_summand
  from SKUpper.Route.TwiceOriginalRankSections
open private HistoryMatch HistoryMatch.draw HistoryMatch.meet HistoryMatch.retimedPay AppendMatch
  LegalMove retimeOriginal pairPayment pairPayment_summand pairCumulant spinLaw imageSchedule
  integral_spinLaw measurable_pairPayment originName
  from SKUpper.W.K_marked_single_fork_masked_outer_2c715a306620.Main
open private responseScalarRow_admissibleV4 scalarCumulant_abs_leV4
  from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

private inductive MixedRankTest where
  | fresh
  | original
  | part (part : SingleForkMixedPartV4)

private def mixedRankValue {D : Trial} (A : ConnectedAppends D 2) (q : Level) :
    MixedRankTest → (u : A.FirstChoice) → A.SecondChoice u → ℝ
  | .fresh => singleForkFreshRankedTestV4 A
  | .original => singleForkOriginalRankedTestV4 A q
  | .part p => singleForkMixedPartTestV4 A q p

private def keptByMask (kind : MixedRankTest) (drawn tagged : Prop) : Prop :=
  match kind with
  | .fresh => drawn
  | .original => tagged
  | .part _ => ¬ (drawn ∨ tagged)

private def mixedRankOnTree (D : Trial) (clock : VarianceClockGeometry D) {k : ℕ}
    (G : OriginalTree k) (p : Fin 3 → Fin k × Fin k) (kind : MixedRankTest) : ℝ :=
  match kind with
  | .fresh | .original => pairPayment D clock G p
  | .part part => pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock G)) *
      mixedMomentOnTree D G p part

private def mixedRankOnSchedule (D : Trial) (clock : VarianceClockGeometry D) {H : HistoryTree 2}
    (X : ConnectedSummand H) (kind : MixedRankTest) (e : Level ≃o Level) : ℝ :=
  let p := (X.original 0,X.original 1)
  if keptByMask kind (singleForkDrawnV4 X = true)
      (namedPairTest X.history p X.first ∧ namedPairTest X.history p X.second) then
    mixedRankOnTree D clock (retimeOriginal X.history.original e) (X.pair 0 1) kind
  else 0

private theorem measurable_mixedRankOnTree {I : Type} [MeasurableSpace I] (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {k : ℕ}
    (G : OriginalTree k) (p : Fin 3 → Fin k × Fin k) (kind : MixedRankTest)
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r)) :
    Measurable (fun x => mixedRankOnTree D clock (retimeOriginal G (e x)) p kind) := by
  let q (x : I) := e x ∘ G.level
  have hq (j : ℕ) : Measurable (fun x => q x j) := he (G.level j)
  let valid (x : I) := (retimeOriginal G (e x)).schedule
  cases kind with
  | fresh => exact measurable_pairPayment D clock mass G p q hq valid
  | original => exact measurable_pairPayment D clock mass G p q hq valid
  | part part =>
    have hs := measurable_reservedScalarCumulantOnScheduleV5 D
      (responseScalarRow_admissibleV4 D clock mass) clock.2.2.2.2.1.monotone.measurable
      G.tree q hq (fun i => (G.labels (p i).1,G.labels (p i).2))
    have hM := measurable_mixedMomentOnTree D G q hq valid p part
    have heq (x : I) :
        pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal G (e x)))) =
        reservedScalarCumulantOnScheduleV5 D G.tree (q x)
          (fun i => (G.labels (p i).1,G.labels (p i).2)) := by
      simp only [pairCumulant, integral_spinLaw]
      rfl
    change Measurable (fun x =>
      pairCumulant p (spinLaw (responseScalarRow D) (imageSchedule D clock (retimeOriginal G (e x)))) *
        mixedMomentOnTree D {G with level := q x, schedule := valid x} p part)
    simp_rw [heq]
    exact hs.mul hM

private theorem measurable_mixedRankOnSchedule {I : Type} [MeasurableSpace I] (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) {H : HistoryTree 2}
    (X : ConnectedSummand H) (kind : MixedRankTest)
    (e : I → Level ≃o Level) (he : ∀ r, Measurable (fun x => e x r)) :
    Measurable (fun x => mixedRankOnSchedule D clock X kind (e x)) := by
  let p := (X.original 0,X.original 1)
  change Measurable (fun x => if keptByMask kind (singleForkDrawnV4 X = true)
    (namedPairTest X.history p X.first ∧ namedPairTest X.history p X.second) then
      mixedRankOnTree D clock (retimeOriginal X.history.original (e x)) (X.pair 0 1) kind else 0)
  split_ifs
  · exact measurable_mixedRankOnTree D clock mass X.history.original (X.pair 0 1) kind e he
  · exact measurable_const

private theorem isDrawn_eq_isSome (o : TestedOrigin) : isDrawn o = (originName o).isSome := by
  cases o <;> rfl

private theorem drawn_pair_retimed {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {e : Level ≃o Level} (C : HistoryMatch H J e) (a : Fin k × Fin k) :
    isDrawn (J.testedOrigin (Prod.map C.spin C.spin a)) = isDrawn (H.testedOrigin a) := by
  rcases a with ⟨i,j⟩
  rw [isDrawn_eq_isSome, isDrawn_eq_isSome]
  exact congrArg Option.isSome (C.draw i j)

private theorem mixedRankValue_eq {D : Trial} {q : Level} (A : ConnectedAppends D 2)
    (clock : VarianceClockGeometry D) (u : A.FirstChoice) (v : A.SecondChoice u) (kind : MixedRankTest) :
    let X := A.summand u v
    mixedRankValue A q kind u v =
      if keptByMask kind (singleForkDrawnV4 X = true) (singleForkTaggedV4 q X)
      then mixedRankOnTree D clock X.history.original (X.pair 0 1) kind else 0 := by
  let X := A.summand u v
  cases kind with
  | fresh =>
    simp only [mixedRankValue, singleForkFreshRankedTestV4, keptByMask, mixedRankOnTree,
      pairPayment_summand, singleForkRawTestV4]
  | original =>
    simp only [mixedRankValue, singleForkOriginalRankedTestV4, keptByMask, mixedRankOnTree,
      pairPayment_summand, singleForkRawTestV4]
  | part part =>
    simp only [mixedRankValue, singleForkMixedPartTestV4, keptByMask, mixedRankOnTree,
      scalar_summand, mixedMomentOnTree_eq_summand]
    by_cases h : singleForkDrawnV4 (A.summand u v) = true ∨ singleForkTaggedV4 q (A.summand u v)
    · simp only [ite_eq_left h, ite_eq_right (not_not_intro h)]
    · simp only [ite_eq_right h, ite_eq_left h]

private theorem mixedRankOnTree_retimed {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (kind : MixedRankTest)
    {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} {e : Level ≃o Level}
    (C : HistoryMatch H J e) (p : Fin 3 → Fin k × Fin k) :
    mixedRankOnTree D clock (retimeOriginal H.original e) p kind =
      mixedRankOnTree D clock J.original (fun i => Prod.map C.spin C.spin (p i)) kind := by
  have hpos : 0 < k := Nat.zero_lt_of_lt (p 0).1.isLt
  cases kind with
  | fresh => exact C.retimedPay D clock mass hpos p
  | original => exact C.retimedPay D clock mass hpos p
  | part part =>
    exact congrArg₂ (· * ·) (scalar_retimed clock mass C p)
      (mixedMomentOnTree_relabel D (retimeOriginal H.original e) J.original C.spin p
        (fun i j => (C.meet i j).symm) part)

set_option backward.isDefEq.respectTransparency false in
private theorem mixedRank_retimed {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (kind : MixedRankTest) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {u₀ u : A.val.FirstChoice} {v₀ : A.val.SecondChoice u₀} {v : A.val.SecondChoice u}
    {e : Level ≃o Level}
    {C : HistoryMatch (u₀.apply A.val.first).after (u.apply A.val.first).after e}
    (M : AppendMatch C (v₀.apply (A.val.second u₀)) (v.apply (A.val.second u)))
    (hOld : ∀ i, C.spin ((u₀.apply A.val.first).keep.spin i) = (u.apply A.val.first).keep.spin i)
    (hFirst : C.spin (u₀.apply A.val.first).first = (u.apply A.val.first).first)
    (hSecond : C.spin (u₀.apply A.val.first).second = (u.apply A.val.first).second)
    (hu : LegalMove D A.val.base.skeleton u)
    (hv : LegalMove D (u.apply A.val.first).after.skeleton v) :
    mixedRankValue A.val q kind u v =
      mixedRankOnSchedule D clock (A.val.summand u₀ v₀) kind e := by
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
  have ht₁ := namedPairTest_retimed M.after (X.original 0,X.original 1) X.first
  have ht₂ := namedPairTest_retimed M.after (X.original 0,X.original 1) X.second
  rw [mp,mf] at ht₁
  rw [mp,ms] at ht₂
  have ht : singleForkTaggedV4 q Y ↔
      namedPairTest X.history (X.original 0,X.original 1) X.first ∧
      namedPairTest X.history (X.original 0,X.original 1) X.second :=
    (tagged_iff_namedPairTest A u v hu hv).trans (and_congr ht₁ ht₂)
  have hd₁ := drawn_pair_retimed M.after X.first
  have hd₂ := drawn_pair_retimed M.after X.second
  rw [mf] at hd₁
  rw [ms] at hd₂
  have hd : singleForkDrawnV4 Y = singleForkDrawnV4 X := congrArg₂ (· && ·) hd₁ hd₂
  have hmask : keptByMask kind (singleForkDrawnV4 Y = true) (singleForkTaggedV4 q Y) ↔
      keptByMask kind (singleForkDrawnV4 X = true)
        (namedPairTest X.history (X.original 0,X.original 1) X.first ∧
        namedPairTest X.history (X.original 0,X.original 1) X.second) := by
    cases kind <;> simp only [keptByMask, hd, ht]
  have he := mixedRankOnTree_retimed clock mass kind M.after (X.pair 0 1)
  change mixedRankOnTree D clock (retimeOriginal X.history.original e) (X.pair 0 1) kind =
    mixedRankOnTree D clock Y.history.original (fun i => Prod.map M.after.spin M.after.spin (X.pair 0 1 i)) kind at he
  rw [hp] at he
  rw [mixedRankValue_eq A.val clock]
  change (if keptByMask kind (singleForkDrawnV4 Y = true) (singleForkTaggedV4 q Y) then
    mixedRankOnTree D clock Y.history.original (Y.pair 0 1) kind else 0) =
    if keptByMask kind (singleForkDrawnV4 X = true)
      (namedPairTest X.history (X.original 0,X.original 1) X.first ∧
      namedPairTest X.history (X.original 0,X.original 1) X.second) then
      mixedRankOnTree D clock (retimeOriginal X.history.original e) (X.pair 0 1) kind else 0
  rw [he, hmask]

private theorem mixedRankValue_abs_le {D : Trial} {q : Level} (A : ConnectedAppends D 2)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) (kind : MixedRankTest)
    (u : A.FirstChoice) (v : A.SecondChoice u) : |mixedRankValue A q kind u v| ≤ 48 := by
  let X := A.summand u v
  have hc := scalarCumulant_abs_leV4 D Marked.normalizedRowLawsV3.1 clock mass X 0 1
  have bound (f : ℝ) (h : |f| ≤ 8) : |scalarSourceCumulant D X 0 1 * f| ≤ 48 := by
    rw [abs_mul]
    exact (mul_le_mul hc h (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [mixedRankValue_eq A clock]
  split_ifs
  · cases kind with
    | fresh =>
      change |pairPayment D clock X.history.original (X.pair 0 1)| ≤ 48
      rw [pairPayment_summand]
      exact bound _ ((Marked.physicalSourceMoment_one_abs_le_four D X 0 1).trans (by norm_num))
    | original =>
      change |pairPayment D clock X.history.original (X.pair 0 1)| ≤ 48
      rw [pairPayment_summand]
      exact bound _ ((Marked.physicalSourceMoment_one_abs_le_four D X 0 1).trans (by norm_num))
    | part part =>
      change |pairCumulant (X.pair 0 1)
          (spinLaw (responseScalarRow D) (imageSchedule D clock X.history.original)) *
          mixedMomentOnTree D X.history.original (X.pair 0 1) part| ≤ 48
      rw [scalar_summand clock X]
      exact bound _ (mixedMomentOnTree_abs_le D X.history.original (X.pair 0 1) part)
  · norm_num

private theorem mixedRankValue_integrable {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) (kind : MixedRankTest) :
    singleForkRankedIntegrableV4 A.val (mixedRankValue A.val q kind) := by
  let read : MixedRank.RetimedRead A.val := {
    value := mixedRankValue A.val q kind
    onSchedule := fun X => mixedRankOnSchedule D clock X kind
    measurable_onSchedule := fun X e he => measurable_mixedRankOnSchedule D clock mass X kind e he
    transport := mixedRank_retimed A kind clock mass
    bound := 48
    bound_nonneg := by norm_num
    abs_le := mixedRankValue_abs_le A.val clock mass kind }
  exact MixedRank.retimedRead_integrable A.val read

public theorem singleForkMixedRankedSections_fromNativeRows : SingleForkMixedRankedSectionsV4Statement := by
  intro D K tag htag hD S q _hq
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact Marked.trialVarianceTransportV4 D K .hard hD
    | middle => exact Marked.trialVarianceTransportV4 D K .middle hD
  let A := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  exact ⟨mixedRankValue_integrable A clock mass .fresh, mixedRankValue_integrable A clock mass .original,
    fun p => mixedRankValue_integrable A clock mass (.part p)⟩

public theorem singleForkMixedPrice_fromNativeRankedSections
    (prefixes : SingleForkMixedPrefixesV4Statement)
    (oneThermal : SingleForkMixedOneThermalV4Statement)
    (twoThermals : SingleForkMixedTwoThermalsV4Statement) : SingleForkMixedPriceV4Statement :=
  singleForkMixedPriceV4_of_parts singleForkMixedRankedSections_fromNativeRows prefixes oneThermal twoThermals

end SKUpper.Route
