module
public import SKUpper.Statements.III.SingleForkNearCurvatureV2
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Assemblies.III.SingleForkNearThermalV5
public import SKUpper.Assemblies.III.OriginalThermalForkLawV6
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
public import SKUpper.Assemblies.III.SingleForkRawParityV4
public import SKUpper.Assemblies.III.SingleForkRestoredBindingV4
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.SingleForkMixedPartsV4
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Native.PhysicalSummandForkMarginals

import SKUpper.Marked.GenealogyShared

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon FiniteTerminalGenealogy
  QuantitativePaper QuantitativeFollowup
open SKUpper.Marked (RawSample)
open scoped Classical ENNReal

namespace SKUpper

open private replicaLaw_map_thermalForkV6 from SKUpper.Assemblies.III.OriginalThermalSquaresV6
open private enteringSelf_physicalLawForkEntrance from SKUpper.Native.PhysicalSummandForkMarginals
open private replica_overlap_mean_ae sourcePrefactor_bound within_move_integral_mask
  from SKUpper.Assemblies.III.SingleForkRawParityV4
open private scalarCumulant_abs_leV4 from SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
open private connectedIntegral_sum_of_sections firstPart secondPart pairProduct_integrable measurable_enteringSelf abs_physicalPairPart_le
  partMoment_sum measurable_physicalPairPart enteringSelf_bounds from SKUpper.Assemblies.III.SingleForkMixedPartsV4

private theorem legalMove_unranked_carried {D : Trial} {k : ℕ} {H : HistoryTree k}
    {F : AddressedSource D H} (hF : CanonicalAppendGeometry F)
    (u : WithinMove H.vertices k) (hu : singleForkLegalMoveV4 D H u)
    {m : HistoryMark (u.apply F).after.vertices}
    (hm : m ∈ (u.apply F).after.marks) (hr : m.rank = none) :
    ∃ a ∈ H.marks, a.rank = none ∧ (u.apply F).keep.vertex a.vertex = m.vertex := by
  have newRank (n : ℕ) (i : Fin ((u.apply F).after.vertices + 1)) (b : AddressChoice H.vertices)
      (a : HistoryMark (u.apply F).after.vertices) (ha : a ∈ newChoiceMark n i b) :
      a.rank ≠ none := by
    rcases b with j | ⟨j,w⟩
    · simp [newChoiceMark] at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact Option.some_ne_none _
  have layout :
      ∃ L, AppendMarks (u.apply F) L ∧ ∀ a ∈ L, a.rank ≠ none := by
    cases u with
    | oldPair i j h => exact ⟨[], (hF.1 i j h).2.2.2, by simp⟩
    | oldFresh i b =>
      obtain ⟨v, _, _, _, _, h⟩ := hF.2.1 i b hu
      exact ⟨_, h, newRank _ _ _⟩
    | separate b c =>
      obtain ⟨v, w, _, _, _, _, _, _, h⟩ := hF.2.2.1 b c hu.1 hu.2
      exact ⟨_, h, fun a ha => (List.mem_append.mp ha).elim (newRank _ _ _ a) (newRank _ _ _ a)⟩
    | same b =>
      obtain ⟨v, _, _, _, _, _, h⟩ := hF.2.2.2.1 b hu
      exact ⟨_, h, newRank _ _ _⟩
    | branch b w =>
      obtain ⟨v, z, _, _, _, _, _, _, _, _, _, h⟩ := hF.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
      refine ⟨_, h, fun a ha => (List.mem_append.mp ha).elim (newRank _ _ _ a) ?_⟩
      intro hz
      obtain rfl := List.mem_singleton.mp hz
      exact Option.some_ne_none _
  obtain ⟨L, hL, hn⟩ := layout
  rw [hL.2] at hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((List.mem_append.mp hm).resolve_right (fun h => hn m h hr))
  exact ⟨a, ha, hr, rfl⟩

private theorem originalOrigin_unranked {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k)
    (h : H.testedOrigin ab = .earlier ∨ H.testedOrigin ab = .later) :
    ∃ m ∈ H.marks, m.rank = none ∧ m.vertex = H.testedVertex ab := by
  unfold HistoryTree.testedOrigin at h
  cases hm : H.marks.find? (fun m => decide (m.vertex = H.testedVertex ab)) with
  | none => simp [hm] at h
  | some m =>
    cases hr : m.rank with
    | some w => simp [hm, hr] at h
    | none => exact ⟨m, List.mem_of_find?_eq_some hm, hr,
        of_decide_eq_true (List.find?_some (p := fun a : HistoryMark H.vertices =>
          decide (a.vertex = H.testedVertex ab)) hm)⟩

private theorem singleFork_taggedVertex_eq {D : Trial} {q : Level} (A : singleForkAppendsChoice D q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : singleForkLegalMoveV4 D A.val.base u)
    (hv : singleForkLegalMoveV4 D (u.apply A.val.first).after v)
    (h : singleForkTaggedV4 q (A.val.summand u v)) :
    let X := A.val.summand u v
    X.history.testedVertex X.first = X.history.testedVertex X.second := by
  intro X
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have carried (ab) (hab : atOriginalTag X.history ab q) :
      ∃ m ∈ A.val.base.marks, V.keep.vertex (U.keep.vertex m.vertex) = X.history.testedVertex ab := by
    obtain ⟨m, hm, hr, hvertex⟩ := originalOrigin_unranked X.history ab hab.2
    obtain ⟨n, hn, hnr, hvn⟩ := legalMove_unranked_carried (A.val.secondGeometry u) v hv hm hr
    obtain ⟨a, ha, _, hva⟩ := legalMove_unranked_carried A.val.firstGeometry u hu hn hnr
    exact ⟨a, ha, (congrArg V.keep.vertex hva).trans (hvn.trans hvertex)⟩
  obtain ⟨a, ha, h₁⟩ := carried X.first h.1
  obtain ⟨b, hb, h₂⟩ := carried X.second h.2
  have haName := A.val.base.marksBelow a ha
  have hbName := A.val.base.marksBelow b hb
  rw [A.property.2.2] at haName hbName
  rw [← h₁, ← h₂, A.val.base.marksNamed a ha b hb (by omega)]

private theorem prefix_commonFieldPath {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (p : List FieldStep) :
    p <+: commonFieldPath T a b ↔ p <+: terminalNode T a ∧ p <+: terminalNode T b := by
  induction T generalizing p with
  | leaf => simp [commonFieldPath, terminalNode]
  | advance T ih =>
    cases p with
    | nil => simp
    | cons step tail =>
      cases step <;> simp [commonFieldPath, terminalNode, List.cons_prefix_cons, ih]
  | fork T U ihT ihU =>
    cases p with
    | nil => simp
    | cons step tail =>
      cases step <;> cases a <;> cases b <;>
        simp [commonFieldPath, terminalNode, List.cons_prefix_cons, ihT, ihU]

private theorem singleFork_taggedEntry_ae {D : Trial} {H : HistoryTree 2}
    (X : ConnectedSummand H) {q : Level}
    (h : singleForkTaggedV4 q X)
    (hv : X.history.testedVertex X.first = X.history.testedVertex X.second) :
    ∀ᵐ y ∂physicalSummandLaw D X 0 1, y.2.2 1 = y.2.2 2 := by
  let G := X.history.original
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 0 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 0, X.original 1)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : RawSample D.N G.tree → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong (physicalRow D) G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong _ G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  have hfield (i : Fin 3) : Measurable (fun y : ObservedTreeSample D.N X.arity 3 => y.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have hle : q ≤ pairMeet G (X.first.1, X.second.1) := by
    let p := commonFieldPath G.tree (G.labels X.first.1) (G.labels X.first.2)
    let r := commonFieldPath G.tree (G.labels X.second.1) (G.labels X.second.2)
    have hp := Marked.fieldNodeDepth_commonFieldPathV3 G.tree (G.labels X.first.1) (G.labels X.first.2)
    have hr := Marked.fieldNodeDepth_commonFieldPathV3 G.tree (G.labels X.second.1) (G.labels X.second.2)
    have hpq : (X.history.contraction.point p).2 = q :=
      (X.history.contraction.location _ _ hp).2.trans h.1.1
    have hrq : (X.history.contraction.point r).2 = q :=
      (X.history.contraction.location _ _ hr).2.trans h.2.1
    obtain ⟨c, a, b, d, ha, hb, hd, hq, _⟩ := X.history.contraction.zeroOnly _ _ _ _ hp hr
      (Prod.ext hv (hpq.trans hrq.symm))
    have hca : c <+: terminalNode G.tree (G.labels X.first.1) :=
      ((prefix_commonFieldPath _ _ _ _).mp ⟨a, ha.symm⟩).1
    have hcb : c <+: terminalNode G.tree (G.labels X.second.1) :=
      ((prefix_commonFieldPath _ _ _ _).mp ⟨b, hb.symm⟩).1
    obtain ⟨tail, ht⟩ := (prefix_commonFieldPath _ _ _ _).mpr ⟨hca, hcb⟩
    have hcross := Marked.fieldNodeDepth_commonFieldPathV3 G.tree (G.labels X.first.1) (G.labels X.second.1)
    rw [← ht] at hcross
    obtain ⟨e, he, hle⟩ := Marked.fieldNodeDepth_prefix G.tree c tail hcross
    rw [hd] at he
    have hed : d = e := Option.some.inj he
    exact (h.1.1.symm.trans hq.symm).le.trans (G.schedule.1 (hed.symm ▸ hle))
  change ∀ᵐ y ∂(rawLaw (physicalRow D) G.level G.tree).map read,
    y.2.2 1 = y.2.2 2
  refine (ae_map_iff hread.aemeasurable (measurableSet_eq_fun (hfield 1) (hfield 2))).2
    (.of_forall fun y => ?_)
  change fieldAlong (physicalRow D) G.level G.tree (G.labels X.first.1) 0 y.2
      (pairMeet G X.first) = fieldAlong (physicalRow D) G.level G.tree (G.labels X.second.1) 0 y.2
      (pairMeet G X.second)
  rw [h.1.1, h.2.1]
  exact fieldAlong_agree_before_meet _ G.level G.schedule.1 G.tree _ _ 0 y.2 q hle

private theorem singleFork_thermal_centered {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {H : HistoryTree 2}
    (X : ConnectedSummand H) (slot : Fin 3)
    (hne : (X.pair 0 1 slot).1 ≠ (X.pair 0 1 slot).2)
    (W : RowEntrance D.N → ℝ) (hW : Measurable W) {M : ℝ} (hb : ∀ p, |W p| ≤ M) :
    let ab := X.pair 0 1 slot
    (∫ y, W (y.1, y.2.2 slot) *
        physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 slot) .thermal
      ∂physicalSummandLaw D X 0 1) = 0 := by
  intro ab
  let q := pairMeet X.history.original ab
  let read : ObservedTreeSample D.N X.arity 3 → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1, y.2.2 slot), y.2.1 ab.1, y.2.1 ab.2)
  have hread : Measurable read :=
    (measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply ab.2).comp measurable_snd.fst))
  let ov (p : Configuration D.N × Configuration D.N) := overlap D.N p.1 p.2
  let F : RowEntrance D.N × (Configuration D.N × Configuration D.N) → ℝ := fun y =>
    W y.1 * (ov y.2 - enteringSelf D q y.1.1 y.1.2)
  have hF : Measurable F := (hW.comp measurable_fst).mul
    (((measurable_of_finite ov).comp measurable_snd).sub ((measurable_enteringSelf D q).comp measurable_fst))
  let e := physicalLawForkEntrance D q
  let r : Sample D × (Configuration D.N × Configuration D.N) →
      RowEntrance D.N × (Configuration D.N × Configuration D.N) := fun y => (e y.1, y.2)
  have hr : Measurable r := ((measurable_physicalLawForkEntrance D q).comp measurable_fst).prodMk
    measurable_snd
  let Q := physicalLaw D
  let κ := terminalKernel D q
  let _ : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov _ _ _ _ (oldTimeBound D) q
  have hI : Integrable (F ∘ r) (Q ⊗ₘ (κ ×ₖ κ)) := by
    apply (integrable_const (M * 2)).mono' (hF.comp hr).aestronglyMeasurable
    refine .of_forall fun y => ?_
    change ‖W (e y.1) * (ov y.2 - enteringSelf D q (e y.1).1 (e y.1).2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    have hOv := abs_vectorOverlap_le_one D.positiveSize y.2.1 y.2.2
    have hSelf := enteringSelf_bounds D q (e y.1).1 (e y.1).2
    have hR : |ov y.2 - enteringSelf D q (e y.1).1 (e y.1).2| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hSelf.1]
      simpa only [one_add_one_eq_two] using add_le_add hOv hSelf.2
    exact mul_le_mul (hb (e y.1)) hR (abs_nonneg _) ((abs_nonneg _).trans (hb (e y.1)))
  calc
    _ = ∫ y, F y ∂(physicalSummandLaw D X 0 1).map read :=
      (integral_map hread.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(replicaLaw D q).map r := by
      rw [physicalSummand_map_thermalForkV6 domain hρ X 0 1 slot hne, replicaLaw_map_thermalForkV6]
    _ = 0 := by
      rw [integral_map hr.aemeasurable hF.aestronglyMeasurable]
      change (∫ y, (F ∘ r) y ∂Q ⊗ₘ (κ ×ₖ κ)) = 0
      rw [Measure.integral_compProd hI]
      apply integral_eq_zero_of_ae
      filter_upwards [replica_overlap_mean_ae D hρ q] with p hO
      change (∫ z, W (e p) * (ov z - enteringSelf D q (e p).1 (e p).2) ∂(κ ×ₖ κ) p) = 0
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hO,
        integral_const, probReal_univ, smul_eq_mul, one_mul, enteringSelf_physicalLawForkEntrance D q,
        sub_self, mul_zero]

private theorem singleFork_summand_gap {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {q : Level}
    (A : singleForkAppendsChoice D q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : singleForkLegalMoveV4 D A.val.base u)
    (hv : singleForkLegalMoveV4 D (u.apply A.val.first).after v)
    (h : singleForkTaggedV4 q (A.val.summand u v)) :
    let X := A.val.summand u v
    |physicalSourceMoment D X 0 1 (fun _ => 1) - singleForkPhysicalPrefixProduct D X| ≤
      physicalThermalSquare D q := by
  intro X
  let μ := physicalSummandLaw D X 0 1
  let G := X.history.original
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _
    ((Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  have hne₁ : X.first.1 ≠ X.first.2 :=
    fun e => (u.apply A.val.first).distinct ((v.apply (A.val.second u)).keep.spin_injective e)
  have hne₂ : X.second.1 ≠ X.second.2 := (v.apply (A.val.second u)).distinct
  have hsame := singleFork_taggedEntry_ae (D := D) X h (singleFork_taggedVertex_eq A u v hu hv h)
  have hm₁ : pairMeet G X.first = q := h.1.1
  have hm₂ : pairMeet G X.second = q := h.2.1
  dsimp only [G] at hm₁ hm₂
  let W (p : RowEntrance D.N) := enteringSelf D q p.1 p.2 - expectedSelfOverlap D q
  have hW : Measurable W := (measurable_enteringSelf D q).sub_const _
  have hWb (p : RowEntrance D.N) : |W p| ≤ 2 := by
    simpa only [physicalPairPart, hm₁, W] using
      abs_physicalPairPart_le D X.history.original X.first p.1 (fun _ => fun _ => default) p.2 .prefix
  have hzero₁ := singleFork_thermal_centered domain hρ X 1 hne₁ W hW hWb
  have hzero₂ := singleFork_thermal_centered domain hρ X 2 hne₂ W hW hWb
  have h₁ : (∫ y, firstPart D X .prefix y * secondPart D X .thermal y ∂μ) = 0 := by
    refine (integral_congr_ae ?_).trans hzero₂
    filter_upwards [hsame] with y hy
    change firstPart D X .prefix y * secondPart D X .thermal y =
      W (y.1, y.2.2 2) * secondPart D X .thermal y
    simp only [firstPart, physicalPairPart, hm₁, W, hy]
  have h₂ : (∫ y, firstPart D X .thermal y * secondPart D X .prefix y ∂μ) = 0 := by
    refine (integral_congr_ae ?_).trans hzero₁
    filter_upwards [hsame] with y hy
    change firstPart D X .thermal y * secondPart D X .prefix y =
      W (y.1, y.2.2 1) * firstPart D X .thermal y
    rw [mul_comm]
    simp only [secondPart, physicalPairPart, hm₂, W, hy]
  have mixed : singleForkPartMomentV4 D X .oneThermal = 0 := by
    change (∫ y, firstPart D X .prefix y * secondPart D X .thermal y +
      firstPart D X .thermal y * secondPart D X .prefix y ∂μ) = 0
    rw [integral_add (pairProduct_integrable D X .prefix .thermal)
      (pairProduct_integrable D X .thermal .prefix), h₁, h₂, add_zero]
  rw [partMoment_sum, mixed, zero_add,
    show singleForkPartMomentV4 D X .bothPrefixes = singleForkPhysicalPrefixProduct D X from rfl,
    add_sub_cancel_left]
  let t := firstPart D X .thermal
  let s := secondPart D X .thermal
  have hsq₁ : (∫ y, t y ^ 2 ∂μ) = physicalThermalSquare D q :=
    (physicalSummand_thermalSquare_eqV6 domain hρ X 0 1 1 hne₁).trans (congrArg _ hm₁)
  have hsq₂ : (∫ y, s y ^ 2 ∂μ) = physicalThermalSquare D q :=
    (physicalSummand_thermalSquare_eqV6 domain hρ X 0 1 2 hne₂).trans (congrArg _ hm₂)
  have ht : Integrable (fun y => t y ^ 2) μ := by
    refine ((integrable_const (4 : ℝ)).mono' ?_ (.of_forall fun y => ?_))
    · exact ((measurable_physicalPairPart D G X.first 1 .thermal).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_physicalPairPart_le D G X.first
        y.1 y.2.1 (y.2.2 1) .thermal) 2).trans_eq (by norm_num)
  have hs : Integrable (fun y => s y ^ 2) μ := by
    refine ((integrable_const (4 : ℝ)).mono' ?_ (.of_forall fun y => ?_))
    · exact ((measurable_physicalPairPart D G X.second 2 .thermal).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_physicalPairPart_le D G X.second
        y.1 y.2.1 (y.2.2 2) .thermal) 2).trans_eq (by norm_num)
  change |∫ y, t y * s y ∂μ| ≤ _
  calc
    _ ≤ ∫ y, |t y * s y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (1 / 2 : ℝ) * (t y ^ 2 + s y ^ 2) ∂μ := by
      refine integral_mono (pairProduct_integrable D X .thermal .thermal).abs
        ((ht.add hs).const_mul _) fun y => ?_
      rw [abs_mul]
      nlinarith only [sq_nonneg (|t y| - |s y|), sq_abs (t y), sq_abs (s y)]
    _ = _ := by rw [integral_const_mul, integral_add ht hs, hsq₁, hsq₂]; ring

private theorem singleFork_append_abs_le {D : Trial} (A : ConnectedAppends D 2)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ u v, singleForkLegalMoveV4 D A.base u →
      singleForkLegalMoveV4 D (u.apply A.first).after v → |F u v| ≤ M) :
    |A.integral F| ≤ 21 * 73 * M := by
  have outer {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (f : WithinMove H.vertices k → ℝ)
      (B : ℝ) (hB : 0 ≤ B) (hf : ∀ u, singleForkLegalMoveV4 D H u → |f u| ≤ B) :
      |withinMoveIntegral (D := D) H f| ≤ (4 * (k : ℝ)^2 + 2 * k + 1) * B := by
    rw [within_move_integral_mask H hk f]
    apply Marked.withinMoveIntegral_abs_le H hk _ B hB
    intro u
    by_cases hu : singleForkLegalMoveV4 D H u
    · simpa only [ite_eq_left hu] using hf u hu
    · simpa only [ite_eq_right hu, abs_zero] using hB
  have hOuter :
      |A.integral F| ≤ (4 * (2 : ℝ)^2 + 2 * 2 + 1) * (73 * M) := by
    unfold ConnectedAppends.integral
    refine outer A.base (by decide) _ _ (by positivity) fun u hu => ?_
    let U := u.apply A.first
    have hpos : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
    have hUp : (U.arity : ℝ) ≤ 4 := by exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg U.arity) hUp 2
    exact (outer U.after hpos _ _ hM (fun v hv => hF u v hu hv)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hUp, hsq]) hM)
  convert hOuter using 1
  ring

namespace W.K_III_7_2_twice_original_thermal_V5_5f2b61ead733

@[expose] public def taggedPrefixTest {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if singleForkTaggedV4 q X then
    scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X
  else 0

@[expose] public def taggedGapTest {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  singleForkOriginalRankedTestV4 A q u v - taggedPrefixTest A q u v

private theorem taggedGapIntegral_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {q : Level} (A : singleForkAppendsChoice D q) :
    |A.val.integral (taggedGapTest A.val q)| ≤ 21 * 73 * (6 * physicalThermalSquare D q) := by
  have hb : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  refine singleFork_append_abs_le A.val _ (by positivity) fun u v hu hv => ?_
  let X := A.val.summand u v
  change |(if singleForkTaggedV4 q X then singleForkRawTestV4 (D := D) X else 0) -
    (if singleForkTaggedV4 q X then
      scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X else 0)| ≤ _
  by_cases ht : singleForkTaggedV4 q X
  · rw [ite_eq_left ht, ite_eq_left ht, singleForkRawTestV4, ← mul_sub, abs_mul]
    exact mul_le_mul (scalarCumulant_abs_leV4 D Marked.normalizedRowLawsV3.1 clock mass X 0 1)
      (singleFork_summand_gap domain clock.1.1 A u v hu hv ht) (abs_nonneg _) (by norm_num)
  · simp only [ite_eq_right ht, sub_zero, abs_zero]
    positivity

set_option maxHeartbeats 700000 in

public theorem pointwise_of_rankedSections (transport : VarianceMapTransportStatement)
    (sections : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
      SectionFive D K tag → ∀ (B : SingleForkRestoredBindingV4 D),
        ∀ᵐ q ∂(freeMeasure D).restrict physicalInterior,
          let A := B.source.appends q
          singleForkRankedIntegrableV4 A (taggedPrefixTest A q) ∧
            singleForkRankedIntegrableV4 A (taggedGapTest A q)) :
    SingleForkTaggedThermalPointwiseV5Statement := by
  intro β hβ
  have hβpos : 0 < β := by linarith
  refine ⟨(β ^ 4 / 8) * (21 * 73 * 6), by positivity, 2, ?_⟩
  intro D K tag heq _ htag hD B
  have hdom : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
  have ⟨clock, mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := transport D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h
    | middle => exact h
  filter_upwards [sections D K tag htag hD B] with q hsections
  let A := B.source.appends q
  let P := taggedPrefixTest A q
  let R := taggedGapTest A q
  let test (i : Fin 2) : (u : A.FirstChoice) → A.SecondChoice u → ℝ := ![P, R] i
  have hi (i : Fin 2) : singleForkRankedIntegrableV4 A (test i) := by
    fin_cases i
    · exact hsections.1
    · exact hsections.2
  have hlin := connectedIntegral_sum_of_sections A hi
    (f := singleForkOriginalRankedTestV4 A q) (fun u v => by
      simp only [Fin.sum_univ_two, test, Matrix.cons_val_zero, Matrix.cons_val_one, R, taggedGapTest, P]
      ring)
  have hlinear : A.integral (singleForkOriginalRankedTestV4 A q) = A.integral P + A.integral R := by
    simpa only [Fin.sum_univ_two, test, Matrix.cons_val_zero, Matrix.cons_val_one] using hlin
  have hbound := taggedGapIntegral_abs_le hdom clock mass
    (Marked.singleForkRealizedAppendsV4 q B.source.choices B.source.realized)
  change |A.integral R| ≤ _ at hbound
  have hraw : B.source.bothOriginal q =
      sourcePrefactor D false * A.integral (singleForkOriginalRankedTestV4 A q) := rfl
  have hprefix : B.source.taggedPrefix q = sourcePrefactor D false * A.integral P := by
    unfold SingleForkRealizedSourceV4.taggedPrefix singleForkTaggedPrefixWith
    apply congrArg (sourcePrefactor D false * ·)
    apply congrArg A.integral
    funext u v
    dsimp only [P, taggedPrefixTest]
    by_cases h : singleForkTaggedV4 q (A.summand u v)
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  rw [hraw, hprefix, ← mul_sub, hlinear, add_sub_cancel_left, abs_mul]
  calc
    _ ≤ (D.β ^ 4 / 8) * (21 * 73 * (6 * physicalThermalSquare D q)) :=
      mul_le_mul (sourcePrefactor_bound D) hbound (abs_nonneg _) (by positivity)
    _ = _ := by rw [heq]; ring

end W.K_III_7_2_twice_original_thermal_V5_5f2b61ead733
end SKUpper
