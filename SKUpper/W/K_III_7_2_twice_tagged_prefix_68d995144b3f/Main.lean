module
public import SKUpper.Definitions.Grafts
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.RetainedStemLaw
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.III.SingleForkNearCurvatureV2
import SKUpper.Marked.ClusterExitGeometry
import SKUpper.Marked.GenealogyObservations
import SKUpper.Marked.GenealogyAttach
import SKUpper.Marked.Potential
import SKUpper.Marked.EndpointSemigroup
import QuantitativePaper.VectorDiagonalProjection
import QuantitativeFollowup.StandardSKOffDiagonalRecursion
import QuantitativeFollowup.AnisotropicFiniteMeasureAgreement
import QuantitativePaper.VectorBrownianIncrements
import SKUpper.Marked.ComparisonRootGrid
import FRSB.PotentialMeasureContinuity
import FRSB.CDFMeasureExt
import Paper.ParisiSchemeMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import HexagonPaper.EdgeLikelihoodPathKernelEndpoint
import FourPapersCommon.BrownianClockRescaling
import SKUpper.Marked.ScheduledRecords
import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open FourPapersCommon QuantitativePaper
open scoped Classical BigOperators
namespace SKUpper

private theorem singleForkPhysicalPrefixProduct_eq_variance_of_map (D : Trial) (q : Level)
    {H : HistoryTree 2} (X : ConnectedSummand H) :
    let r := fun y : ObservedTreeSample D.N X.arity 3 =>
      (physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix,
       physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix)
    let n := fun z : Sample D => (centeredSelf D q z, centeredSelf D q z)
    AEMeasurable r (physicalSummandLaw D X 0 1) →
    (physicalSummandLaw D X 0 1).map r = (physicalLaw D).map n →
    singleForkPhysicalPrefixProduct D X = singleForkPrefixVariance D q := by
  let r := fun y : ObservedTreeSample D.N X.arity 3 =>
    (physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix,
     physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix)
  let n := fun z : Sample D => (centeredSelf D q z, centeredSelf D q z)
  let P := physicalSummandLaw D X 0 1
  change AEMeasurable r P → P.map r = (physicalLaw D).map n → _
  intro hr hlaw
  let F := fun v : ℝ × ℝ => v.1 * v.2
  have hF : Measurable F := measurable_fst.mul measurable_snd
  have hj := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap
    (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun _ : Sample D => q) := measurable_const
  have hpair : Measurable (fun z : Sample D => (q, z)) := hq.prodMk measurable_id
  have hbase : Measurable (fun z : Sample D =>
      QuantitativeFollowup.vectorCenteredSelfOverlap
        D.profile.val D.β (oldTime D) (oldTimeBound D) q z) := by
    have heq : (Function.uncurry (QuantitativeFollowup.vectorCenteredSelfOverlap
        D.profile.val D.β (oldTime D) (oldTimeBound D)) ∘ (fun z : Sample D => (q,z))) =
        (fun z => QuantitativeFollowup.vectorCenteredSelfOverlap
          D.profile.val D.β (oldTime D) (oldTimeBound D) q z) := rfl
    rw [← heq]
    exact hj.comp hpair
  have hZ : Measurable (centeredSelf D q) := by
    have hc : Measurable (fun _ : Sample D => (q : ℝ) - expectedSelfOverlap D q) :=
      measurable_const
    have hh := hbase.add hc
    convert hh using 1
    funext z
    simp [centeredSelf, selfOverlap, QuantitativeFollowup.vectorCenteredSelfOverlap]
  have hn : Measurable n := hZ.prodMk hZ
  calc
    singleForkPhysicalPrefixProduct D X = ∫ y, F (r y) ∂P := rfl
    _ = ∫ v, F v ∂P.map r := (integral_map hr hF.aestronglyMeasurable).symm
    _ = ∫ v, F v ∂(physicalLaw D).map n := by rw [hlaw]
    _ = ∫ z, F (n z) ∂physicalLaw D := integral_map hn.aemeasurable hF.aestronglyMeasurable
    _ = singleForkPrefixVariance D q := by simp only [F, n, singleForkPrefixVariance, pow_two]

private theorem withinMoveIntegral_const_mul {D : Trial} {k : ℕ} (H : HistoryTree k) (c : ℝ)
    (F : WithinMove H.vertices k → ℝ) :
    withinMoveIntegral (D := D) H (fun w => c * F w) =
      c * withinMoveIntegral (D := D) H F := by
  unfold withinMoveIntegral rankedSourceEvaluation
  have hsame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * (c * F (WithinMove.same a))
      ∂addressRankMeasure D H.skeleton) =
      c * ∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (WithinMove.same a)
        ∂addressRankMeasure D H.skeleton := by
    rw [← integral_const_mul]
    congr 1
    funext a
    ring
  simp only [integral_const_mul, integral_zero, Finset.mul_sum, mul_add, mul_sub, mul_ite,
    mul_dite, mul_zero]
  rw [hsame]
  ring_nf

private theorem connectedAppends_integral_const_mul {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (c : ℝ)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) :
    A.integral (fun u v => c * F u v) = c * A.integral F := by
  unfold ConnectedAppends.integral
  simp only [withinMoveIntegral_const_mul]

private def centeredEntering (D : Trial) (q : Level)
    (z : Couplings D.N × (Fin D.N → ℝ)) : ℝ :=
  enteringSelf D q z.1 z.2 - expectedSelfOverlap D q

private theorem measurable_centeredEntering (D : Trial) (q : Level) :
    Measurable (centeredEntering D q) := by
  let e : Couplings D.N × (Fin D.N → ℝ) → Level × VectorParameter D.N :=
    fun z => (q, (z.1, 0), WithLp.toLp 2 z.2)
  have he : Measurable e := measurable_const.prodMk
    ((measurable_fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 (Fin D.N → ℝ)).comp measurable_snd))
  let g := (fun z : Level × VectorParameter D.N =>
    vectorMeasureGradient D.profile.val D.β (oldTime D) z.1 z.2.1 z.2.2) ∘ e
  have hg : Measurable g :=
    (measurable_vectorMeasureGradient D.profile.val D.β (oldTime D) (oldTimeBound D)).comp he
  have hsum : Measurable (fun z => ∑ i : Fin D.N, (g z i)^2) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin D.N → ℝ))).comp
      hg).pow_const 2
  exact (hsum.div_const (D.N : ℝ)).sub measurable_const

private def nativeEnteringState (D : Trial) (q : Level) (z : Sample D) :
    Couplings D.N × (Fin D.N → ℝ) :=
  (z.1.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal z.1))

private theorem centeredEntering_native (D : Trial) (q : Level) (z : Sample D) :
    centeredEntering D q (nativeEnteringState D q z) = centeredSelf D q z := by
  unfold centeredEntering enteringSelf centeredSelf selfOverlap
    QuantitativeFollowup.vectorSelfOverlap vectorMeasureSpinMean nativeEnteringState
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [WithLp.toLp_ofLp]
  rw [← vectorMeasureGradient_diagonal_shift D.profile.val D.β (oldTime D) (oldTimeBound D)]

private theorem measurable_centeredSelf_joint (D : Trial) :
    Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) := by
  have hj := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap
    (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hm : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _).measurable
  have heq (z : Level × Sample D) : centeredSelf D z.1 z.2 =
      Function.uncurry (QuantitativeFollowup.vectorCenteredSelfOverlap
        D.profile.val D.β (oldTime D) (oldTimeBound D)) z +
        ((z.1 : ℝ) - expectedSelfOverlap D z.1) := by
    change selfOverlap D z.1 z.2 - expectedSelfOverlap D z.1 =
      selfOverlap D z.1 z.2 - (z.1 : ℝ) + ((z.1 : ℝ) - expectedSelfOverlap D z.1)
    ring
  simp_rw [heq]
  exact hj.add ((measurable_subtype_coe.comp measurable_fst).sub (hm.comp measurable_fst))

private theorem measurable_singleForkPrefixVariance (D : Trial) :
    Measurable (singleForkPrefixVariance D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact ((measurable_centeredSelf_joint D).pow_const 2).stronglyMeasurable.integral_prod_right.measurable

private theorem ancestry_of_ascend {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v+1)} {n : ℕ} (h : ascend T b n = a) : onAncestry T a b := by
  by_cases hn : n ≤ v
  · exact ⟨n, hn, h⟩
  have hb := b.isLt
  exact ⟨v, le_rfl, (T.ascend_eq_root b v (by omega)).trans
    ((T.ascend_eq_root b n (by omega)).symm.trans h)⟩

private theorem ascend_from_parent {v k : ℕ} (T : MarkedSkeleton v k)
    (a : Fin (v+1)) (n : ℕ) : ascend T a (n+1) = ascend T (T.parent a) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.parent ih

private theorem ascend_level_le {v k : ℕ} (T : MarkedSkeleton v k)
    (a : Fin (v+1)) (n : ℕ) : T.level (ascend T a n) ≤ T.level a := by
  have hp (b : Fin (v+1)) : T.level (T.parent b) ≤ T.level b := by
    by_cases h : b = 0
    · simp [h, T.rootParent]
    · exact (T.parentEarlier b h).2.le
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (hp _).trans ih

private theorem ancestry_level_lt {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v+1)} (h : onAncestry T a b) (hne : a ≠ b) : T.level a < T.level b := by
  obtain ⟨n, _, hn⟩ := h
  have hb : b ≠ 0 := by
    intro hb
    subst b
    exact hne ((T.ascend_eq_root 0 n (by simp)).symm.trans hn).symm
  cases n with
  | zero => exact (hne hn.symm).elim
  | succ n =>
    rw [ascend_from_parent] at hn
    exact (hn ▸ ascend_level_le T (T.parent b) n).trans_lt (T.parentEarlier b hb).2

private theorem ancestry_iff_vertex_meet {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : Fin (v+1)) :
    onAncestry T a b ↔ addressMeet T (a, T.level a) (b, T.level b) = T.level a := by
  by_cases e : a = b
  · subst b
    simp only [addressMeet, ite_true, min_self, iff_true]
    exact ⟨0, Nat.zero_le _, rfl⟩
  by_cases h : onAncestry T a b
  · simp [addressMeet, e, h]
  by_cases h' : onAncestry T b a
  · simp [addressMeet, e, h, h', (ancestry_level_lt T h' (Ne.symm e)).ne]
  have ha : a ≠ 0 := fun ha => h (ancestry_of_ascend T (a := a) (b := b)
    ((T.ascend_eq_root b b.val le_rfl).trans ha.symm))
  let C : Set ℝ := {r | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}
  have h0 : (0 : ℝ) ∈ C := ⟨0, ancestry_of_ascend T (T.ascend_eq_root a a.val le_rfl),
    ancestry_of_ascend T (T.ascend_eq_root b b.val le_rfl), by rw [T.rootLevel]; rfl⟩
  have hC : ∀ r ∈ C, r ≤ (T.level (T.parent a) : ℝ) := by
    rintro r ⟨i, hi, hj, rfl⟩
    obtain ⟨n, _, hn⟩ := hi
    cases n with
    | zero =>
      change a = i at hn
      subst i
      exact (h hj).elim
    | succ n =>
      rw [ascend_from_parent] at hn
      exact hn ▸ ascend_level_le T (T.parent a) n
  have hs := csSup_le ⟨0, h0⟩ hC
  have hmem : sSup C ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup ⟨_, hC⟩ h0, hs.trans (T.level (T.parent a)).property.2⟩
  have hlt : sSup C < (T.level a : ℝ) := hs.trans_lt (T.parentEarlier a ha).2
  simp only [h, addressMeet, e, h', ite_false, false_iff]
  change projIcc 0 1 (by norm_num) (sSup C) ≠ T.level a
  rw [projIcc_of_mem _ hmem]
  exact fun he => hlt.ne (congrArg Subtype.val he)

private theorem keeps_vertex_ancestry {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (K : KeepsHistory H J) {a b : Fin (H.vertices+1)} (h : onAncestry H.skeleton a b) :
    onAncestry J.skeleton (K.vertex a) (K.vertex b) := by
  have h' := K.ancestry (a, H.skeleton.level a) (b, H.skeleton.level b) (Or.inl rfl) (Or.inl rfl)
  have hl := K.same_time (a, H.skeleton.level a) (Or.inl rfl)
  rw [K.keep_vertex] at hl
  change J.skeleton.level (K.vertex a) = H.skeleton.level a at hl
  rw [K.keep_vertex, K.keep_vertex, (ancestry_iff_vertex_meet _ _ _).mp h, ← hl] at h'
  exact (ancestry_iff_vertex_meet _ _ _).mpr h'

private theorem contracted_path_ancestor {k : ℕ} (H : HistoryTree k) {p r : List FieldStep}
    {d : ℕ} (hpr : p <+: r) (hr : fieldNodeDepth H.original.tree r = some d) :
    onAncestry H.skeleton (H.contraction.point p).1 (H.contraction.point r).1 := by
  obtain ⟨s, rfl⟩ := hpr
  have hex : ∃ n, ascend H.skeleton (H.contraction.point (p ++ s)).1 n =
      (H.contraction.point p).1 := by
    induction s using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp [ascend]⟩
    | append_singleton s a ih =>
      rw [← List.append_assoc] at hr ⊢
      obtain ⟨e, he, _⟩ := Marked.fieldNodeDepth_prefix H.original.tree (p ++ s) [a] hr
      obtain ⟨n, hn⟩ := ih he
      have hedge := H.contraction.edge (p ++ s) a e d he hr
      split at hedge
      · exact ⟨n, by rwa [hedge]⟩
      · rcases hedge.2 with h | ⟨_, _, h⟩
        · exact ⟨n, by rwa [← h]⟩
        · exact ⟨n+1, by rwa [ascend_from_parent, h]⟩
  obtain ⟨n, hn⟩ := hex
  exact ancestry_of_ascend H.skeleton hn

private theorem commonFieldPath_prefix {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) :
    commonFieldPath T a b <+: terminalNode T a ∧ commonFieldPath T a b <+: terminalNode T b := by
  induction T with
  | leaf => simp [commonFieldPath, terminalNode]
  | advance U ih =>
    simpa only [commonFieldPath, terminalNode, List.cons_prefix_cons, true_and] using ih a b
  | fork U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b
    · simpa only [commonFieldPath, terminalNode, Sum.elim_inl, List.cons_prefix_cons, true_and]
        using ihU a b
    · simp [commonFieldPath]
    · simp [commonFieldPath]
    · simpa only [commonFieldPath, terminalNode, Sum.elim_inr, List.cons_prefix_cons, true_and]
        using ihV a b

private theorem testedVertex_ancestry {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k) :
    onAncestry H.skeleton (H.testedVertex ab) (H.skeleton.terminal ab.1) := by
  have hh := contracted_path_ancestor H
    (commonFieldPath_prefix _ (H.original.labels ab.1) (H.original.labels ab.2)).1
    (Marked.fieldNodeDepth_terminalNode _ (H.original.labels ab.1))
  simpa only [H.contraction.terminals, HistoryTree.testedVertex] using hh

private def LegalMove (D : Trial) {k : ℕ} (H : HistoryTree k) : WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ b => legalChoice D H.skeleton b
  | .separate b c => legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c
  | .same b => legalChoice D H.skeleton b
  | .branch b w => legalChoice D H.skeleton b ∧
    w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w

private theorem rank_none_preserved {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (a : Fin (H.vertices+1))
    (ha : ∀ m ∈ H.marks, (m : HistoryMark H.vertices).rank = none → m.vertex = a)
    {extra : List (HistoryMark B.after.vertices)} (hm : AppendMarks B extra)
    (he : ∀ m ∈ extra, (m : HistoryMark B.after.vertices).rank ≠ none) :
    ∀ m ∈ B.after.marks, (m : HistoryMark B.after.vertices).rank = none →
      m.vertex = B.keep.vertex a := by
  intro m hmr hr
  rw [hm.2, List.mem_append] at hmr
  rcases hmr with hmr | hmr
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmr
    exact congrArg B.keep.vertex (ha m hm hr)
  · exact (he m hmr hr).elim

private theorem has_rank_of_newChoiceMark {v w : ℕ} (n : ℕ) (i : Fin (w+1))
    (b : AddressChoice v) : ∀ m ∈ newChoiceMark n i b, (m : HistoryMark w).rank ≠ none := by
  cases b <;> simp [newChoiceMark]

private theorem keep_rank_none_of_legal_move {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : LegalMove D H u) (a : Fin (H.vertices+1))
    (ha : ∀ m ∈ H.marks, (m : HistoryMark H.vertices).rank = none → m.vertex = a) :
    ∀ m ∈ (u.apply A).after.marks, (m : HistoryMark (u.apply A).after.vertices).rank = none →
      m.vertex = (u.apply A).keep.vertex a := by
  cases u with
  | oldPair i j h =>
    exact rank_none_preserved _ a ha (hA.1 i j h).2.2.2 (fun _ h => (List.not_mem_nil h).elim)
  | oldFresh i b =>
    obtain ⟨c, _, _, _, _, hm⟩ := hA.2.1 i b hu
    exact rank_none_preserved _ a ha hm (has_rank_of_newChoiceMark _ _ _)
  | separate b c =>
    obtain ⟨i, j, _, _, _, _, _, _, hm⟩ := hA.2.2.1 b c hu.1 hu.2
    refine rank_none_preserved _ a ha hm (fun m hm => ?_)
    exact (List.mem_append.mp hm).elim (has_rank_of_newChoiceMark _ _ _ m)
      (has_rank_of_newChoiceMark _ _ _ m)
  | same b =>
    obtain ⟨i, _, _, _, _, _, hm⟩ := hA.2.2.2.1 b hu
    exact rank_none_preserved _ a ha hm (has_rank_of_newChoiceMark _ _ _)
  | branch b w =>
    obtain ⟨i, j, _, _, _, _, _, _, _, _, _, hm⟩ := hA.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    refine rank_none_preserved _ a ha hm (fun m hm => ?_)
    rcases List.mem_append.mp hm with hm | hm
    · exact has_rank_of_newChoiceMark _ _ _ m hm
    · obtain rfl := List.mem_singleton.mp hm
      simp

private theorem testedVertex_of_originalTag {k : ℕ} (H : HistoryTree k)
    (a : Fin (H.vertices+1))
    (ha : ∀ m ∈ H.marks, (m : HistoryMark H.vertices).rank = none → m.vertex = a)
    {ab : Fin k × Fin k} {q : Level} (h : atOriginalTag H ab q) : H.testedVertex ab = a := by
  have ho := h.2
  unfold HistoryTree.testedOrigin at ho
  dsimp only at ho
  cases hm : H.marks.find? (fun m => decide (m.vertex = H.testedVertex ab)) with
  | none => simp [hm] at ho
  | some m =>
    have hr : m.rank = none := by
      cases hr : m.rank <;> simp_all
    have hv₀ : (fun m : HistoryMark H.vertices => decide (m.vertex = H.testedVertex ab)) m = true :=
      List.find?_some (p := fun m : HistoryMark H.vertices => decide (m.vertex = H.testedVertex ab))
        (a := m) hm
    have hv : m.vertex = H.testedVertex ab := of_decide_eq_true hv₀
    exact hv.symm.trans (ha m (List.mem_of_find?_eq_some hm) hr)

private def stemEntryLaw (D : Trial) {k : ℕ} (G : OriginalTree k) (i : Fin k) (q : Level) :
    Measure (Couplings D.N × (Fin D.N → ℝ)) :=
  (rawLaw (physicalRow D) G.level G.tree).map (fun z =>
    (z.1, fieldAlong (physicalRow D) G.level G.tree (G.labels i) 0 z.2 q))

private def observe {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    RepresentativeNativeSample m G → ObservedTreeSample m k l :=
  fun z => (z.1, (fun a => spinAt (G.labels a) z.2),
    fun h => fieldAlong R G.level G.tree (G.labels (path h)) 0 z.2 (mark h))

private theorem measurable_observe {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) : Measurable (observe R G path mark) := by
  refine measurable_fst.prodMk ((Measurable.of_eval fun a => ?_).prodMk
    (Measurable.of_eval fun h => ?_))
  · exact (measurable_observationLeafSpin G.tree (G.labels a)).comp measurable_snd
  · exact (measurable_fieldAlong R G.level G.tree (G.labels (path h)) (mark h)).comp
      (measurable_const.prodMk measurable_snd)

private theorem stemEntryLaw_append (hOld : OldObservationLawStatement) (D : Trial)
    (hR : AdmissibleRow (physicalRow D)) {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (i : Fin k) (q : Level) :
    stemEntryLaw D A.after.original (A.keep.spin i) q = stemEntryLaw D H.original i q := by
  let read (l : ℕ) (z : ObservedTreeSample D.N l 1) := (z.1, z.2.2 0)
  have hread (l : ℕ) : Measurable (read l) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
  let prune := fun z : ObservedTreeSample D.N A.arity 1 =>
    (z.1, z.2.1 ∘ A.keep.spin, z.2.2)
  have hprune : Measurable prune := by
    apply measurable_fst.prodMk
    refine Measurable.prodMk ?_ measurable_snd.snd
    exact Measurable.of_eval fun j => (measurable_pi_apply (A.keep.spin j)).comp measurable_snd.fst
  have h := congrArg (fun (P : Measure (ObservedTreeSample D.N k 1)) => P.map (read k))
    (hOld D.N k 1 (physicalRow D) hR H A (fun _ => i) (fun _ => q))
  change (((rawLaw (physicalRow D) A.after.original.level A.after.original.tree).map
    (observe (physicalRow D) A.after.original (A.keep.spin ∘ (fun _ => i)) (fun _ => q))).map
      prune).map (read k) =
    ((rawLaw (physicalRow D) H.original.level H.original.tree).map
    (observe (physicalRow D) H.original (fun _ => i) (fun _ => q))).map (read k) at h
  rw [Measure.map_map (hread k) hprune,
    Measure.map_map ((hread k).comp hprune) (measurable_observe _ _ _ _),
    Measure.map_map (hread k) (measurable_observe _ _ _ _)] at h
  exact h

private theorem singleFork_base_mark {D : Trial} {q : Level} (A : singleForkAppendsChoice D q) :
    ∃ a : Fin (A.val.base.vertices+1), A.val.base.skeleton.level a = q ∧
      onAncestry A.val.base.skeleton a (A.val.base.skeleton.terminal 0) ∧
      ∀ m ∈ A.val.base.marks, (m : HistoryMark A.val.base.vertices).rank = none → m.vertex = a := by
  obtain ⟨m, hm, hname, _, hp⟩ := A.property.2.1
  have hdepth : fieldNodeDepth A.val.base.original.tree [.advance] = some 1 := by
    obtain ⟨h, e⟩ := A.property.1
    rw [e]
    rfl
  have hlevel : A.val.base.original.level 1 = q := by
    obtain ⟨h, e⟩ := A.property.1
    rw [e]
    rfl
  have hprefix : [.advance] <+: terminalNode A.val.base.original.tree
      (A.val.base.original.labels 0) := by
    obtain ⟨h, e⟩ := A.property.1
    rw [e]
    exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
  have hanc := contracted_path_ancestor A.val.base hprefix
    (Marked.fieldNodeDepth_terminalNode _ (A.val.base.original.labels 0))
  have ht := (A.val.base.contraction.location _ _ hdepth).2
  rw [hp, hlevel] at ht
  refine ⟨m.vertex, ht, ?_, ?_⟩
  · simpa only [hp, A.val.base.contraction.terminals] using hanc
  · intro n hn _
    have hn1 := A.val.base.marksBelow n hn
    rw [A.property.2.2] at hn1
    have e : n.name = m.name := by omega
    exact congrArg HistoryMark.vertex (A.val.base.marksNamed n hn m hm e)

private theorem jointTaggedRead_law (hOld : OldObservationLawStatement)
    (hAddr : ObservedAddressStatement) (D : Trial) (hR : AdmissibleRow (physicalRow D))
    (q : Level) (A : singleForkAppendsChoice D q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : LegalMove D A.val.base u) (hv : LegalMove D (u.apply A.val.first).after v)
    (h₁ : atOriginalTag (A.val.summand u v).history (A.val.summand u v).first q)
    (h₂ : atOriginalTag (A.val.summand u v).history (A.val.summand u v).second q) :
    let X := A.val.summand u v
    let r := fun y : ObservedTreeSample D.N X.arity 3 =>
      (physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix,
       physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix)
    let e := fun z => (centeredEntering D q z, centeredEntering D q z)
    Measurable r ∧ (physicalSummandLaw D X 0 1).map r = (stemEntryLaw D A.val.base.original 0 q).map e := by
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  let X := A.val.summand u v
  let G := X.history.original
  let R := physicalRow D
  let C := centeredEntering D q
  let s := X.original 0
  let path := fun i : Fin 3 => if i = 0 then s else if i = 1 then X.first.1 else X.second.1
  let mark := fun i : Fin 3 => if i = 0 then pairMeet G (s, X.original 1)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let r' := fun y : ObservedTreeSample D.N X.arity 3 => (C (y.1, y.2.2 1), C (y.1, y.2.2 2))
  let read := fun z : RepresentativeNativeSample D.N G =>
    (z.1, fieldAlong R G.level G.tree (G.labels s) 0 z.2 q)
  let diag := fun z => (C z, C z)
  let P := rawLaw R G.level G.tree
  have he : (fun y : ObservedTreeSample D.N X.arity 3 =>
      (physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .prefix,
       physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .prefix)) = r' := by
    funext y
    have hq₁ : pairMeet G X.first = q := h₁.1
    have hq₂ : pairMeet G X.second = q := h₂.1
    simp only [physicalPairPart, hq₁, hq₂, r', C, centeredEntering]
  change Measurable _ ∧ (P.map (observe R G path mark)).map _ = _
  rw [he]
  have hC : Measurable C := measurable_centeredEntering D q
  have hm (i : Fin 3) : Measurable (fun y : ObservedTreeSample D.N X.arity 3 => (y.1, y.2.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hr : Measurable r' := (hC.comp (hm 1)).prodMk (hC.comp (hm 2))
  refine ⟨hr, ?_⟩
  obtain ⟨a, hq, hanc, ha⟩ := singleFork_base_mark A
  let b := U.keep.vertex a
  let c := V.keep.vertex b
  have hb := keep_rank_none_of_legal_move A.val.firstGeometry u hu a ha
  have hc := keep_rank_none_of_legal_move (A.val.secondGeometry u) v hv b hb
  have hv₁ := testedVertex_of_originalTag X.history c hc h₁
  have hv₂ := testedVertex_of_originalTag X.history c hc h₂
  have hlevel {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} (K : KeepsHistory H J)
      (a : Fin (H.vertices+1)) : J.skeleton.level (K.vertex a) = H.skeleton.level a := by
    have h := K.same_time (a, H.skeleton.level a) (Or.inl rfl)
    rwa [K.keep_vertex] at h
  have hcq : X.history.skeleton.level c = q :=
    (hlevel V.keep b).trans ((hlevel U.keep a).trans hq)
  have hs : onAncestry X.history.skeleton c (X.history.skeleton.terminal s) := by
    have hu' := keeps_vertex_ancestry U.keep hanc
    rw [U.keep.terminals] at hu'
    have hv' := keeps_vertex_ancestry V.keep hu'
    rwa [V.keep.terminals] at hv'
  have hanc₁ := testedVertex_ancestry X.history X.first
  have hanc₂ := testedVertex_ancestry X.history X.second
  rw [hv₁] at hanc₁
  rw [hv₂] at hanc₂
  have hAgree := (hAddr D.N X.arity R hR X.history (c, q) (Or.inl hcq.symm)).2
  have hOne := hAgree X.first.1 s hanc₁ hs
  have hTwo := hAgree X.second.1 s hanc₂ hs
  have hjoin : r' ∘ observe R G path mark =ᵐ[P] diag ∘ read := by
    filter_upwards [hOne, hTwo] with z hOne hTwo
    change (C (z.1, fieldAlong R G.level G.tree (G.labels (path 1)) 0 z.2 (mark 1)),
      C (z.1, fieldAlong R G.level G.tree (G.labels (path 2)) 0 z.2 (mark 2))) = _
    have hp₁ : path 1 = X.first.1 := by simp [path]
    have hp₂ : path 2 = X.second.1 := by simp [path]
    have hq₁ : mark 1 = q := by simpa [mark] using h₁.1
    have hq₂ : mark 2 = q := by simpa [mark] using h₂.1
    rw [hp₁, hp₂, hq₁, hq₂]
    exact Prod.ext (congrArg (fun z' => C (z.1, z')) hOne)
      (congrArg (fun z' => C (z.1, z')) hTwo)
  have hread : Measurable read := measurable_fst.prodMk
    ((measurable_fieldAlong R G.level G.tree (G.labels s) q).comp
      (measurable_const.prodMk measurable_snd))
  have ht₁ := stemEntryLaw_append hOld D hR U 0 q
  have ht₂ := stemEntryLaw_append hOld D hR V (U.keep.spin 0) q
  rw [Measure.map_map hr (measurable_observe R G path mark), Measure.map_congr hjoin,
    ← Measure.map_map (hC.prodMk hC) hread]
  change (stemEntryLaw D V.after.original (V.keep.spin (U.keep.spin 0)) q).map diag = _
  rw [ht₂, ht₁]

private theorem measurable_freeQuantile (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private theorem measurableSet_legalChoice (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    MeasurableSet {b | legalChoice D T b} := by
  rw [measurableSet_sum_iff]
  refine ⟨MeasurableSet.univ, ?_⟩
  change MeasurableSet {z : Fin (v+1) × ℝ | z.2 ∈ Ioo 0 (1-D.s) ∧
    (freeQuantile D z.2 = T.level z.1 ∨
      T.level (T.parent z.1) < freeQuantile D z.2 ∧ freeQuantile D z.2 < T.level z.1)}
  have hQ := (measurable_freeQuantile D).comp
    (measurable_snd : Measurable (Prod.snd : Fin (v+1) × ℝ → ℝ))
  have hl : Measurable (fun z : Fin (v+1) × ℝ => T.level z.1) :=
    (measurable_of_countable T.level).comp measurable_fst
  have hp : Measurable (fun z : Fin (v+1) × ℝ => T.level (T.parent z.1)) :=
    (measurable_of_countable (T.level ∘ T.parent)).comp measurable_fst
  have hQc := measurable_subtype_coe.comp hQ
  have hlc := measurable_subtype_coe.comp hl
  have hpc := measurable_subtype_coe.comp hp
  exact (measurable_snd measurableSet_Ioo).inter
    ((measurableSet_eq_fun hQ hl).union ((measurableSet_lt hpc hQc).inter (measurableSet_lt hQc hlc)))

private theorem legalChoice_ae (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    ∀ᵐ b ∂addressRankMeasure D T, legalChoice D T b := by
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (measurableSet_legalChoice D T)).mpr trivial
  · have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hi.aemeasurable (measurableSet_legalChoice D T)]
    have hs : MeasurableSet {w | legalAddress T (i, freeQuantile D w)} :=
      (measurable_freeQuantile D) ((measurableSet_singleton (T.level i)).union
        (measurableSet_Ioo : MeasurableSet (Ioo (T.level (T.parent i)) (T.level i))))
    filter_upwards [ae_restrict_of_ae (s := {w | legalAddress T (i, freeQuantile D w)})
      (ae_restrict_mem (μ := volume) (measurableSet_Ioo :
        MeasurableSet (Ioo 0 (1-D.s)))), ae_restrict_mem (μ := freeRanks D.s) hs] with w hw hz
    exact ⟨hw,hz⟩

private theorem withinMoveIntegral_congr_legal {D : Trial} {k : ℕ} (H : HistoryTree k)
    {F G : WithinMove H.vertices k → ℝ} (h : ∀ u, LegalMove D H u → F u = G u) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  have ha := legalChoice_ae D H.skeleton
  have hold (i j : Fin k) : (if h' : i ≠ j then F (.oldPair i j h') else 0) =
      (if h' : i ≠ j then G (.oldPair i j h') else 0) := by
    by_cases hn : i ≠ j
    · simpa only [dite_eq_left hn] using h (.oldPair i j hn) trivial
    · simp [hn]
  have hfresh (i : Fin k) :
      (∫ b, F (.oldFresh i b) ∂addressRankMeasure D H.skeleton) =
        ∫ b, G (.oldFresh i b) ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [ha] with b hb using h (.oldFresh i b) hb
  have hsep :
      (∫ a, ∫ b, F (.separate a b) ∂addressRankMeasure D H.skeleton
        ∂addressRankMeasure D H.skeleton) =
        ∫ a, ∫ b, G (.separate a b) ∂addressRankMeasure D H.skeleton
          ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [ha] with a ha
    apply integral_congr_ae
    filter_upwards [legalChoice_ae D H.skeleton] with b hb using h (.separate a b) ⟨ha,hb⟩
  have hsame :
      (∫ b, cdf D (choiceAddress D H.skeleton b).2 * F (.same b) ∂addressRankMeasure D H.skeleton) =
        ∫ b, cdf D (choiceAddress D H.skeleton b).2 * G (.same b) ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [ha] with b hb
    rw [h (.same b) hb]
  let S := fun b => {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w}
  have hbranch :
      (∫ b, ∫ w in S b, F (.branch b w) ∂freeRanks D.s ∂addressRankMeasure D H.skeleton) =
        ∫ b, ∫ w in S b, G (.branch b w) ∂freeRanks D.s ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [ha] with b hb
    have hs : MeasurableSet (S b) := (measurable_freeQuantile D) measurableSet_Ioi
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := freeRanks D.s) hs, ae_restrict_of_ae (s := S b) hw]
      with w hw' hw
    exact h (.branch b w) ⟨hb,hw,hw'⟩
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only
  rw [hsep, hsame, hbranch]
  simp only [hold, hfresh, S]

private theorem taggedPrefix_factor_of_stemLaw (hOld : OldObservationLawStatement)
    (hAddr : ObservedAddressStatement) (D : Trial) (hR : AdmissibleRow (physicalRow D))
    (q : Level) (A : singleForkAppendsChoice D q)
    (hNative : stemEntryLaw D A.val.base.original 0 q = (physicalLaw D).map (nativeEnteringState D q))
    (hMeas : Measurable (nativeEnteringState D q)) :
    singleForkTaggedPrefixWith D q A.val =
      (sourcePrefactor D false * restrictedCumulantSum D A.val 0 1 q q) * singleForkPrefixVariance D q := by
  let F := fun (u : A.val.FirstChoice) (v : A.val.SecondChoice u) =>
    let X := A.val.summand u v
    if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
      scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X else 0
  let G := fun (u : A.val.FirstChoice) (v : A.val.SecondChoice u) =>
    let X := A.val.summand u v
    if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
      scalarSourceCumulant D X 0 1 else 0
  let c := singleForkPrefixVariance D q
  have h : A.val.integral F = A.val.integral (fun u v => c * G u v) := by
    unfold ConnectedAppends.integral
    apply withinMoveIntegral_congr_legal
    intro u hu
    apply withinMoveIntegral_congr_legal
    intro v hv
    let X := A.val.summand u v
    by_cases ht : atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q
    · obtain ⟨hr, hLaw⟩ := jointTaggedRead_law hOld hAddr D hR q A u v hu hv ht.1 ht.2
      rw [hNative, Measure.map_map
        ((measurable_centeredEntering D q).prodMk (measurable_centeredEntering D q)) hMeas] at hLaw
      have heq : (fun z => (centeredEntering D q z, centeredEntering D q z)) ∘
            nativeEnteringState D q = fun z => (centeredSelf D q z, centeredSelf D q z) := by
        funext z
        simp only [Function.comp_apply, centeredEntering_native]
      rw [heq] at hLaw
      have hp := singleForkPhysicalPrefixProduct_eq_variance_of_map D q X hr.aemeasurable hLaw
      change (if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
        scalarSourceCumulant D X 0 1 * singleForkPhysicalPrefixProduct D X else 0) =
        c * (if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
          scalarSourceCumulant D X 0 1 else 0)
      rw [ite_eq_left ht, ite_eq_left ht, hp]
      exact mul_comm _ _
    · change (if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then _ else 0) =
        c * (if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then _ else 0)
      simp [ht]
  change sourcePrefactor D false * A.val.integral F =
    (sourcePrefactor D false * A.val.integral G) * c
  rw [h, connectedAppends_integral_const_mul]
  ring

private theorem measurable_nativeEnteringState (D : Trial) (q : Level) :
    Measurable (nativeEnteringState D q) := by
  let read : VectorState D.N → Couplings D.N × (Fin D.N → ℝ) :=
    fun y => (y.1.1, WithLp.ofLp y.2)
  have hread : Measurable read := measurable_fst.fst.prodMk
    ((WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp measurable_snd)
  exact (hread.comp (measurable_vectorMeasureJointState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (q : ℝ).toNNReal)).comp measurable_fst

private theorem ae_prescribedOriginal (D : Trial) :
    ∀ᵐ q ∂(freeMeasure D).restrict physicalInterior, prescribedOriginal D q := by
  have hInterior : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  filter_upwards [ae_restrict_mem (μ := freeMeasure D) hInterior,
    ae_restrict_of_ae (s := physicalInterior) (Measure.support_mem_ae (μ := freeMeasure D))]
    with q hq hs using ⟨hq,hs⟩

private theorem taggedPrefix_measurable_of_restricted (D : Trial)
    (hfactor : ∀ q : Level, prescribedOriginal D q → ∀ h : Nonempty (singleForkAppendsChoice D q),
      let A := (Classical.choice h).val
      singleForkTaggedPrefixWith D q A =
        (sourcePrefactor D false * restrictedCumulantSum D A 0 1 q q) * singleForkPrefixVariance D q)
    (coefficient : Level → ℝ)
    (hmeas : AEStronglyMeasurable coefficient ((freeMeasure D).restrict physicalInterior))
    (hcoeff : ∀ q : Level, prescribedOriginal D q →
      coefficient q = if h : Nonempty (singleForkAppendsChoice D q) then
        restrictedCumulantSum D (Classical.choice h).val 0 1 q q else 0) :
    AEStronglyMeasurable (singleForkTaggedPrefixQuadratic D) ((freeMeasure D).restrict physicalInterior) := by
  have hconst : AEStronglyMeasurable (fun _ : Level => sourcePrefactor D false)
      ((freeMeasure D).restrict physicalInterior) := aestronglyMeasurable_const
  refine ((hconst.mul hmeas).mul
    (measurable_singleForkPrefixVariance D).aestronglyMeasurable).congr ?_
  filter_upwards [ae_prescribedOriginal D] with q hq
  change (sourcePrefactor D false * coefficient q) * singleForkPrefixVariance D q = _
  rw [hcoeff q hq, singleForkTaggedPrefixQuadratic]
  by_cases h : Nonempty (singleForkAppendsChoice D q)
  · rw [dite_eq_left h, dite_eq_left h, hfactor q hq h]
  · simp [h]

private theorem physicalRow_admissible (D : Trial) : AdmissibleRow (physicalRow D) := by
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, D.profile.property, ?_, ?_⟩
  · intro e
    exact div_nonneg (mul_nonneg (sq_nonneg _) ht) (Nat.cast_nonneg D.N)
  · intro i
    have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    refine ⟨by simp [physicalRow], fun _ _ h => mul_le_mul_of_nonneg_left h hs, ?_⟩
    exact ⟨_, (lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp hL⟩

private theorem map_bind_measure {A B C : Type} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (P : Measure A) (K : A → Measure B)
    (hK : Measurable K) (f : B → C) (hf : Measurable f) :
    (P.bind K).map f = P.bind (fun a => (K a).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map _ hf) hK]
  rfl

private theorem measurable_taggedMeasure {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {K : A → Measure B} (hK : Measurable K) (hP : ∀ a, IsProbabilityMeasure (K a)) :
    Measurable (fun a => (K a).map (Prod.mk a)) := by
  let κ : Kernel A B := ⟨K,hK⟩
  let _ : IsMarkovKernel κ := ⟨hP⟩
  have h : (fun a => (K a).map (Prod.mk a)) = ⇑(Kernel.id ×ₖ κ) := by
    funext a
    ext S hS
    exact (Measure.map_apply measurable_prodMk_left hS).trans (Kernel.id_prod_apply' κ a hS).symm
  rw [h]
  exact Kernel.measurable _

set_option maxHeartbeats 2000000 in
private theorem singleFork_stemEntryLaw_eq_endpoint (D : Trial) (q : Level)
    (G : OriginalTree 2) (hG : IsSingleForkOriginal q G)
    (hKern : Marked.RecordKernelsOn (physicalRow D) (singleForkSchedule q)) :
    stemEntryLaw D G 0 q = (rowRoot (physicalRow D)).bind (fun g =>
      (edgeEndpoint (physicalRow D) g 0 q 0).map (Prod.mk g)) := by
  obtain ⟨hq,rfl⟩ := hG
  let R := physicalRow D
  let s := singleForkSchedule q
  let S : FiniteTerminalGenealogy 1 := .fork (.advance .leaf) (.advance .leaf)
  let T : FiniteTerminalGenealogy 2 := .advance S
  let G : OriginalTree 2 := ⟨2, T, s, ⟨hq,rfl,rfl⟩, singleForkLabels⟩
  let W := VectorBrownianSample D.N
  let E := Fin D.N → ℝ
  let X := Couplings D.N
  let readField : W → E := fun w => edgeField R 0 0 w q
  let read : RepresentativeNativeSample D.N G → X × E :=
    fun z => (z.1, readField z.2.1)
  have hfield : Measurable readField :=
    (measurable_edgeField_fixed R 0 q).comp (measurable_const.prodMk measurable_id)
  have hread : Measurable read := measurable_fst.prodMk (hfield.comp measurable_snd.fst)
  have hfun (z : RepresentativeNativeSample D.N G) :
      fieldAlong R s T (G.labels 0) 0 z.2 q = readField z.2.1 := by
    change fieldAlong R s (.advance S) (G.labels 0) 0 z.2 q = _
    simp only [fieldAlong, s, singleForkSchedule, le_refl, ite_true, observedSegment,
      min_self, max_eq_right (show (0 : Level) ≤ q from q.property.1), readField]
  let K (g : X) := treeContinuation R g s T 0
  have hKb : Measurable (fun p : X × E => treeContinuation R p.1 s T p.2) := (hKern T).1
  have h0 : Measurable (fun g : X => (g, (0 : E))) := measurable_id.prodMk measurable_const
  have hK : Measurable K := by
    change Measurable ((fun p : X × E => treeContinuation R p.1 s T p.2) ∘
      (fun g : X => (g, (0 : E))))
    exact hKb.comp h0
  have hKprob (g : X) : IsProbabilityMeasure (K g) :=
    (hKern T).2 g 0
  let M (g : X) := freshEdge R g 0 q 0
  let N (g : X) (w : W) := treeContinuation R g s S (readField w)
  have hNb : Measurable (fun p : X × E => treeContinuation R p.1 s S p.2) := (hKern S).1
  have hN (g : X) : Measurable (N g) := by
    change Measurable ((fun p : X × E => treeContinuation R p.1 s S p.2) ∘
      (fun w : W => (g, readField w)))
    exact hNb.comp (measurable_const.prodMk hfield)
  have hNprob (g : X) (w : W) : IsProbabilityMeasure (N g w) :=
    (hKern S).2 g (readField w)
  have hproj (g : X) : (K g).map Prod.fst = M g := by
    change ((M g).bind (fun w => (N g w).map (Prod.mk w))).map Prod.fst = _
    rw [map_bind_measure _ _ (measurable_taggedMeasure (hN g) (hNprob g)) _ measurable_fst]
    have h (w : W) : ((N g w).map (Prod.mk w)).map Prod.fst = Measure.dirac w := by
      let _ := hNprob g w
      rw [Measure.map_map measurable_fst measurable_prodMk_left]
      change (N g w).map (fun _ => w) = _
      simp
    simp_rw [h]
    exact Measure.bind_dirac
  have H : (fun z : RepresentativeNativeSample D.N G => (z.1,
      fieldAlong R s T (G.labels 0) 0 z.2 q)) = read := by
    funext z
    exact Prod.ext rfl (hfun z)
  change ((rowRoot R).bind (fun g => (K g).map (Prod.mk g))).map
    (fun z => (z.1, fieldAlong R s T (G.labels 0) 0 z.2 q)) = _
  rw [H, map_bind_measure _ _ (measurable_taggedMeasure hK hKprob) _ hread]
  apply congrArg (rowRoot R).bind
  funext g
  rw [Measure.map_map hread measurable_prodMk_left]
  change (K g).map ((Prod.mk g ∘ readField) ∘ Prod.fst) =
    ((M g).map readField).map (Prod.mk g)
  rw [← Measure.map_map (measurable_prodMk_left.comp hfield) measurable_fst, hproj,
    Measure.map_map measurable_prodMk_left hfield]

private def nativeStateFromWiener (D : Trial) (q : Level)
    (z : Couplings D.N × VectorBrownianSample D.N) : Fin D.N → ℝ :=
  WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal ((z.1, 0), z.2))

private theorem nativeEnteringState_law (D : Trial) (q : Level) :
    (physicalLaw D).map (nativeEnteringState D q) =
      ((vectorOffDiagonalOuterLaw D.profile.val D.β (oldTime D) D.s).prod
        (vectorBrownianMeasure D.N)).map (fun z => (z.1, nativeStateFromWiener D q z)) := by
  let E : VectorDisorderBrownianSample D.N → Couplings D.N × (Fin D.N → ℝ) :=
    fun z => (z.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (q : ℝ).toNNReal z))
  let F : VectorState D.N → Couplings D.N × (Fin D.N → ℝ) :=
    fun z => (z.1.1, WithLp.ofLp z.2)
  have hF : Measurable F := measurable_fst.fst.prodMk
    ((WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp measurable_snd)
  have hE : Measurable E := hF.comp (measurable_vectorMeasureJointState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal)
  have hq : (q : ℝ).toNNReal ≤ 1 := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono q.property.2
  have hdiag : E ∘ vectorRemoveDiagonalSample = E := by
    funext z
    dsimp only [Function.comp_apply, E]
    rw [← vectorMeasureState_diagonal_shift D.profile.val D.β (oldTime D) (oldTimeBound D) _ hq z]
    rfl
  have hfst : (physicalLaw D).map Prod.fst =
      vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).map_eq
  change (physicalLaw D).map (E ∘ Prod.fst) = _
  rw [← Measure.map_map hE measurable_fst, hfst, ← hdiag,
    ← Measure.map_map hE measurable_vectorRemoveDiagonalSample,
    vectorMeasureDisorderTilt_removeDiagonal _ _ _ _ (oldTimeBound D)]
  have h0 : IsProbabilityMeasure (vectorOffDiagonalOuterLaw (n := D.N)
      D.profile.val D.β (oldTime D) D.s) :=
    vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  rw [← (Measure.map_id (μ := vectorBrownianMeasure D.N)),
    Measure.map_prod_map _ _ measurable_vectorOffDiagonalCompletion measurable_id,
    Measure.map_map hE (measurable_vectorOffDiagonalCompletion.prodMap measurable_id),
    Measure.map_id]
  rfl

section PhysicalTail
open QuantitativeFollowup SpinGlass.Targets
open scoped Topology NNReal

private def affineRestartMeshNode (a : Level) (k p : ℕ) : ℝ :=
  (a : ℝ) * (min (p - 1) k : ℕ) / k +
    (1 - (a : ℝ)) * (min (p - (k + 1)) k : ℕ) / k

private theorem affineRestartMeshNode_monotone (a : Level) (k : ℕ) :
    Monotone (affineRestartMeshNode a k) := by
  intro p r hpr
  unfold affineRestartMeshNode
  gcongr
  · exact a.property.1
  · exact sub_nonneg.mpr a.property.2

@[simp] private theorem affineRestartMeshNode_zero (a : Level) (k : ℕ) :
    affineRestartMeshNode a k 0 = 0 := by simp [affineRestartMeshNode]

@[simp] private theorem affineRestartMeshNode_one (a : Level) (k : ℕ) :
    affineRestartMeshNode a k 1 = 0 := by simp [affineRestartMeshNode]

private theorem affineRestartMeshNode_top (a : Level) (k : ℕ) (hk : k ≠ 0)
    (p : ℕ) (hp : 2 * k + 1 ≤ p) : affineRestartMeshNode a k p = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [affineRestartMeshNode, min_eq_right (show k ≤ p - 1 by omega),
    min_eq_right (show k ≤ p - (k + 1) by omega), mul_div_cancel_right₀ _ hk']
  ring

private theorem affineRestartMeshNode_step (a : Level) (k : ℕ) (hk : 0 < k) (p : ℕ) :
    affineRestartMeshNode a k (p + 1) - affineRestartMeshNode a k p ≤ 1 / (k : ℝ) := by
  have step (c : ℕ) : ((min (p + 1 - c) k : ℕ) : ℝ) ≤ ((min (p - c) k : ℕ) : ℝ) + 1 := by
    have h : min (p + 1 - c) k ≤ min (p - c) k + 1 := by omega
    exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₀ := mul_le_mul_of_nonneg_left (step 1) a.property.1
  have h₁ := mul_le_mul_of_nonneg_left (step (k + 1)) (sub_nonneg.mpr a.property.2)
  have hsum := add_le_add h₀ h₁
  unfold affineRestartMeshNode
  rw [← add_div, ← add_div, ← sub_div, div_le_div_iff_of_pos_right hk']
  linarith

private theorem affineRestartMeshNode_tail (a : Level) (k : ℕ) (hk : 0 < k)
    (j : ℕ) (hj : j ≤ k) :
    affineRestartMeshNode a k (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have h₀ : min (2 * k + 1 - j - 1) k = k := by omega
  have h₁ : min (2 * k + 1 - j - (k + 1)) k = k - j := by omega
  have ha : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
  have hd : 0 ≤ (1 - (a : ℝ)) * (j : ℝ) / k := by positivity
  have hu : (1 - (a : ℝ)) * (j : ℝ) / k ≤ 1 - (a : ℝ) := by
    exact (div_le_iff₀ hk').2 (mul_le_mul_of_nonneg_left hj' (by linarith [a.property.2]))
  have hmem : 1 - (1 - (a : ℝ)) * (j : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [a.property.1], by linarith⟩
  have hproj := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hmem)
  rw [rowGridLevel, hproj, affineRestartMeshNode, h₀, h₁, Nat.cast_sub hj]
  field_simp
  ring

private def affineRestartMeshMass (μ : Paper.ParisiMeasure) (a : Level) (k p : ℕ) : ℝ :=
  if p = 0 then 0 else Paper.parisiCDF μ (affineRestartMeshNode a k p)

private theorem affineRestartMeshMass_monotone (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) :
    Monotone (affineRestartMeshMass μ a k) := by
  intro p r hpr
  by_cases hp : p = 0
  · by_cases hr : r = 0
    · simp [affineRestartMeshMass, hp, hr]
    · simpa [affineRestartMeshMass, hp, hr] using
        Paper.parisiCDF_nonneg μ (affineRestartMeshNode a k r)
  · have hr : r ≠ 0 := by omega
    simpa [affineRestartMeshMass, hp, hr] using
      Paper.parisiCDF_monotone μ (affineRestartMeshNode_monotone a k hpr)

private def affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) (hk : 0 < k) :
    RSBScheme (2 * k) where
  m := affineRestartMeshMass μ a k
  m_zero := by simp [affineRestartMeshMass]
  m_top := by
    simp only [affineRestartMeshMass, show 2 * k + 1 ≠ 0 by omega, ite_false]
    rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl]
    exact Paper.parisiCDF_eq_one_of_one_le μ le_rfl
  m_mono p _ := affineRestartMeshMass_monotone μ a k (Nat.le_succ p)
  q := affineRestartMeshNode a k
  q_zero := affineRestartMeshNode_zero a k
  q_top := affineRestartMeshNode_top a k hk.ne' _ (by omega)
  q_mono p _ := affineRestartMeshNode_monotone a k (Nat.le_succ p)

private theorem affineRestartScheme_tail_node (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    (affineRestartScheme μ a k hk).q (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) :=
  affineRestartMeshNode_tail a k hk j hj

private theorem affineRestartScheme_tail_mass (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < k) :
    (affineRestartScheme μ a k hk).m (2 * k - j) =
      Paper.parisiCDF μ (rowGridLevel a k (j + 1)) := by
  change affineRestartMeshMass μ a k (2 * k - j) = _
  rw [affineRestartMeshMass, ite_eq_right (by omega),
    show 2 * k - j = 2 * k + 1 - (j + 1) by omega,
    affineRestartMeshNode_tail a k hk _ (by omega)]

private theorem affineRestartIndexExists (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) :
    ∃ p : ℕ, p ≤ 2 * k + 1 ∧ (x : ℝ) ≤ affineRestartMeshNode a k p :=
  ⟨2 * k + 1, le_rfl, by
    rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl]
    exact x.property.2⟩

private def affineRestartIndex (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) : ℕ :=
  Nat.find (affineRestartIndexExists a k hk x)

private theorem affineRestartIndex_spec (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) :
    affineRestartIndex a k hk x ≤ 2 * k + 1 ∧
      (x : ℝ) ≤ affineRestartMeshNode a k (affineRestartIndex a k hk x) :=
  Nat.find_spec (affineRestartIndexExists a k hk x)

private theorem affineRestartIndex_le_iff (a : Level) (k : ℕ) (hk : 0 < k)
    (x : Level) (p : ℕ) :
    affineRestartIndex a k hk x ≤ p ↔ (x : ℝ) ≤ affineRestartMeshNode a k p := by
  refine ⟨fun h => (affineRestartIndex_spec a k hk x).2.trans
    ((affineRestartMeshNode_monotone a k) h), fun h => ?_⟩
  by_cases hp : p ≤ 2 * k + 1
  · exact Nat.find_min' (affineRestartIndexExists a k hk x) ⟨hp, h⟩
  · exact (affineRestartIndex_spec a k hk x).1.trans (by omega)

private def affineRestartRound (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) : Level :=
  let q := affineRestartMeshNode a k
  ⟨q (affineRestartIndex a k hk x), by
    constructor
    · simpa [q] using (affineRestartMeshNode_monotone a k)
        (Nat.zero_le (affineRestartIndex a k hk x))
    · have h := (affineRestartMeshNode_monotone a k) (affineRestartIndex_spec a k hk x).1
      rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl] at h
      exact h⟩

private theorem measurable_affineRestartRound (a : Level) (k : ℕ) (hk : 0 < k) :
    Measurable (affineRestartRound a k hk) := by
  have hidx : Monotone (affineRestartIndex a k hk) := by
    intro x y hxy
    apply (affineRestartIndex_le_iff a k hk x _).2
    exact (show (x : ℝ) ≤ (y : ℝ) from hxy).trans (affineRestartIndex_spec a k hk y).2
  let node := fun j => projIcc 0 1 (by norm_num) (affineRestartMeshNode a k j)
  have he : affineRestartRound a k hk = node ∘ affineRestartIndex a k hk := by
    funext x
    exact (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (affineRestartRound a k hk x).property).symm
  rw [he]
  exact (measurable_of_countable node).comp hidx.measurable

private theorem affineRestartRound_eq_scheme (μ : Paper.ParisiMeasure)
    (a : Level) (k : ℕ) (hk : 0 < k) :
    μ.map (affineRestartRound a k hk) = Paper.parisiSchemeMeasure (affineRestartScheme μ a k hk) := by
  let s := affineRestartScheme μ a k hk
  apply FRSB.eq_of_parisiCDF_ae_eq
  apply Eventually.of_forall
  intro t
  by_cases ht₀ : t < 0
  · rw [FRSB.parisiCDF_eq_zero_of_lt_zero _ ht₀, FRSB.parisiCDF_eq_zero_of_lt_zero _ ht₀]
  by_cases ht₁ : 1 ≤ t
  · rw [Paper.parisiCDF_eq_one_of_one_le _ ht₁, Paper.parisiCDF_eq_one_of_one_le _ ht₁]
  obtain ⟨p, hp, hcell, _⟩ := Paper.exists_parisiFinite_right_cell s
    ⟨le_of_not_gt ht₀, lt_of_not_ge ht₁⟩
  rw [Paper.parisiCDF_scheme_cell s hp hcell]
  have hp₀ : p ≠ 0 := by
    intro he
    subst p
    have hright : t < s.q 1 := hcell.2
    change t < affineRestartMeshNode a k 1 at hright
    rw [affineRestartMeshNode_one] at hright
    exact ht₀ hright
  change Paper.parisiCDF (μ.map (affineRestartRound a k hk)) t =
    affineRestartMeshMass μ a k p
  rw [affineRestartMeshMass, ite_eq_right hp₀]
  unfold Paper.parisiCDF
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_affineRestartRound a k hk)
    (isClosed_le continuous_subtype_val continuous_const).measurableSet]
  congr 2
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  have hiff : (affineRestartRound a k hk x : ℝ) ≤ t ↔ affineRestartIndex a k hk x ≤ p := by
    change affineRestartMeshNode a k (affineRestartIndex a k hk x) ≤ t ↔ _
    refine ⟨fun h => ?_, fun h => ((affineRestartMeshNode_monotone a k) h).trans hcell.1⟩
    by_contra hnp
    have hs : p + 1 ≤ affineRestartIndex a k hk x := by omega
    exact (not_le.mpr hcell.2) (((affineRestartMeshNode_monotone a k) hs).trans h)
  exact hiff.trans (affineRestartIndex_le_iff a k hk x p)

private theorem affineRestartRound_error (a : Level) (k : ℕ) (hk : 0 < k)
    (x : Level) : |(affineRestartRound a k hk x : ℝ) - (x : ℝ)| ≤ 1 / (k : ℝ) := by
  let p := affineRestartIndex a k hk x
  have hlow := (affineRestartIndex_spec a k hk x).2
  change |affineRestartMeshNode a k p - (x : ℝ)| ≤ 1 / (k : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  cases hp : p with
  | zero =>
    rw [show affineRestartIndex a k hk x = 0 from hp, affineRestartMeshNode_zero]
    have hx := x.property.1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    linarith [show 0 ≤ 1 / (k : ℝ) from by positivity]
  | succ n =>
    have hn : ¬ affineRestartIndex a k hk x ≤ n := by
      change ¬ p ≤ n
      omega
    have hprev := lt_of_not_ge (fun hx : (x : ℝ) ≤ affineRestartMeshNode a k n =>
      hn ((affineRestartIndex_le_iff a k hk x n).2 hx))
    rw [show affineRestartIndex a k hk x = n + 1 from hp]
    exact (sub_le_sub_left hprev.le _).trans (affineRestartMeshNode_step a k hk n)

private theorem tendsto_affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hk : ∀ n, 0 < K n) :
    Tendsto (fun n => Paper.parisiSchemeMeasure (affineRestartScheme μ a (K n) (hk n)))
      atTop (𝓝 μ) := by
  have hmesh : Tendsto (fun n => 1 / (K n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
  have hround (x : Level) :
      Tendsto (fun n => affineRestartRound a (K n) (hk n) x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have herror : Tendsto
        (fun n => (affineRestartRound a (K n) (hk n) x : ℝ) - (x : ℝ))
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa only [Real.norm_eq_abs] using (affineRestartRound_error a (K n) (hk n) x)) hmesh
    simpa only [sub_add_cancel, zero_add] using herror.add_const (x : ℝ)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (n : ℕ) :
      (∫ x, f x ∂(Paper.parisiSchemeMeasure (affineRestartScheme μ a (K n) (hk n)) :
        Measure Level)) =
      ∫ x, f (affineRestartRound a (K n) (hk n) x) ∂(μ : Measure Level) := by
    rw [← affineRestartRound_eq_scheme μ a (K n) (hk n), ProbabilityMeasure.toMeasure_map]
    exact integral_map_of_stronglyMeasurable (measurable_affineRestartRound a (K n) (hk n))
      f.continuous.measurable.stronglyMeasurable
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact .of_forall fun n => (f.continuous.measurable.comp
      (measurable_affineRestartRound a (K n) (hk n))).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact .of_forall fun x => f.continuous.continuousAt.tendsto.comp (hround x)

private theorem physicalRowEnergy_eq (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ)
    (σ : Configuration D.N) :
    rowEnergy (physicalRow D) g x σ =
      vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) σ := by
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hcoef : Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) =
      D.β * Real.sqrt (oldTime D) / Real.sqrt (D.N : ℝ) := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) ht), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq D.positiveBeta.le]
  change (∑ i, x i * Paper.spinSign (σ i)) + (∑ e : Edge D.N,
    (Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) * g e + 0) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) = _
  simp only [hcoef, add_zero, vectorTerminalExponent, energy, Paper.skHamiltonian, zero_mul,
    fieldDot]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

private abbrev anisotropicPhysicalModel (D : Trial) (ht : oldTime D < 1) :=
  standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht

private theorem rowEnergy_eq_anisotropic (D : Trial) (ht : oldTime D < 1)
    (g : AnisotropicDisorder D.N) (x : Fin D.N → ℝ) (σ : Configuration D.N) :
    rowEnergy (physicalRow D) (standardSKOffDiagonalDisorder g) x σ =
      anisotropicHamiltonian (anisotropicPhysicalModel D ht) g (WithLp.toLp 2 x) σ :=
  (physicalRowEnergy_eq D _ x σ).trans
    (standardSKOffDiagonalHamiltonian D.β (oldTime D) D.positiveBeta.ne' ht g _ σ).symm

private theorem map_vectorBrownian_fieldIncrementLaw (n : ℕ) (v : ℝ≥0) :
    (vectorBrownianMeasure n).map (vectorBrownian v) = fieldIncrementLaw n v := by
  let f := fun w : Paper.BrownianSample => Paper.canonicalBrownian v w
  have hm : Measurable f := Paper.measurable_canonicalBrownian v
  have hf : Paper.canonicalBrownianMeasure.map f = gaussianReal 0 v := by
    simpa [f] using (FRSB.hasLaw_scaledBrownian 1 v).map_eq
  have hp := Measure.pi_map_pi
    (μ := fun _ : Fin n => Paper.canonicalBrownianMeasure)
    (f := fun _ => f) (fun _ => hm.aemeasurable)
  simp only [hf] at hp
  rw [fieldIncrementLaw_eq_pi]
  change (Measure.pi (fun _ : Fin n => Paper.canonicalBrownianMeasure)).map
    (WithLp.toLp 2 ∘ (fun (w : VectorBrownianSample n) i => f (w i))) = _
  rw [← hp]
  have hg : Measurable (fun (w : VectorBrownianSample n) (i : Fin n) => f (w i)) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  exact (Measure.map_map (WithLp.measurable_toLp 2 _) hg).symm

private theorem integral_vectorBrownian_eq_fieldGaussian {n : ℕ} (v : ℝ) (hv : 0 ≤ v)
    (f : Field n → ℝ) (hf : Continuous f) :
    (∫ w, f (vectorBrownian v.toNNReal w) ∂vectorBrownianMeasure n) =
      ∫ z, f (Real.sqrt v • z) ∂fieldGaussian n := by
  rw [← integral_map (measurable_vectorBrownian (n := n) v.toNNReal).aemeasurable
    hf.aestronglyMeasurable, map_vectorBrownian_fieldIncrementLaw, fieldIncrementLaw,
    integral_map (by fun_prop : Measurable
      (fun z : Field n => Real.sqrt (v.toNNReal : ℝ) • z)).aemeasurable
      hf.aestronglyMeasurable, Real.coe_toNNReal _ hv]

private theorem physicalGridHeat_eq (D : Trial) (ht : oldTime D < 1)
    (g : AnisotropicDisorder (D.N)) (a b : Level) (hab : a ≤ b)
    (x : Fin (D.N) → ℝ) (m : ℝ)
    (f : AnisotropicParameter (D.N) → ℝ) (hf : Continuous f) :
    (let F := fun w => f (anisotropicParameterPoint g
        (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)))
      if m = 0 then ∫ w, F w ∂vectorBrownianMeasure (D.N)
      else Real.log (∫ w, Real.exp (m * F w) ∂vectorBrownianMeasure (D.N)) / m) =
    gaussianShiftColeHopf (Real.sqrt ((b : ℝ) - (a : ℝ)) •
      anisotropicUnitInput (anisotropicPhysicalModel D ht)) m f (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  let n := D.N
  let c := fieldSpeed D.β D.ρ
  let v := c * ((b : ℝ) - (a : ℝ))
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hv : 0 ≤ v := mul_nonneg hc (sub_nonneg.mpr hab)
  have hfield (w : VectorBrownianSample n) :
      WithLp.toLp 2 (edgeField (physicalRow D) a x w b) =
        WithLp.toLp 2 x + vectorBrownian v.toNNReal w := by
    ext i
    change x i + Paper.canonicalBrownian (c * (b : ℝ) - c * (a : ℝ)).toNNReal (w i) =
      x i + Paper.canonicalBrownian v.toNNReal (w i)
    rw [show c * (b : ℝ) - c * (a : ℝ) = v by dsimp [v]; ring]
  have hadd (y : Field n) : anisotropicParameterPoint g (WithLp.toLp 2 x + y) =
      anisotropicParameterPoint g (WithLp.toLp 2 x) + anisotropicFieldInjection n y := by
    ext i
    cases i <;> simp [anisotropicFieldInjection_apply, anisotropicParameterPoint]
  have hinput (z : Field n) :
      anisotropicFieldInjection n (Real.sqrt v • z) =
        (Real.sqrt ((b : ℝ) - (a : ℝ)) • anisotropicUnitInput (anisotropicPhysicalModel D ht)) z := by
    simp only [smul_apply, anisotropicUnitInput,
      ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, anisotropicNoiseMap_apply]
    have hvar : (anisotropicPhysicalModel D ht).variance i = c := by
      change (1 - oldTime D) * D.β^2 = c
      unfold c oldTime fieldSpeed
      ring
    rw [hvar, show v = ((b : ℝ) - (a : ℝ)) * c by dsimp [v]; ring,
      Real.sqrt_mul (sub_nonneg.mpr hab)]
    ring
  let P := anisotropicParameterPoint g (WithLp.toLp 2 x)
  let F := fun z : Field n => f (P + anisotropicFieldInjection n z)
  have hF : Continuous F := hf.comp (continuous_const.add (anisotropicFieldInjection n).continuous)
  dsimp only
  simp_rw [hfield, hadd]
  unfold gaussianShiftColeHopf gaussianShiftAverage gaussianShiftPartition
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    change (∫ w, F (vectorBrownian v.toNNReal w) ∂vectorBrownianMeasure n) = _
    rw [integral_vectorBrownian_eq_fieldGaussian v hv F hF]
    simp only [F, P, hinput]
    rfl
  · simp only [ite_eq_right hm]
    change Real.log (∫ w, Real.exp (m * F (vectorBrownian v.toNNReal w))
      ∂vectorBrownianMeasure n) / m = _
    rw [integral_vectorBrownian_eq_fieldGaussian v hv (fun y => Real.exp (m * F y))
      (Real.continuous_exp.comp (continuous_const.mul hF))]
    simp only [F, P, hinput]
    rfl

private theorem physicalGridOrder (a : Level) (k j : ℕ) :
    rowGridLevel a k (j + 1) ≤ rowGridLevel a k j := by
  unfold rowGridLevel
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ j) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem physicalGridPotential_eq_tailScheme (D : Trial) (ht : oldTime D < 1)
    (g : AnisotropicDisorder (D.N)) (a : Level) (k j l : ℕ) (s : RSBScheme l)
    (hj : j ≤ k) (hk : k ≤ l + 1)
    (hq : ∀ i ≤ k, s.q (l + 1 - i) = (rowGridLevel a k i : ℝ))
    (hm : ∀ i < k, s.m (l - i) = Paper.parisiCDF D.profile.val (rowGridLevel a k (i + 1)))
    (x : Fin (D.N) → ℝ) :
    gridPotential (physicalRow D) (standardSKOffDiagonalDisorder g) a k j x =
      anisotropicFinitePotential (anisotropicPhysicalModel D ht) s (j+1)
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  induction j generalizing x with
  | zero =>
    have ht₁ : s.q (l+1) = 1 := by simpa [rowGridLevel] using hq 0 (Nat.zero_le k)
    have hzero : anisotropicSchemeInput (anisotropicPhysicalModel D ht) s 0 = 0 := by
      unfold anisotropicSchemeInput
      rw [Nat.sub_zero, Nat.sub_zero, s.q_top, ht₁, sub_self, Real.sqrt_zero]
      ext z i
      simp
    rw [anisotropicFinitePotential_gaussianShiftColeHopf, hzero,
      gaussianShiftColeHopf_zero_input, anisotropicFinitePotential_terminal_softmax]
    simp only [gridPotential, finiteLinearSoftmax, finiteLinearPartition, anisotropicTerminalLinear_apply]
    simp_rw [← rowEnergy_eq_anisotropic D ht]
  | succ j ih =>
    let u := rowGridLevel a k (j+1)
    let v := rowGridLevel a k j
    let mass := Paper.parisiCDF D.profile.val u
    let F := anisotropicFinitePotential (anisotropicPhysicalModel D ht) s (j+1)
    have hF := (anisotropicFinitePotential_lipschitz (anisotropicPhysicalModel D ht) s (j+1)).continuous
    have hrec : gridPotential (physicalRow D) (standardSKOffDiagonalDisorder g)
          a k (j+1) x =
        (let f := fun w => gridPotential (physicalRow D)
          (standardSKOffDiagonalDisorder g) a k j (edgeField (physicalRow D) u x w v)
         if mass = 0 then ∫ w, f w ∂vectorBrownianMeasure (D.N)
         else Real.log (∫ w, Real.exp (mass * f w) ∂vectorBrownianMeasure (D.N)) / mass) := rfl
    rw [hrec]
    simp_rw [ih (Nat.le_of_succ_le hj)]
    rw [physicalGridHeat_eq D ht g u v (physicalGridOrder a k j) x mass F hF,
      anisotropicFinitePotential_gaussianShiftColeHopf]
    unfold anisotropicSchemeInput anisotropicSchemeMass
    have hq' : s.q (l-j) = (rowGridLevel a k (j+1) : ℝ) := by
      rw [← show l + 1 - (j + 1) = l - j by omega]
      exact hq (j+1) hj
    rw [show l + 2 - (j + 1) = l + 1 - j by omega,
      show l + 1 - (j + 1) = l - j by omega,
      hq j (Nat.le_of_succ_le hj), hq', hm j hj]
    rfl

private theorem physicalGridPotential_eq_nativeScheme (D : Trial) (ht : oldTime D < 1)
    (g : AnisotropicDisorder (D.N)) (a : Level) (k l : ℕ) (s : RSBScheme l)
    (hk : k ≠ 0) (hsize : k ≤ l + 1)
    (hq : ∀ i ≤ k, s.q (l + 1 - i) = (rowGridLevel a k i : ℝ))
    (hm : ∀ i < k, s.m (l - i) = Paper.parisiCDF D.profile.val (rowGridLevel a k (i + 1)))
    (x : Fin (D.N) → ℝ) :
    gridPotential (physicalRow D) (standardSKOffDiagonalDisorder g) a k k x =
      anisotropicMeasureTailPotential (anisotropicPhysicalModel D ht) (Paper.parisiSchemeMeasure s) a
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  have ha : rowGridLevel a k k = a := by
    unfold rowGridLevel
    have hk₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [mul_div_cancel_right₀ _ hk₀, sub_sub_cancel]
    exact projIcc_of_mem _ a.property
  have hnode : s.q (l+2-(k+1)) = (a : ℝ) := by
    rw [show l+2-(k+1) = l+1-k by omega, hq k le_rfl, ha]
  rw [physicalGridPotential_eq_tailScheme D ht g a k k l s le_rfl hsize hq hm,
    anisotropicMeasureTailPotential_scheme_eq_finite,
    anisotropicTailRecursion_constant_suffix (anisotropicPhysicalModel D ht) s a (k+1) (by omega)
      hnode.le (by omega) le_rfl,
    anisotropicTailRecursion_prefix_of_le (anisotropicPhysicalModel D ht) s a (by omega) hnode.ge]

private theorem physicalRowPotential_eq_native_of_mesh (D : Trial) (ht : oldTime D < 1)
    (g : AnisotropicDisorder (D.N)) (a : Level)
    (l : ℕ → ℕ) (s : (j : ℕ) → RSBScheme (l j))
    (hsize : ∀ j : ℕ, 2^j ≤ l j + 1)
    (hq : ∀ j : ℕ, ∀ i ≤ 2^j, (s j).q (l j + 1 - i) = (rowGridLevel a (2^j) i : ℝ))
    (hm : ∀ j : ℕ, ∀ i < 2^j,
      (s j).m (l j - i) = Paper.parisiCDF D.profile.val (rowGridLevel a (2^j) (i + 1)))
    (hweak : Tendsto (fun j => Paper.parisiSchemeMeasure (s j)) atTop (𝓝 D.profile.val))
    (x : Fin (D.N) → ℝ) :
    rowPotential (physicalRow D) (standardSKOffDiagonalDisorder g) a x =
      anisotropicMeasureTailPotential (anisotropicPhysicalModel D ht) D.profile.val a
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  let R := anisotropicPhysicalModel D ht
  let P := anisotropicParameterPoint g (WithLp.toLp 2 x)
  have hCDF := (FRSB.tendsto_parisiCDFDistance_of_tendsto hweak).const_mul
    (anisotropicProfileStabilityConstant R)
  have hlim : Tendsto
      (fun j => anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure (s j)) a P)
      atTop (𝓝 (anisotropicMeasureTailPotential R D.profile.val a P)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [mul_zero] using hCDF)
    intro j
    simpa only [Real.norm_eq_abs] using
      anisotropicMeasureTailPotential_CDFDistance_abs_sub_le R
        (Paper.parisiSchemeMeasure (s j)) D.profile.val a P
  have hgrid (j : ℕ) :
      gridPotential (physicalRow D) (standardSKOffDiagonalDisorder g) a (2^j) (2^j) x =
        anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure (s j)) a P :=
    physicalGridPotential_eq_nativeScheme D ht g a (2^j) (l j) (s j)
      (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) (hsize j) (hq j) (hm j) x
  unfold rowPotential
  simp_rw [hgrid]
  exact hlim.limUnder_eq

private theorem physicalRowPotential_eq_native (D : Trial) (ht : oldTime D < 1)
    (g : AnisotropicDisorder (D.N)) (a : Level)
    (x : Fin (D.N) → ℝ) :
    rowPotential (physicalRow D) (standardSKOffDiagonalDisorder g) a x =
      anisotropicMeasureTailPotential (anisotropicPhysicalModel D ht) D.profile.val a
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  have hk (j : ℕ) : 0 < (2 : ℕ)^j := pow_pos (by decide) j
  have hK : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact physicalRowPotential_eq_native_of_mesh D ht g a
    (fun j => 2 * 2^j) (fun j => affineRestartScheme D.profile.val a (2^j) (hk j))
    (fun j => by omega)
    (fun j => affineRestartScheme_tail_node D.profile.val a (2^j) (hk j))
    (fun j => affineRestartScheme_tail_mass D.profile.val a (2^j) (hk j))
    (tendsto_affineRestartScheme D.profile.val a _ hK hk) x

end PhysicalTail

section NativeEdge
open QuantitativeFollowup HexagonPaper
open scoped NNReal ENNReal

private abbrev RetainedRowPath (m : ℕ) := C(Level, Fin m → ℝ)

private theorem continuous_observedSegment {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Continuous (observedSegment R a b x w) := by
  apply continuous_pi
  intro i
  obtain ⟨L, hClock⟩ := (hR.2.2.2 i).2.2
  have hClamp : Continuous (fun r : Level => max a (min b r)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp ((hClock.continuous.comp hClamp).sub continuous_const)))

private def observedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) : RetainedRowPath m :=
  ⟨observedSegment R a b x w, continuous_observedSegment R hR a b x w⟩

private theorem measurable_edgeAt {m : ℕ} (R : CascadeRow m) (a r : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m => edgeField R a z.1 z.2 r) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((Paper.measurable_canonicalBrownian _).comp ((measurable_pi_apply i).comp measurable_snd))

private theorem measurable_observedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) : Measurable (observedRowPath R hR a b x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact (measurable_edgeAt R a (max a (min b r))).comp (measurable_const.prodMk measurable_id)

private def retainedPathLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (X : RetainedRowPath m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (X b) -
    Paper.parisiCDF R.μ a * rowPotential R g a (X a) -
    ∫ r in Ioo a b, rowPotential R g r (X r) ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

private def retainedPathDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (X : RetainedRowPath m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (retainedPathLogDensity R g a b X))

private theorem observedSegment_eq_edgeField_on {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m)
    {r : Level} (hr : r ∈ Icc a b) : observedSegment R a b x w r = edgeField R a x w r := by
  simp only [observedSegment, min_eq_right hr.2, max_eq_right hr.1]

private theorem freshEdge_eq_retainedPathDensity {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (hab : a ≤ b) :
    freshEdge R g a b x = (vectorBrownianMeasure m).withDensity
      (fun w => retainedPathDensity R g a b (observedRowPath R hR a b x w)) := by
  unfold freshEdge
  apply congrArg ((vectorBrownianMeasure m).withDensity)
  funext w
  let X := observedRowPath R hR a b x w
  have hfield (r : Level) (hr : r ∈ Icc a b) : X r = edgeField R a x w r :=
    observedSegment_eq_edgeField_on R a b x w hr
  have hself : edgeField R a x w a = x := by
    ext i
    simp [edgeField]
  have ha : X a = x := (hfield a ⟨le_rfl, hab⟩).trans hself
  have hb : X b = edgeField R a x w b := hfield b ⟨hab, le_rfl⟩
  have hi : (∫ r in Ioo a b, rowPotential R g r (X r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∫ r in Ioo a b, rowPotential R g r (edgeField R a x w r)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
    setIntegral_congr_fun measurableSet_Ioo (fun r hr => congrArg (rowPotential R g r)
      (hfield r (Ioo_subset_Icc_self hr)))
  change _ = retainedPathDensity R g a b X
  simp only [retainedPathDensity, retainedPathLogDensity, ha, hb, hi]

private def retainedAnisotropicPath {m : ℕ} (g : AnisotropicDisorder m)
    (P : RetainedRowPath m) : C(Level, AnisotropicParameter m) :=
  ⟨fun q => anisotropicDisorderInjection m g +
    anisotropicFieldInjection m (WithLp.toLp 2 (P q)), continuous_const.add
      ((anisotropicFieldInjection m).continuous.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp P.continuous))⟩

private theorem measurable_retainedAnisotropicPath {m : ℕ} (g : AnisotropicDisorder m) :
    Measurable (retainedAnisotropicPath g) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro q
  exact measurable_const.add ((anisotropicFieldInjection m).measurable.comp
    ((WithLp.measurable_toLp 2 _).comp (ContinuousMap.measurable_eval q)))

private def nativeElapsedClock (a b : Level) : C(Level, ℝ≥0) :=
  ⟨fun q => (((max a (min b q) : Level) : ℝ) - a).toNNReal,
    continuous_real_toNNReal.comp
      ((continuous_subtype_val.comp (continuous_const.max (continuous_const.min continuous_id))).sub
        continuous_const)⟩

private def varianceClock (a b : Level) (v : ℝ) : C(Level, ℝ≥0) :=
  ⟨fun q => (v * (((max a (min b q) : Level) : ℝ) - a)).toNNReal,
    continuous_real_toNNReal.comp (continuous_const.mul
      ((continuous_subtype_val.comp (continuous_const.max (continuous_const.min continuous_id))).sub
        continuous_const))⟩

private theorem varianceClock_div (a b : Level) {v : ℝ} (hv : 0 < v) (q : Level) :
    varianceClock a b v q / ((Real.sqrt v)^2).toNNReal = nativeElapsedClock a b q := by
  change (v * _).toNNReal / ((Real.sqrt v)^2).toNNReal = _
  rw [Real.sq_sqrt hv.le, Real.toNNReal_mul hv.le, mul_comm,
    mul_div_cancel_right₀ _ (Real.toNNReal_pos.mpr hv).ne']
  rfl

private def collectPath {m : ℕ} (x : Fin m → ℝ) (paths : Fin m → C(Level, ℝ)) :
    RetainedRowPath m :=
  ⟨fun q i => x i + paths i q,
    continuous_pi (fun i => continuous_const.add (paths i).continuous)⟩

private theorem measurable_collectPath {m : ℕ} (x : Fin m → ℝ) :
    Measurable (collectPath x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro q
  exact Measurable.of_eval (fun i => measurable_const.add
    ((ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)))

private theorem observedRowPath_map_nativeReference {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (D : AnisotropicSpinModel m)
    (hclock : ∀ i q, R.clock i q = D.variance i * (q : ℝ))
    (g : AnisotropicDisorder m) (a b : Level) (x : Field m) :
    ((vectorBrownianMeasure m).map
      (observedRowPath R hR a b (fun i => anisotropicNoiseMap D x i))).map
          (retainedAnisotropicPath g) =
      edgeReferencePathKernel D a b (g, x) := by
  let x₀ : Fin m → ℝ := fun i => anisotropicNoiseMap D x i
  let retimed (i : Fin m) := clockBrownianPath (varianceClock a b (D.variance i))
  let scaled (i : Fin m) := rescaledClockBrownianPath (Real.sqrt (D.variance i))
    (varianceClock a b (D.variance i))
  let lift := retainedAnisotropicPath g ∘ collectPath x₀
  have hLift : Measurable lift :=
    (measurable_retainedAnisotropicPath g).comp (measurable_collectPath x₀)
  have hRetimed : ∀ i, Measurable (retimed i) := fun i => measurable_clockBrownianPath _
  have hScaled : ∀ i, Measurable (scaled i) := fun i => measurable_rescaledClockBrownianPath _ _
  have hLaw (i : Fin m) :
      Paper.canonicalBrownianMeasure.map (retimed i) =
        Paper.canonicalBrownianMeasure.map (scaled i) :=
    clockBrownianPath_rescaling_law _ (Real.sqrt_ne_zero'.mpr (D.variance_pos i)) _
  have hP :
      (vectorBrownianMeasure m).map (fun w => fun i => retimed i (w i)) =
        (vectorBrownianMeasure m).map (fun w => fun i => scaled i (w i)) := by
    change (Measure.pi _).map _ = (Measure.pi _).map _
    rw [Measure.pi_map_pi (fun i => (hRetimed i).aemeasurable),
      Measure.pi_map_pi (fun i => (hScaled i).aemeasurable)]
    exact congrArg Measure.pi (funext hLaw)
  have hRtm : Measurable (fun w : VectorBrownianSample m => fun i => retimed i (w i)) :=
    Measurable.of_eval (fun i => (hRetimed i).comp (measurable_pi_apply i))
  have hScl : Measurable (fun w : VectorBrownianSample m => fun i => scaled i (w i)) :=
    Measurable.of_eval (fun i => (hScaled i).comp (measurable_pi_apply i))
  have hObs (w : VectorBrownianSample m) :
      observedRowPath R hR a b x₀ w = collectPath x₀ (fun i => retimed i (w i)) := by
    ext q i
    change x₀ i + Paper.canonicalBrownian
      (R.clock i (max a (min b q)) - R.clock i a).toNNReal (w i) = _
    rw [hclock, hclock, ← mul_sub]
    rfl
  have hReference (w : VectorDisorderBrownianSample m) :
      edgeStoppedReferencePath D g a b x w = lift (fun i => scaled i (w.2 i)) := by
    ext q j
    have hElapsed : ((edgeStopOverlap b q : Level) : ℝ) - (a : ℝ) =
        min (q : ℝ) (b : ℝ) - (a : ℝ) := rfl
    have hClamped :
        (min (q : ℝ) (b : ℝ) - (a : ℝ)).toNNReal = nativeElapsedClock a b q := by
      change (min (q : ℝ) (b : ℝ) - a).toNNReal =
        (max (a : ℝ) (min (b : ℝ) (q : ℝ)) - a).toNNReal
      by_cases h : (a : ℝ) ≤ min (b : ℝ) (q : ℝ)
      · rw [max_eq_right h, min_comm]
      · rw [max_eq_left (le_of_not_ge h), sub_self, Real.toNNReal_zero, min_comm,
          Real.toNNReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    change (anisotropicDisorderInjection m g + anisotropicUnitInput D x +
      anisotropicUnitInput D (disorderVectorBrownian
        (((edgeStopOverlap b q : Level) : ℝ) - a).toNNReal w)) j =
      (anisotropicDisorderInjection m g + anisotropicFieldInjection m
        (WithLp.toLp 2 (fun i => x₀ i + scaled i (w.2 i) q))) j
    rw [hElapsed, hClamped]
    cases j with
    | inl j =>
      simp [anisotropicDisorderInjection, anisotropicUnitInput, anisotropicFieldInjection]
    | inr i =>
      have hDisorder : anisotropicDisorderInjection m g (Sum.inr i) = 0 := rfl
      have hField (u : Field m) : anisotropicFieldInjection m u (Sum.inr i) = u i := rfl
      simp only [PiLp.add_apply, hDisorder, zero_add, anisotropicUnitInput,
        ContinuousLinearMap.comp_apply, hField, anisotropicNoiseMap_apply,
        disorderVectorBrownian, vectorBrownian_apply]
      change Real.sqrt (D.variance i) * x i +
          Real.sqrt (D.variance i) * Paper.canonicalBrownian (nativeElapsedClock a b q) (w.2 i) =
        Real.sqrt (D.variance i) * x i +
          Real.sqrt (D.variance i) *
            Paper.canonicalBrownian
              (varianceClock a b (D.variance i) q / ((Real.sqrt (D.variance i))^2).toNNReal) (w.2 i)
      rw [varianceClock_div a b (D.variance_pos i)]
  rw [edgeReferencePathKernel_apply]
  change ((vectorBrownianMeasure m).map
      (observedRowPath R hR a b x₀)).map _ =
    (vectorDisorderBrownianMeasure m).map (edgeStoppedReferencePath D g a b x)
  rw [funext hObs, funext hReference]
  change ((vectorBrownianMeasure m).map (collectPath x₀ ∘ _)).map
    (retainedAnisotropicPath g) =
      (vectorDisorderBrownianMeasure m).map (lift ∘ (fun w => fun i => scaled i (w i)) ∘ Prod.snd)
  rw [← Measure.map_map (measurable_collectPath x₀) hRtm,
    Measure.map_map (measurable_retainedAnisotropicPath g) (measurable_collectPath x₀),
    hP]
  calc
    _ = (vectorBrownianMeasure m).map (lift ∘ (fun w => fun i => scaled i (w i))) :=
      Measure.map_map hLift hScl
    _ = ((vectorDisorderBrownianMeasure m).map Prod.snd).map
        (lift ∘ (fun w => fun i => scaled i (w i))) := by
      rw [(hasLaw_vectorBrownian_samples_with_disorder m).map_eq]
    _ = _ := Measure.map_map (hLift.comp hScl) measurable_snd

private theorem retainedAnisotropicPath_apply {m : ℕ} (g : AnisotropicDisorder m)
    (P : RetainedRowPath m) (q : Level) :
    retainedAnisotropicPath g P q = anisotropicParameterPoint g (WithLp.toLp 2 (P q)) := by
  ext j
  cases j <;> simp [retainedAnisotropicPath, anisotropicDisorderInjection,
    anisotropicFieldInjection, anisotropicParameterPoint]

private theorem freshEdge_map_nativePath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (D : AnisotropicSpinModel m)
    (hclock : ∀ i q, R.clock i q = D.variance i * (q : ℝ))
    (g : AnisotropicDisorder m) (gR : Couplings m)
    (hU : ∀ (q : Level) (y : Fin m → ℝ), rowPotential R gR q y =
      anisotropicMeasureTailPotential D R.μ q (anisotropicParameterPoint g (WithLp.toLp 2 y)))
    (a b : Level) (hab : a < b) (x : Field m) :
    ((freshEdge R gR a b (fun i => anisotropicNoiseMap D x i)).map
      (observedRowPath R hR a b (fun i => anisotropicNoiseMap D x i))).map
        (retainedAnisotropicPath g) =
      edgePhysicalPathKernel D R.μ a b (g, x) := by
  let x₀ : Fin m → ℝ := fun i => anisotropicNoiseMap D x i
  let F := retainedAnisotropicPath g ∘ observedRowPath R hR a b x₀
  let A := edgePrintedLikelihood D R.μ R.s a b
  have hF : Measurable F :=
    (measurable_retainedAnisotropicPath g).comp (measurable_observedRowPath R hR a b x₀)
  have hfloor : R.s ∈ Icc (0 : ℝ) 1 := ⟨hR.1.1.le, hR.1.2.le⟩
  have hA : Measurable A := by
    have eq : edgeStoppedLikelihood D R.μ a b = A := funext
      (edgeStoppedLikelihood_eq_printed_free_endpoints D R.μ R.s hfloor hR.2.1 a b hab)
    rw [← eq]
    exact measurable_edgeStoppedLikelihood_path D R.μ a b
  have hdensity (P : RetainedRowPath m) :
      retainedPathDensity R gR a b P = A (retainedAnisotropicPath g P) := by
    dsimp only [A]
    simp only [retainedPathDensity, retainedPathLogDensity, ite_eq_right hab.ne,
      edgePrintedLikelihood, edgeLeftCDF, retainedAnisotropicPath_apply, hU]
  change ((freshEdge R gR a b x₀).map (observedRowPath R hR a b x₀)).map
    (retainedAnisotropicPath g) = _
  rw [Measure.map_map (measurable_retainedAnisotropicPath g)
    (measurable_observedRowPath R hR a b x₀),
    freshEdge_eq_retainedPathDensity R hR gR a b x₀ hab.le]
  simp_rw [hdensity]
  change ((vectorBrownianMeasure m).withDensity (fun w => A (F w))).map F = _
  rw [map_withDensity_pullback _ _ hF _ hA]
  have href : (vectorBrownianMeasure m).map F = edgeReferencePathKernel D a b (g, x) := by
    rw [← Measure.map_map (measurable_retainedAnisotropicPath g)
      (measurable_observedRowPath R hR a b x₀)]
    exact observedRowPath_map_nativeReference R hR D hclock g a b x
  rw [href, edgePhysicalPathKernel_apply, edgeReferencePathKernel_apply]
  exact (edge_continuous_path_likelihood_printed D R.μ R.s hfloor hR.2.1 g a b hab x).symm

private theorem edgeEndpoint_eq_nativeTransition_map {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (D : AnisotropicSpinModel m) (hclock : ∀ i q, R.clock i q = D.variance i * (q : ℝ))
    (g : AnisotropicDisorder m) (gR : Couplings m)
    (hU : ∀ (q : Level) (y : Fin m → ℝ), rowPotential R gR q y =
      anisotropicMeasureTailPotential D R.μ q (anisotropicParameterPoint g (WithLp.toLp 2 y)))
    (a b : Level) (hab : a < b) (x : Field m) :
    edgeEndpoint R gR a b (fun i => anisotropicNoiseMap D x i) =
      (anisotropicObservationTransition D R.μ a b (g, x)).map
        (fun z i => anisotropicNoiseMap D z.2 i) := by
  let x₀ : Fin m → ℝ := fun i => anisotropicNoiseMap D x i
  let takeField : AnisotropicObservationState m → (Fin m → ℝ) :=
    fun z i => anisotropicNoiseMap D z.2 i
  let readEnd : C(Level, AnisotropicParameter m) → (Fin m → ℝ) :=
    takeField ∘ edgePathEndpoint D b
  have hTake : Measurable takeField := Measurable.of_eval (fun i =>
    (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap D).measurable.comp measurable_snd))
  have hRead : Measurable readEnd := hTake.comp (measurable_edgePathEndpoint D b)
  have hObs := measurable_observedRowPath R hR a b x₀
  have hPath := freshEdge_map_nativePath R hR D hclock g gR hU a b hab x
  have hMap := congrArg (fun P : Measure C(Level, AnisotropicParameter m) => P.map readEnd) hPath
  have hNative := congrArg (fun (K : Kernel (AnisotropicObservationState m)
      (AnisotropicObservationState m)) => K (g, x))
    (edgePhysicalPathKernel_endpoint_native D R.μ a b hab.le)
  rw [Kernel.map_apply _ (measurable_edgePathEndpoint D b)] at hNative
  have hleft (w : VectorBrownianSample m) :
      readEnd (retainedAnisotropicPath g (observedRowPath R hR a b x₀ w)) = edgeField R a x₀ w b := by
    let P := observedRowPath R hR a b x₀ w
    change (fun i => anisotropicNoiseMap D
        (anisotropicInverseNoiseMap D
          (edgeParameterFieldProjection m (retainedAnisotropicPath g P b))) i) =
      edgeField R a x₀ w b
    rw [anisotropicNoiseMap_inverseNoise, retainedAnisotropicPath_apply]
    have hProj (y : Fin m → ℝ) :
        edgeParameterFieldProjection m (anisotropicParameterPoint g (WithLp.toLp 2 y)) =
          WithLp.toLp 2 y := rfl
    rw [hProj]
    change observedSegment R a b x₀ w b = _
    simp only [observedSegment, min_self, max_eq_right hab.le]
  rw [Measure.map_map hRead (measurable_retainedAnisotropicPath g),
    Measure.map_map (hRead.comp (measurable_retainedAnisotropicPath g)) hObs] at hMap
  change (freshEdge R gR a b x₀).map
    (fun w => readEnd (retainedAnisotropicPath g (observedRowPath R hR a b x₀ w))) = _ at hMap
  simp_rw [hleft] at hMap
  rw [← Measure.map_map hTake (measurable_edgePathEndpoint D b), hNative] at hMap
  exact hMap

end NativeEdge

section PhysicalEntry
open QuantitativeFollowup
open scoped NNReal ENNReal

private def liftPhysicalDisorder {n : ℕ} (g : Couplings n) : AnisotropicDisorder n :=
  WithLp.toLp 2 (fun e : AnisotropicCouplingIndex n =>
    if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0)

private theorem offDiagonal_liftPhysicalDisorder {n : ℕ} (g : Couplings n) :
    standardSKOffDiagonalDisorder (liftPhysicalDisorder g) = g := by
  funext e
  change liftPhysicalDisorder g ⟨e.val, e.property.le⟩ = g e
  simp [liftPhysicalDisorder, e.property]

private theorem physicalClock_eq_native (D : Trial) (ht : oldTime D < 1) (i : Fin D.N) (q : Level) :
    (physicalRow D).clock i q = (anisotropicPhysicalModel D ht).variance i * (q : ℝ) := by
  change fieldSpeed D.β D.ρ * (q : ℝ) = (1 - oldTime D) * D.β^2 * (q : ℝ)
  unfold fieldSpeed oldTime
  ring

private theorem physicalEndpoint_eq_transition (D : Trial) (ht : oldTime D < 1)
    (g : Couplings D.N) (a b : Level) (hab : a < b) (x : Field D.N) :
    edgeEndpoint (physicalRow D) g a b (fun i => anisotropicNoiseMap (anisotropicPhysicalModel D ht) x i) =
      (anisotropicObservationTransition (anisotropicPhysicalModel D ht) D.profile.val
        a b (liftPhysicalDisorder g, x)).map (fun z i => anisotropicNoiseMap (anisotropicPhysicalModel D ht) z.2 i) := by
  have hf := physicalRowPotential_eq_native D ht (liftPhysicalDisorder g)
  simp only [offDiagonal_liftPhysicalDisorder] at hf
  exact edgeEndpoint_eq_nativeTransition_map (physicalRow D) (physicalRow_admissible D)
    (anisotropicPhysicalModel D ht) (physicalClock_eq_native D ht) (liftPhysicalDisorder g) g
    hf a b hab x

private theorem physicalFreshEdge_probability (D : Trial) (ht : oldTime D < 1)
    (g : Couplings D.N) (a b : Level) (x : Fin D.N → ℝ) (hab : a ≤ b) :
    IsProbabilityMeasure (freshEdge (physicalRow D) g a b x) := by
  rcases lt_or_eq_of_le hab with h | rfl
  · let A := anisotropicPhysicalModel D ht
    let x' := anisotropicInverseNoiseMap A (WithLp.toLp 2 x)
    have he : (fun i => anisotropicNoiseMap A x' i) = x := by
      dsimp only [x']
      rw [anisotropicNoiseMap_inverseNoise]
    have hlaw := physicalEndpoint_eq_transition D ht g a b h x'
    change edgeEndpoint (physicalRow D) g a b (fun i => anisotropicNoiseMap A x' i) = _ at hlaw
    rw [he] at hlaw
    have hm : Measurable (fun (z : AnisotropicObservationState D.N) (i : Fin D.N) =>
        anisotropicNoiseMap A z.2 i) :=
      Measurable.of_eval fun i =>
        (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap A).measurable.comp measurable_snd)
    have hprob : IsProbabilityMeasure (edgeEndpoint (physicalRow D) g a b x) := by
      rw [hlaw]
      exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff
      (((measurable_edgeField_fixed (physicalRow D) a b).comp
        (measurable_const.prodMk measurable_id)).aemeasurable)).1 hprob
  · simpa [freshEdge] using (inferInstance : IsProbabilityMeasure (vectorBrownianMeasure D.N))

private theorem physicalRecordKernels (D : Trial) (ht : oldTime D < 1)
    (s : ℕ → Level) (hs : Antitone s) : Marked.RecordKernelsOn (physicalRow D) s := by
  let R := physicalRow D
  have hR := physicalRow_admissible D
  have hc (i : Fin D.N) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hU := Marked.measurable_rowPotential R hc
  let e := rowScheduleKernel R s
  let hMark := rowScheduleKernel_markov R s hc hU (physicalFreshEdge_probability D ht) hs
  intro d T
  have he (z : RowEntrance D.N) :
      rowRecordKernel R s e T z = treeContinuation R z.1 s T z.2 :=
    rowRecordKernel_eq_treeContinuation_of_sfinite R s e
      (fun _ => inferInstance) (rowScheduleKernel_apply R s hc hU) T z
  have heFun : (fun z : RowEntrance D.N => treeContinuation R z.1 s T z.2) =
      ⇑(rowRecordKernel R s e T) := funext fun z => (he z).symm
  refine ⟨heFun.symm ▸ (rowRecordKernel R s e T).measurable, ?_⟩
  intro g x
  let _ := rowRecordKernel_markov R s e hMark T
  rw [← he (g,x)]
  infer_instance

private theorem physicalRoot_eq_offDiagonal (D : Trial) (ht : oldTime D < 1) :
    rowRoot (physicalRow D) = vectorOffDiagonalOuterLaw D.profile.val D.β (oldTime D) D.s := by
  have hU (g : Couplings D.N) : rowPotential (physicalRow D) g 0 0 =
      vectorMeasurePotential D.profile.val D.β (oldTime D) (g, 0) 0 := by
    have h := physicalRowPotential_eq_native D ht (liftPhysicalDisorder g) 0 0
    rw [standardSKOffDiagonalMeasureTailPotential] at h
    change rowPotential (physicalRow D) (standardSKOffDiagonalDisorder (liftPhysicalDisorder g)) 0 0 =
      vectorMeasureTailPotential D.profile.val D.β (oldTime D) (0 : ℝ)
        (standardSKOffDiagonalCompression (liftPhysicalDisorder g)) 0 at h
    rw [vectorMeasureTailPotential_zero _ _ _ ht.le] at h
    simpa only [standardSKOffDiagonalCompression, offDiagonal_liftPhysicalDisorder] using h
  simp only [rowRoot, vectorOffDiagonalOuterLaw, Measure.tilted, rootNormalizer, hU]
  rfl

private theorem rootEdge_eq_nativeWiener (D : Trial) (ht : oldTime D < 1) (g : Couplings D.N)
    (q : Level) (hq : (0 : Level) < q) :
    edgeEndpoint (physicalRow D) g 0 q 0 =
      (vectorBrownianMeasure D.N).map (fun w => nativeStateFromWiener D q (g,w)) := by
  let A := anisotropicPhysicalModel D ht
  let ω := liftPhysicalDisorder g
  let read := fun (z : AnisotropicObservationState D.N) (i : Fin D.N) => anisotropicNoiseMap A z.2 i
  have hread : Measurable read := Measurable.of_eval fun i =>
    (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap A).measurable.comp measurable_snd)
  have he := physicalEndpoint_eq_transition D ht g 0 q hq 0
  simp only [map_zero, PiLp.zero_apply] at he
  change edgeEndpoint (physicalRow D) g 0 q 0 =
    (anisotropicObservationTransition A D.profile.val 0 q (ω,0)).map read at he
  let W : VectorBrownianSample D.N → VectorWienerPath D.N := fun w i => canonicalFutureBrownianPath 0 (w i)
  have hW : Measurable W := Measurable.of_eval fun i =>
    (measurable_canonicalFutureBrownianPath 0).comp (measurable_pi_apply i)
  have hWlaw : (vectorBrownianMeasure D.N).map W = vectorWienerMeasure D.N := by
    unfold vectorBrownianMeasure
    rw [Measure.pi_map_pi (f := fun _ => canonicalFutureBrownianPath 0)
      (fun _ => (measurable_canonicalFutureBrownianPath 0).aemeasurable)]
    simp only [canonicalFutureBrownianPath_law]
    rfl
  have ht' : Measurable (fun V : VectorWienerPath D.N =>
      anisotropicObservationNoiseAdvance A D.profile.val 0 q ((ω,0),V)) :=
    (measurable_anisotropicObservationNoiseAdvance A D.profile.val 0 q).comp measurable_prodMk_left
  rw [he, anisotropicObservationTransition_apply]
  change ((vectorWienerMeasure D.N).map (fun V =>
    anisotropicObservationNoiseAdvance A D.profile.val 0 q ((ω,0),V))).map read = _
  rw [← hWlaw, Measure.map_map ht' hW, Measure.map_map hread (ht'.comp hW)]
  congr 1
  funext w
  have e := anisotropicMeasureState_restart A D.profile.val 0 q hq.le (ω,w)
  have hz : ((0 : Level) : ℝ) = 0 := rfl
  simp only [hz, anisotropicMeasureState_zero, map_zero, Real.toNNReal_zero] at e
  have hn := standardSKOffDiagonalMeasureState D.profile.val D.β (oldTime D)
    D.positiveBeta.ne' ht q q.property (ω,w)
  change anisotropicMeasureState A D.profile.val (q : ℝ) (ω,w) =
    vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal
      ((standardSKOffDiagonalDisorder ω,0),w) at hn
  rw [show standardSKOffDiagonalDisorder ω = g from offDiagonal_liftPhysicalDisorder g] at hn
  exact congrArg WithLp.ofLp (e.symm.trans hn)

private theorem singleFork_stemEntryLaw_native (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (hq : (0 : Level) < q) (G : OriginalTree 2) (hG : IsSingleForkOriginal q G) :
    stemEntryLaw D G 0 q = (physicalLaw D).map (nativeEnteringState D q) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hq' : Antitone (singleForkSchedule q) := by
    obtain ⟨hs, _⟩ := hG
    exact hs
  rw [singleFork_stemEntryLaw_eq_endpoint D q G hG (physicalRecordKernels D ht _ hq'),
    nativeEnteringState_law, ← physicalRoot_eq_offDiagonal D ht, Measure.prod]
  let P := rowRoot (physicalRow D)
  let W := vectorBrownianMeasure D.N
  let f := fun z : Couplings D.N × VectorBrownianSample D.N => (z.1, nativeStateFromWiener D q z)
  let lift := fun g : Couplings D.N => W.map (Prod.mk g)
  have hf : Measurable f := by
    refine measurable_fst.prodMk ?_
    exact ((WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp
      ((measurable_vectorMeasureJointState D.profile.val D.β (oldTime D)
        (oldTimeBound D) (q : ℝ).toNNReal).snd.comp
          ((measurable_id.prodMk measurable_const).prodMap measurable_id)))
  have hm : Measurable lift := Measurable.map_prodMk_left
  change P.bind _ = (P.bind lift).map f
  rw [map_bind_measure _ _ hm _ hf]
  apply congrArg P.bind
  funext g
  let readState (w : VectorBrownianSample D.N) := nativeStateFromWiener D q (g,w)
  have hread : Measurable readState :=
    (hf.comp (measurable_prodMk_left : Measurable (Prod.mk g : VectorBrownianSample D.N →
      Couplings D.N × VectorBrownianSample D.N))).snd
  rw [rootEdge_eq_nativeWiener D ht g q hq]
  change (W.map readState).map (Prod.mk g) = (W.map (Prod.mk g)).map f
  rw [Measure.map_map measurable_prodMk_left hread, Measure.map_map hf measurable_prodMk_left]
  rfl

end PhysicalEntry

private theorem singleForkAppends_nonempty_of_realization (hReal : SourceRealizationStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hD : SectionFive D K tag) (q : Level) :
    Nonempty (singleForkAppendsChoice D q) := by
  have hs : Antitone (singleForkSchedule q) := by
    apply antitone_nat_of_succ_le
    intro j
    obtain rfl | rfl | j := j
    · exact q.property.2
    · exact q.property.1
    · exact le_rfl
  let G : OriginalTree 2 := ⟨2,singleForkTree,singleForkSchedule q,⟨hs,rfl,rfl⟩,singleForkLabels⟩
  obtain ⟨hHistory, hChoices⟩ := Marked.oldAndFreshAttachmentsV2_of_realization hReal
  obtain ⟨A, hA⟩ := hChoices D K tag ⟨hD.1, hD.2.1,hD⟩
  obtain ⟨H, hOriginal, hNext, hMarks, _⟩ :=
    hHistory 2 1 G (fun _ => [.advance]) (by decide) (fun _ => ⟨1,rfl⟩)
  exact ⟨⟨Marked.connectedAppendsOfRealized H (by decide) A hA,
    ⟨hs,hOriginal⟩, hMarks 0, hNext⟩⟩

private theorem taggedPrefix_factor (hRecord : CompensatedSourcePrunedRecordLawStatement)
    (hClock : VarianceMapTransportStatement) (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (htag : tag ≠ .ordinary) (hD : SectionFive D K tag)
    (q : Level) (hq : prescribedOriginal D q) (A : singleForkAppendsChoice D q) :
    singleForkTaggedPrefixWith D q A.val =
      (sourcePrefactor D false * restrictedCumulantSum D A.val 0 1 q q) * singleForkPrefixVariance D q := by
  have hρ : 0 < D.ρ := by
    have h := hClock D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h.1.1.1
    | middle => exact h.1.1.1
  exact taggedPrefix_factor_of_stemLaw hRecord.2.2.2.2.1 hRecord.2.2.2.2.2
    D (physicalRow_admissible D) q A
    (singleFork_stemEntryLaw_native D hρ q hq.1.1 A.val.base.original A.property.1)
    (measurable_nativeEnteringState D q)

section RankedMeasurability
open scoped ENNReal

private theorem measurable_rankMeasure {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hl : ∀ i, Measurable (fun t => (T t).level i))
    (hp : ∀ i, Measurable (fun t => (T t).level ((T t).parent i)))
    (hd : ∀ i, Measurable (fun t => outgoingCount (T t) i)) :
    Measurable (fun t => addressRankMeasure D (T t)) := by
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  simp only [addressRankMeasure, Measure.finsetSum_apply, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul]
  apply Finset.measurable_sum
  intro i _
  refine Measurable.add (Measurable.mul_const ?_
    ((Measure.dirac (.inl i : AddressChoice v)) S)) ?_
  · exact (((measurable_of_countable (fun n : ℕ => (n : ℝ) - 1)).comp (hd i)).mul
      ((Paper.parisiCDF_measurable D.profile.val).comp (measurable_subtype_coe.comp (hl i)))).ennreal_ofReal
  · let f : ℝ → AddressChoice v := fun w => .inr (i,w)
    have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
    let U := fun t => {w | legalAddress (T t) (i, freeQuantile D w)}
    let V := {p : I × ℝ | p.2 ∈ U p.1}
    have hq : Measurable (fun p : I × ℝ => freeQuantile D p.2) :=
      (measurable_freeQuantile D).comp measurable_snd
    have hlo := measurable_subtype_coe.comp ((hp i).comp (measurable_fst : Measurable (Prod.fst : I × ℝ → I)))
    have hhi := measurable_subtype_coe.comp ((hl i).comp (measurable_fst : Measurable (Prod.fst : I × ℝ → I)))
    have hv : MeasurableSet V :=
      (measurableSet_eq_fun hq ((hl i).comp measurable_fst)).union
        ((measurableSet_lt hlo (measurable_subtype_coe.comp hq)).inter
          (measurableSet_lt (measurable_subtype_coe.comp hq) hhi))
    have hu (t : I) : MeasurableSet (U t) := (show Measurable (fun w : ℝ => (t,w)) from measurable_prodMk_left) hv
    let F := (V ∩ Prod.snd ⁻¹' (f ⁻¹' S)).indicator (fun _ : I × ℝ => (1 : ℝ≥0∞))
    have hF : Measurable F := measurable_const.indicator (hv.inter (measurable_snd (hf hS)))
    have hEq (t : I) : (((freeRanks D.s).restrict (U t)).map f) S =
        ∫⁻ w, F (t,w) ∂freeRanks D.s := by
      rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS)]
      have he : (fun w => F (t,w)) = ((f ⁻¹' S) ∩ U t).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) := by
        funext w
        by_cases hu' : w ∈ U t <;> by_cases hv' : f w ∈ S <;> simp [F, V, hu', hv']
      rw [he]
      change _ = ∫⁻ w, ((f ⁻¹' S) ∩ U t).indicator (1 : ℝ → ℝ≥0∞) w ∂freeRanks D.s
      exact (lintegral_indicator_one ((hf hS).inter (hu t))).symm
    let _ : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
    change Measurable (fun t => (((freeRanks D.s).restrict (U t)).map f) S)
    simp_rw [hEq]
    exact hF.lintegral_prod_right'

private theorem finiteKernel_rankMeasure {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hm : Measurable (fun t => addressRankMeasure D (T t))) :
    IsFiniteKernel (⟨_,hm⟩ : Kernel I (AddressChoice v)) := by
  have hFin : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
  refine ⟨⟨∑ _ : Fin (v+1), (ENNReal.ofReal (v+1+k:ℝ) + (freeRanks D.s) univ), ?_, ?_⟩⟩
  · exact ENNReal.sum_lt_top.2 (fun _ _ => ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,measure_lt_top _ _⟩)
  · intro t
    change addressRankMeasure D (T t) univ ≤ _
    simp only [addressRankMeasure, Measure.finsetSum_apply, Measure.add_apply, Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    · have hDeg : (outgoingCount (T t) i : ℝ) ≤ (v+1+k : ℝ) := by
        unfold outgoingCount
        exact_mod_cast (add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)).trans
          (by simp)
      have hC := Paper.parisiCDF_le_one D.profile.val ((T t).level i)
      have hNonneg := Paper.parisiCDF_nonneg D.profile.val ((T t).level i)
      apply ENNReal.ofReal_le_ofReal
      by_cases hpos : 0 ≤ (outgoingCount (T t) i : ℝ) - 1
      · exact (mul_le_of_le_one_right hpos hC).trans (by linarith)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hNonneg).trans (by positivity)
    · rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
      exact Measure.restrict_le_self (s := _) (μ := _) _

private theorem measurable_rankedEvaluation {I : Type} [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k)
    (hm : Measurable (fun t => addressRankMeasure D (T t)))
    (F : I → RankedSourceTests v k)
    (hold : ∀ i j, Measurable (fun t => (F t).oldPair i j))
    (hfresh : ∀ i, Measurable (fun p : I × AddressChoice v => (F p.1).oldFresh i p.2))
    (hsep : Measurable (fun p : (I × AddressChoice v) × AddressChoice v =>
      (F p.1.1).separate p.1.2 p.2))
    (hsame : Measurable (fun p : I × AddressChoice v =>
      cdf D (choiceAddress D (T p.1) p.2).2 * (F p.1).same p.2))
    (hbranch : Measurable (fun p : (I × AddressChoice v) × ℝ =>
      if (choiceAddress D (T p.1.1) p.1.2).2 < freeQuantile D p.2
      then (F p.1.1).branch p.1.2 p.2 else 0))
    (hind : Measurable (fun p : I × ℝ => (F p.1).independent p.2)) :
    Measurable (fun t => rankedSourceEvaluation D (T t) (F t)) := by
  let κ : Kernel I (AddressChoice v) := ⟨_, hm⟩
  let _ : IsFiniteKernel κ := finiteKernel_rankMeasure D T hm
  let τ : Kernel (I × AddressChoice v) (AddressChoice v) :=
    κ.comap Prod.fst measurable_fst
  have h₀ : Measurable (fun t => ∑ i : Fin k, ∑ j : Fin k,
      if i = j then (0:ℝ) else (F t).oldPair i j) := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    by_cases h : i = j <;> simp [h, hold]
  have h₁ : Measurable (fun t => ∑ i : Fin k, ∫ a, (F t).oldFresh i a ∂κ t) :=
    Finset.measurable_sum _ (fun i _ => ((hfresh i).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ)).measurable)
  have h₂ : Measurable (fun t => ∫ a, ∫ b, (F t).separate a b ∂κ t ∂κ t) :=
    ((hsep.stronglyMeasurable.integral_kernel_prod_right' (κ := τ)).integral_kernel_prod_right'
      (κ := κ)).measurable
  have h₃ := (hsame.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hFin : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
  have hB : Measurable (fun p : I × AddressChoice v =>
      ∫ w, (if (choiceAddress D (T p.1) p.2).2 < freeQuantile D w
       then (F p.1).branch p.2 w else 0) ∂freeRanks D.s) :=
    hbranch.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (p : I × AddressChoice v) :
      (∫ w, (if (choiceAddress D (T p.1) p.2).2 < freeQuantile D w
       then (F p.1).branch p.2 w else 0) ∂freeRanks D.s) =
      ∫ w in {w | (choiceAddress D (T p.1) p.2).2 < freeQuantile D w},
        (F p.1).branch p.2 w ∂freeRanks D.s :=
    integral_indicator ((measurable_freeQuantile D) measurableSet_Ioi)
  simp_rw [hEq] at hB
  have h₄ := (hB.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have h₅ : Measurable (fun t => ∫ w, (F t).independent w ∂freeRanks D.s) :=
    hind.stronglyMeasurable.integral_prod_right'.measurable
  exact (((h₀.sub (h₁.const_mul 2)).add h₂).add h₃).add h₄ |>.add (h₅.const_mul D.s)

end RankedMeasurability

section MeetMatrices

private def genealogyCode {d : ℕ} : FiniteTerminalGenealogy d → ℕ
  | .leaf => 0
  | .advance U => 3 * genealogyCode U + 1
  | .fork U V => 3 * Nat.pair (genealogyCode U) (genealogyCode V) + 2

private theorem genealogyCode_injective (d : ℕ) :
    Function.Injective (genealogyCode (d := d)) := by
  intro U
  induction U with
  | leaf =>
    intro V h
    cases V with
    | leaf => rfl
    | fork X Y => simp only [genealogyCode] at h; omega
  | advance U ih =>
    intro V h
    cases V with
    | advance W =>
      have he : genealogyCode U = genealogyCode W := by simp only [genealogyCode] at h; omega
      exact congrArg FiniteTerminalGenealogy.advance (ih he)
    | fork X Y => simp only [genealogyCode] at h; omega
  | fork U V ihU ihV =>
    intro W h
    cases W with
    | leaf => simp only [genealogyCode] at h; omega
    | advance W => simp only [genealogyCode] at h; omega
    | fork X Y =>
      have he : Nat.pair (genealogyCode U) (genealogyCode V) =
          Nat.pair (genealogyCode X) (genealogyCode Y) := by
        simp only [genealogyCode] at h
        omega
      have h₁ : genealogyCode U = genealogyCode X :=
        by simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) he
      have h₂ : genealogyCode V = genealogyCode Y :=
        by simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) he
      rw [ihU h₁, ihV h₂]

private abbrev ScheduledTemplate (k m : ℕ) :=
  (d : ℕ) × (T : FiniteTerminalGenealogy d) × (Fin k ≃ SpinAddress T) ×
    (Fin (d+1) → Fin m)

private theorem countable_scheduledTemplate (k m : ℕ) : Countable (ScheduledTemplate k m) := by
  let _ (d : ℕ) : Countable (FiniteTerminalGenealogy d) :=
    (genealogyCode_injective d).countable
  have addr {d : ℕ} (T : FiniteTerminalGenealogy d) : Countable (SpinAddress T) := by
    induction T with
    | leaf => exact (inferInstance : Countable Unit)
    | advance _ ih => exact ih
    | fork U V hU hV =>
      let _ := hU
      let _ := hV
      exact (inferInstance : Countable (SpinAddress U ⊕ SpinAddress V))
  let _ {d : ℕ} (T : FiniteTerminalGenealogy d) : Countable (Fin k ≃ SpinAddress T) := by
    let _ := addr T
    have hinj : Function.Injective (fun e : Fin k ≃ SpinAddress T => (e : Fin k → SpinAddress T)) :=
      fun _ _ h => Equiv.ext (fun i => congrFun h i)
    exact hinj.countable
  infer_instance

private def templateSchedule {k m : ℕ} (C : ScheduledTemplate k m)
    (U : Fin m → Level) (j : ℕ) : Level :=
  if h : j ≤ C.1 then U (C.2.2.2 ⟨j, Nat.lt_succ_of_le h⟩) else 0

private def spinMomentOnRow {n : ℕ} (D : Trial) (F : (Fin n → Configuration 1) → ℝ)
    (G : OriginalTree n) : ℝ :=
  ∫ z, F (fun i => spinAt (E := VectorBrownianSample 1) (G.labels i) z.2)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

private theorem spinMoment_congr_meets (hMarginal : OriginalMarginalStatement)
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (hv : Monotone (varianceMap D)) (hv₀ : varianceMap D 0 = 0) (hv₁ : varianceMap D 1 = 1)
    {n : ℕ} (hn : 2 ≤ n) (F : (Fin n → Configuration 1) → ℝ) (G J : OriginalTree n)
    (h : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel J.level (J.labels i) (J.labels j)) :
    spinMomentOnRow D F G = spinMomentOnRow D F J := by
  let retime (X : OriginalTree n) : OriginalTree n :=
    { X with level := varianceMap D ∘ X.level
             schedule := ⟨hv.comp_antitone X.schedule.1, by rw [Function.comp_apply, X.schedule.2.1,hv₁],
              by rw [Function.comp_apply, X.schedule.2.2,hv₀]⟩ }
  let B := retime J
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let A : Graft n :=
    ⟨B.depth, B.tree, B.level, B.schedule, B.labels, B.labels.injective, B.labels a, B.labels b,
      fun he => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val (B.labels.injective he)),
      fun x => Or.inl (B.labels.surjective x)⟩
  let read (X : OriginalTree n) := fun (z : RepresentativeNativeSample 1 X) i =>
    spinAt (E := VectorBrownianSample 1) (X.labels i) z.2
  have hm (X : OriginalTree n) : Measurable (read X) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin X.tree (X.labels i)).comp measurable_snd
  have hM := hMarginal 1 n (responseScalarRow D) hR (retime G) A (by omega)
    (fun i j => congrArg (varianceMap D) (h i j))
  change (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map (read G) =
    (rawLaw (responseScalarRow D) (varianceMap D ∘ J.level) J.tree).map (read J) at hM
  unfold spinMomentOnRow
  rw [← integral_map (hm G).aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    hM, integral_map (hm J).aemeasurable (measurable_of_countable F).aestronglyMeasurable]

private def floorToLevels {m : ℕ} (U : Fin m → Level) (x : Level) : Level :=
  Finset.univ.sup (fun j => if U j ≤ x then U j else 0)

private theorem floorToLevels_le {m : ℕ} (U : Fin m → Level) (x : Level) :
    floorToLevels U x ≤ x := by
  apply Finset.sup_le
  intro i _
  split_ifs with h
  · exact h
  · exact x.property.1

private theorem floorToLevels_fix {m : ℕ} (U : Fin m → Level) (i : Fin m) :
    floorToLevels U (U i) = U i := by
  apply le_antisymm (floorToLevels_le U _)
  simpa only [floorToLevels, ite_eq_left le_rfl] using
    (Finset.le_sup (f := fun j => if U j ≤ U i then U j else 0) (Finset.mem_univ i))

private theorem floorToLevels_mono {m : ℕ} (U : Fin m → Level) : Monotone (floorToLevels U) := by
  intro x y h
  apply Finset.sup_le
  intro j _
  split_ifs with hj
  · have h' := Finset.le_sup (f := fun i => if U i ≤ y then U i else 0) (Finset.mem_univ j)
    simpa only [floorToLevels, ite_eq_left (hj.trans h)] using h'
  · exact (floorToLevels U y).property.1

private theorem floorToLevels_in_range {m : ℕ} (U : Fin m → Level) (h₀ : ∃ i, U i = 0)
    (x : Level) : ∃ i, U i = floorToLevels U x := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    obtain ⟨i, _⟩ := h₀
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hne (fun i => if U i ≤ x then U i else 0)
  by_cases h : U j ≤ x
  · exact ⟨j, (by simpa only [floorToLevels, ite_eq_left h] using hj.symm)⟩
  · simp only [ite_eq_right h] at hj
    obtain ⟨i, hi⟩ := h₀
    exact ⟨i, hi.trans hj.symm⟩

private theorem measurable_spinMoment_of_meets {I : Type} [MeasurableSpace I] {n m : ℕ}
    (hMarginal : OriginalMarginalStatement) (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (hv : Monotone (varianceMap D)) (hv₀ : varianceMap D 0 = 0) (hv₁ : varianceMap D 1 = 1)
    (hn : 2 ≤ n) (G : I → OriginalTree n) (F : (Fin n → Configuration 1) → ℝ)
    (u : I → Fin m → Level) (hu : ∀ i, Measurable (fun x => u x i))
    (h₀ : ∀ x, ∃ i, u x i = 0) (h₁ : ∀ x, ∃ i, u x i = 1)
    (mMeet : I → Fin n → Fin n → Level) (hm : ∀ i j, Measurable (fun x => mMeet x i j))
    (hReal : ∀ x i j, meetLevel (G x).level ((G x).labels i) ((G x).labels j) = mMeet x i j)
    (hCover : ∀ x i j, ∃ z, u x z = mMeet x i j) :
    Measurable (fun x => spinMomentOnRow D F (G x)) := by
  let _ : Countable (ScheduledTemplate n m) := countable_scheduledTemplate n m
  let L (c : ScheduledTemplate n m) (x : I) := templateSchedule c (u x)
  have hL (c) (j : ℕ) : Measurable (fun x : I => L c x j) := by
    by_cases hj : j ≤ c.1
    · simpa only [L, templateSchedule,dite_eq_left hj] using hu (c.2.2.2 ⟨j,Nat.lt_succ_of_le hj⟩)
    · simp only [L, templateSchedule,dite_eq_right hj,measurable_const]
  let S (c : ScheduledTemplate n m) : Set I := {x | Antitone (L c x) ∧ L c x 0 = 1 ∧
    L c x c.1 = 0 ∧ ∀ i j, meetLevel (L c x) (c.2.2.1 i) (c.2.2.1 j) = mMeet x i j}
  have hS (c) : MeasurableSet (S c) := by
    have hanti : MeasurableSet {x : I | Antitone (L c x)} := by
      change MeasurableSet {x : I | ∀ i j : ℕ, i ≤ j → L c x j ≤ L c x i}
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter (fun i => MeasurableSet.iInter fun j => ?_)
      by_cases h : i ≤ j
      · simpa [h] using
          measurableSet_le (measurable_subtype_coe.comp (hL c j))
            (measurable_subtype_coe.comp (hL c i))
      · simp [h]
    refine hanti.inter ((measurableSet_eq_fun (hL c 0) measurable_const).inter
      ((measurableSet_eq_fun (hL c c.1) measurable_const).inter ?_))
    change MeasurableSet {x : I | ∀ i j : Fin n,
      meetLevel (L c x) (c.2.2.1 i) (c.2.2.1 j) = mMeet x i j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
      measurableSet_eq_fun (hL c _) (hm i j)))
  have hExists (x : I) : ∃ c : ScheduledTemplate n m, x ∈ S c := by
    let Q := floorToLevels (u x) ∘ (G x).level
    have hAnt : Antitone Q := (floorToLevels_mono _).comp_antitone (G x).schedule.1
    have ha₀ : Q (G x).depth = 0 := by
      obtain ⟨i, hi⟩ := h₀ x
      change floorToLevels (u x) ((G x).level (G x).depth) = 0
      rw [(G x).schedule.2.2, ← hi, floorToLevels_fix]
    have ha₁ : Q 0 = 1 := by
      obtain ⟨i, hi⟩ := h₁ x
      change floorToLevels (u x) ((G x).level 0) = 1
      rw [(G x).schedule.2.1, ← hi, floorToLevels_fix]
    have hSelect (j : Fin ((G x).depth+1)) : ∃ i, u x i = Q j :=
      floorToLevels_in_range (u x) (h₀ x) _
    choose slot hslot using hSelect
    let c : ScheduledTemplate n m := ⟨(G x).depth, (G x).tree, (G x).labels, slot⟩
    have hc : L c x = Q := by
      funext j
      by_cases hj : j ≤ (G x).depth
      · unfold L templateSchedule
        rw [dite_eq_left hj]
        exact hslot ⟨j,Nat.lt_succ_of_le hj⟩
      · have hq : Q j = 0 := le_antisymm ((hAnt (by omega)).trans_eq ha₀) (Q j).property.1
        unfold L templateSchedule
        rw [dite_eq_right hj, hq]
    refine ⟨c, ?_⟩
    change Antitone (L c x) ∧ L c x 0 = 1 ∧ L c x (G x).depth = 0 ∧
      ∀ i j, L c x (observationCommonLevel (G x).tree ((G x).labels i) ((G x).labels j)) = mMeet x i j
    rw [hc]
    refine ⟨hAnt,ha₁,ha₀,fun i j => ?_⟩
    obtain ⟨z, hz⟩ := hCover x i j
    change floorToLevels (u x) (meetLevel (G x).level ((G x).labels i) ((G x).labels j)) = mMeet x i j
    rw [hReal, ← hz, floorToLevels_fix]
  let value (c : ScheduledTemplate n m) (x : I) :=
    ∫ z, F (fun i => spinAt (E := VectorBrownianSample 1) (c.2.2.1 i) z.2)
      ∂rawLaw (responseScalarRow D) (varianceMap D ∘ L c x) c.2.1
  have hValue (c) : Measurable (value c) := by
    have hVm := hv.measurable
    exact Marked.scheduledRecordIntegral (responseScalarRow D) hR _ (fun j => hVm.comp (hL c j)) c.2.1
      ((measurable_of_countable F).comp (Measurable.of_eval fun i =>
        (measurable_observationLeafSpin c.2.1 (c.2.2.1 i)).comp measurable_snd))
  have hAgree (c) (x : I) (hx : x ∈ S c) : spinMomentOnRow D F (G x) = value c x := by
    let J : OriginalTree n := ⟨c.1,c.2.1,L c x,⟨hx.1,hx.2.1,hx.2.2.1⟩,c.2.2.1⟩
    exact spinMoment_congr_meets hMarginal D hR hv hv₀ hv₁ hn F (G x) J
      (fun i j => (hReal x i j).trans (hx.2.2.2 i j).symm)
  intro B hB
  have hrepr : (fun x => spinMomentOnRow D F (G x)) ⁻¹' B =
      ⋃ c : ScheduledTemplate n m, S c ∩ (value c) ⁻¹' B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := hExists x
      exact ⟨c,hc,hAgree c x hc ▸ hx⟩
    · rintro ⟨c,hc,hx⟩
      exact (hAgree c x hc).symm ▸ hx
  rw [hrepr]
  exact MeasurableSet.iUnion (fun c => (hS c).inter (hValue c hB))

end MeetMatrices

section AppendMeets

private theorem onAncestry_split {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    onAncestry T a b ↔ a = b ∨ onAncestry T a (T.parent b) := by
  constructor
  · rintro ⟨n,_,hn⟩
    cases n with
    | zero => exact Or.inl hn.symm
    | succ n => exact Or.inr (ancestry_of_ascend T ((ascend_from_parent T b n).symm.trans hn))
  · rintro (rfl | ⟨n,_,hn⟩)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · exact ancestry_of_ascend T ((ascend_from_parent T b n).trans hn)

private theorem onAncestry_trans {v k : ℕ} (T : MarkedSkeleton v k) {a b c : Fin (v+1)}
    (hab : onAncestry T a b) (hbc : onAncestry T b c) : onAncestry T a c := by
  obtain ⟨m,_,hm⟩ := hab
  obtain ⟨n,_,hn⟩ := hbc
  apply ancestry_of_ascend T (n := n+m)
  have hadd (j : ℕ) : ascend T c (n+j) = ascend T (ascend T c n) j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg T.parent ih
  rw [hadd,hn,hm]

private theorem onAncestry_level_le {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v+1)}
    (h : onAncestry T a b) : T.level a ≤ T.level b := by
  obtain ⟨n,_,rfl⟩ := h
  exact ascend_level_le T b n

private def commonVertices {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    Finset (Fin (v+1)) :=
  Finset.univ.filter (fun i => onAncestry T i a ∧ onAncestry T i b)

private theorem commonVertices_nonempty {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    (commonVertices T a b).Nonempty := by
  refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
  · exact ancestry_of_ascend T (T.ascend_eq_root a a.val le_rfl)
  · exact ancestry_of_ascend T (T.ascend_eq_root b b.val le_rfl)

private theorem addressMeet_vertices {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    addressMeet T (a,T.level a) (b,T.level b) = (commonVertices T a b).sup T.level := by
  let C := commonVertices T a b
  have h (x y : Fin (v+1)) (hxy : onAncestry T x y) :
      (commonVertices T x y).sup T.level = T.level x := by
    refine le_antisymm (Finset.sup_le (fun i hi => ?_)) (Finset.le_sup (f := T.level) ?_)
    · exact onAncestry_level_le T (Finset.mem_filter.mp hi).2.1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0,Nat.zero_le _,rfl⟩,hxy⟩
  unfold addressMeet
  dsimp only
  by_cases he : a = b
  · subst b
    simp only [ite_true,min_self]
    exact (h a a ⟨0,Nat.zero_le _,rfl⟩).symm
  rw [ite_eq_right he]
  by_cases ha : onAncestry T a b
  · rw [ite_eq_left ha,h a b ha]
  rw [ite_eq_right ha]
  by_cases hb : onAncestry T b a
  · rw [ite_eq_left hb, show commonVertices T a b = commonVertices T b a by
        ext i; simp only [commonVertices, Finset.mem_filter, Finset.mem_univ,true_and,and_comm],
      h b a hb]
  rw [ite_eq_right hb]
  let S : Set ℝ := {r | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}
  obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_sup C (commonVertices_nonempty T a b) T.level
  have hi' := (Finset.mem_filter.mp hi).2
  have hm : ((C.sup T.level : Level) : ℝ) ∈ S := ⟨i,hi'.1,hi'.2,congrArg Subtype.val heq⟩
  have hub : ∀ r ∈ S, r ≤ ((C.sup T.level : Level) : ℝ) := by
    rintro r ⟨j,hj₁,hj₂,rfl⟩
    exact Finset.le_sup (f := T.level) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj₁,hj₂⟩)
  have hs : sSup S = ((C.sup T.level : Level) : ℝ) :=
    le_antisymm (csSup_le ⟨_,hm⟩ hub) (le_csSup ⟨_,hub⟩ hm)
  change projIcc 0 1 (by norm_num) (sSup S) = C.sup T.level
  rw [hs,projIcc_of_mem _ (C.sup T.level).property]

private theorem vertexMeet_parent {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : Fin (v+1)) (h : ¬ onAncestry T b a) :
    addressMeet T (a,T.level a) (b,T.level b) =
      addressMeet T (a,T.level a) (T.parent b,T.level (T.parent b)) := by
  simp only [addressMeet_vertices]
  congr 1
  ext j
  simp only [commonVertices, Finset.mem_filter, Finset.mem_univ,true_and,onAncestry_split T j b]
  exact ⟨fun ⟨hj,hh⟩ => ⟨hj,hh.resolve_left (fun e => h (e ▸ hj))⟩,
    fun ⟨hj,hh⟩ => ⟨hj,Or.inr hh⟩⟩

private theorem legalChoice_address {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    {a : AddressChoice v} (ha : legalChoice D T a) :
    legalAddress T (choiceAddress D T a) := by
  cases a with
  | inl _ => exact Or.inl rfl
  | inr _ => exact ha.2

private theorem located_meet {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (i j : Fin (B.after.vertices+1)) (hi : Located B a i) (hj : Located B b j) :
    addressMeet B.after.skeleton (i,B.after.skeleton.level i) (j,B.after.skeleton.level j) =
      addressMeet H.skeleton a b := by
  have e := B.keep.ancestry a b ha hb
  change B.keep.point a = _ at hi
  change B.keep.point b = _ at hj
  rwa [hi,hj] at e

private theorem located_terminal {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (i : Fin k) :
    Located B (H.skeleton.terminal i,1) (B.after.skeleton.terminal (B.keep.spin i)) := by
  rw [← H.skeleton.ends i, ← B.keep.terminals i]
  exact B.keep.keep_vertex (H.skeleton.terminal i)

private theorem freshExit_meet {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (q : Fin (B.after.vertices+1)) (l : Fin B.arity) (h : FreshExit B q l)
    (a : Fin (B.after.vertices+1)) (hneq : a ≠ B.after.skeleton.terminal l) :
    addressMeet B.after.skeleton (a,B.after.skeleton.level a) (B.after.skeleton.terminal l,1) =
      addressMeet B.after.skeleton (a,B.after.skeleton.level a) (q,B.after.skeleton.level q) := by
  let T := B.after.skeleton
  let t := T.terminal l
  have ht : T.level t = 1 := T.ends l
  change addressMeet T (a,T.level a) (t,1) = addressMeet T (a,T.level a) (q,T.level q)
  rw [← ht]
  have hp := h.2
  change (if T.level q = 1 then t = q else t ≠ 0 ∧ T.parent t = q ∧ OutsideOld B t) at hp
  split at hp
  · rw [hp]
  · have hno : ¬ onAncestry T t a := by
      intro ha
      have hl := ancestry_level_lt T ha (Ne.symm hneq)
      exact ((lt_of_eq_of_lt ht.symm hl).not_ge (T.level a).property.2)
    rw [vertexMeet_parent T a t hno,hp.2.1]

private theorem freshExit_old_pairMeet (hSame : SameOriginalTerminalStatement)
    {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (b : TreeAddress H.vertices) (hb : legalAddress H.skeleton b)
    (q : Fin (B.after.vertices+1)) (hq : Located B b q)
    (l : Fin B.arity) (h : FreshExit B q l) (j : Fin k) :
    pairMeet B.after.original (B.keep.spin j,l) =
      addressMeet H.skeleton (H.skeleton.terminal j,1) b := by
  let T := B.after.skeleton
  let a := T.terminal (B.keep.spin j)
  have hm := hSame B.after.vertices B.arity T B.after.original ⟨B.after.contraction⟩ (B.keep.spin j) l
  change pairMeet B.after.original (B.keep.spin j,l) = addressMeet T (a,1) (T.terminal l,1) at hm
  have ha : (a, (1 : Level)) = (a,T.level a) := Prod.ext rfl (T.ends (B.keep.spin j)).symm
  rw [hm, ha]
  have hx := located_meet B (H.skeleton.terminal j,1) b (Or.inl (H.skeleton.ends j).symm) hb
    a q (located_terminal B j) hq
  have hp := h.2
  change (if T.level q = 1 then T.terminal l = q else T.terminal l ≠ 0 ∧
    T.parent (T.terminal l) = q ∧ OutsideOld B (T.terminal l)) at hp
  by_cases hq₁ : T.level q = 1
  · rw [ite_eq_left hq₁] at hp
    have hc : (T.terminal l, (1 : Level)) = (q,T.level q) := Prod.ext hp hq₁.symm
    rw [hc]
    exact hx
  · rw [ite_eq_right hq₁] at hp
    have hloc : Located B (H.skeleton.terminal j,1) a := located_terminal B j
    have hLegal : legalAddress H.skeleton (H.skeleton.terminal j,1) := Or.inl (H.skeleton.ends j).symm
    have hne : a ≠ T.terminal l := fun e => hp.2.2 _ hLegal (e ▸ hloc)
    rw [freshExit_meet B q l h a hne]
    exact hx

private theorem ancestry_comparable {v k : ℕ} (T : MarkedSkeleton v k) {a b c : Fin (v+1)}
    (ha : onAncestry T a c) (hb : onAncestry T b c) :
    onAncestry T a b ∨ onAncestry T b a := by
  have hstep (n m : ℕ) : ascend T c (n+m) = ascend T (ascend T c n) m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg T.parent ih
  obtain ⟨a',_,ha⟩ := ha
  obtain ⟨b',_,hb⟩ := hb
  rcases le_total a' b' with h | h
  · right
    apply ancestry_of_ascend T (n := b'-a')
    rw [← ha, ← hstep, Nat.add_sub_of_le h, hb]
  · left
    apply ancestry_of_ascend T (n := a'-b')
    rw [← hb, ← hstep, Nat.add_sub_of_le h, ha]

private theorem ancestry_of_common_terminal {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v+1)} {i : Fin k} (ha : onAncestry T a (T.terminal i))
    (hb : onAncestry T b (T.terminal i)) (h : T.level a ≤ T.level b) :
    onAncestry T a b := by
  rcases ancestry_comparable T ha hb with h' | h'
  · exact h'
  · by_cases e : a = b
    · subst b
      exact h'
    · exact ((ancestry_level_lt T h' (Ne.symm e)).not_ge h).elim

private def terminalMeet {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin k) : Level :=
  addressMeet T (T.terminal i,1) (T.terminal j,1)

private theorem terminalMeet_exists {v k : ℕ} (T : MarkedSkeleton v k) (i j : Fin k) :
    ∃ a, onAncestry T a (T.terminal i) ∧ onAncestry T a (T.terminal j) ∧
      T.level a = terminalMeet T i j := by
  let C := commonVertices T (T.terminal i) (T.terminal j)
  obtain ⟨a,ha,hs⟩ := Finset.exists_mem_eq_sup C (commonVertices_nonempty T _ _) T.level
  have h : terminalMeet T i j = C.sup T.level := by
    unfold terminalMeet
    have e (l : Fin k) : (T.terminal l,(1 : Level)) = (T.terminal l,T.level (T.terminal l)) :=
      Prod.ext rfl (T.ends l).symm
    rw [e i,e j,addressMeet_vertices]
  exact ⟨a,(Finset.mem_filter.mp ha).2.1,(Finset.mem_filter.mp ha).2.2,hs.symm.trans h.symm⟩

private theorem vertex_ancestry_iff_terminalMeet {v k : ℕ} (T : MarkedSkeleton v k)
    {a : Fin (v+1)} {i : Fin k} (ha : onAncestry T a (T.terminal i)) (j : Fin k) :
    onAncestry T a (T.terminal j) ↔ T.level a ≤ terminalMeet T i j := by
  constructor
  · intro hj
    have e (l : Fin k) : (T.terminal l,(1 : Level)) = (T.terminal l,T.level (T.terminal l)) :=
      Prod.ext rfl (T.ends l).symm
    unfold terminalMeet
    rw [e i,e j,addressMeet_vertices]
    exact Finset.le_sup (f := T.level) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hj⟩)
  · intro h
    obtain ⟨b,hbi,hbj,ht⟩ := terminalMeet_exists T i j
    exact onAncestry_trans T (ancestry_of_common_terminal T ha hbi (ht.symm ▸ h)) hbj

private theorem vertex_eq_of_level_terminal {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v+1)} {i : Fin k} (ha : onAncestry T a (T.terminal i))
    (hb : onAncestry T b (T.terminal i)) (h : T.level a = T.level b) : a = b := by
  by_contra hn
  rcases ancestry_comparable T ha hb with hp | hp
  · exact (ancestry_level_lt T hp hn).ne h
  · exact (ancestry_level_lt T hp (Ne.symm hn)).ne h.symm

private theorem root_of_level_zero {v k : ℕ} (T : MarkedSkeleton v k) {a : Fin (v+1)}
    (h : T.level a = 0) : a = 0 := by
  by_contra hn
  have hh := (T.parentEarlier a hn).2
  rw [h] at hh
  exact hh.not_ge (T.level (T.parent a)).property.1

private def MeetGenerated {v k : ℕ} (T : MarkedSkeleton v k) : Prop :=
  ∀ a : Fin (v+1), a ≠ 0 → ∃ i j : Fin k, onAncestry T a (T.terminal i) ∧ terminalMeet T i j = T.level a

private theorem vertex_match_of_terminalMeet {v w k : ℕ} (T : MarkedSkeleton v k)
    (J : MarkedSkeleton w k) (hM : ∀ i j, terminalMeet T i j = terminalMeet J i j)
    (hT : MeetGenerated T) (a : Fin (v+1)) :
    ∃ b : Fin (w+1), J.level b = T.level a ∧ ∀ i, onAncestry J b (J.terminal i) ↔
      onAncestry T a (T.terminal i) := by
  by_cases h0 : a = 0
  · subst a
    refine ⟨0,J.rootLevel.trans T.rootLevel.symm, fun i => iff_of_true ?_ ?_⟩
    · exact ancestry_of_ascend J (J.ascend_eq_root (J.terminal i) (J.terminal i).val le_rfl)
    · exact ancestry_of_ascend T (T.ascend_eq_root (T.terminal i) (T.terminal i).val le_rfl)
  · obtain ⟨i,j,hai,hm⟩ := hT a h0
    obtain ⟨b,hbi,_,hb⟩ := terminalMeet_exists J i j
    have hlt := hb.trans ((hM i j).symm.trans hm)
    refine ⟨b,hlt,fun l => ?_⟩
    rw [vertex_ancestry_iff_terminalMeet J hbi, vertex_ancestry_iff_terminalMeet T hai,
      hlt, hM]

private theorem matched_vertex_unique {v k : ℕ} (T : MarkedSkeleton v k)
    (hT : MeetGenerated T) {a b : Fin (v+1)} (hl : T.level a = T.level b)
    (hs : ∀ i, onAncestry T a (T.terminal i) ↔ onAncestry T b (T.terminal i)) : a = b := by
  by_cases h0 : a = 0
  · exact h0.trans (root_of_level_zero T (hl.symm.trans (h0 ▸ T.rootLevel))).symm
  · obtain ⟨i,_,ha,_⟩ := hT a h0
    exact vertex_eq_of_level_terminal T ha ((hs i).mp ha) hl

private theorem skeleton_vertices_equiv_of_terminalMeet {v w k : ℕ} (T : MarkedSkeleton v k)
    (J : MarkedSkeleton w k) (hM : ∀ i j, terminalMeet T i j = terminalMeet J i j)
    (hT : MeetGenerated T) (hJ : MeetGenerated J) :
    ∃ e : Fin (v+1) ≃ Fin (w+1), (∀ a, J.level (e a) = T.level a) ∧
      (∀ a i, onAncestry J (e a) (J.terminal i) ↔ onAncestry T a (T.terminal i)) := by
  choose f hfl hfa using vertex_match_of_terminalMeet T J hM hT
  choose g hgl hga using vertex_match_of_terminalMeet J T (fun i j => (hM i j).symm) hJ
  have hleft (a) : g (f a) = a :=
    matched_vertex_unique T hT ((hgl _).trans (hfl _)) (fun i => (hga _ i).trans (hfa _ i))
  have hright (b) : f (g b) = b :=
    matched_vertex_unique J hJ ((hfl _).trans (hgl _)) (fun i => (hfa _ i).trans (hga _ i))
  exact ⟨⟨f,g,hleft,hright⟩,hfl,hfa⟩

private theorem vertexMeet_comm {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    addressMeet T (a,T.level a) (b,T.level b) = addressMeet T (b,T.level b) (a,T.level a) := by
  simp only [addressMeet_vertices]
  congr 1
  ext i
  simp only [commonVertices, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private theorem freshExit_pairMeet (hSame : SameOriginalTerminalStatement)
    {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (p q : Fin (B.after.vertices+1))
    (hp : FreshExit B p B.first) (hq : FreshExit B q B.second)
    (hd : DistinctExitFields B p q) :
    pairMeet B.after.original (B.first,B.second) =
      addressMeet B.after.skeleton (p,B.after.skeleton.level p) (q,B.after.skeleton.level q) := by
  let T := B.after.skeleton
  let a := T.terminal B.first
  let b := T.terminal B.second
  have ea : (a, (1 : Level)) = (a,T.level a) := Prod.ext rfl (T.ends B.first).symm
  have eb : (b, (1 : Level)) = (b,T.level b) := Prod.ext rfl (T.ends B.second).symm
  have hm := hSame B.after.vertices B.arity T B.after.original ⟨B.after.contraction⟩ B.first B.second
  change pairMeet B.after.original (B.first,B.second) = addressMeet T (a,1) (b,1) at hm
  rw [hm]
  by_cases e : a = b
  · obtain ⟨hpq,h₁⟩ := hd e
    change addressMeet T (a,1) (b,1) = addressMeet T (p,T.level p) (q,T.level q)
    rw [← e,← hpq,h₁]
    simp only [addressMeet,ite_true,min_self]
  · have hep : p ≠ b := by
      intro he
      have h₁ : T.level p = 1 := he.symm ▸ T.ends B.second
      have ha := hp.2
      change (if T.level p = 1 then a = p else a ≠ 0 ∧ T.parent a = p ∧ OutsideOld B a) at ha
      rw [ite_eq_left h₁] at ha
      exact e (ha.trans he)
    rw [ea,eb, vertexMeet_comm T a b, ← ea, freshExit_meet B p B.first hp b (Ne.symm e),
      vertexMeet_comm T b p, ← eb, freshExit_meet B q B.second hq p hep]

private theorem pairMeet_keep (hSame : SameOriginalTerminalStatement)
    {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (i j : Fin k) :
    pairMeet B.after.original (B.keep.spin i, B.keep.spin j) = pairMeet H.original (i,j) := by
  have h1 := hSame B.after.vertices B.arity B.after.skeleton B.after.original ⟨B.after.contraction⟩
    (B.keep.spin i) (B.keep.spin j)
  have h2 := hSame H.vertices k H.skeleton H.original ⟨H.contraction⟩ i j
  change pairMeet B.after.original (B.keep.spin i, B.keep.spin j) =
    addressMeet B.after.skeleton (B.after.skeleton.terminal (B.keep.spin i),1)
      (B.after.skeleton.terminal (B.keep.spin j),1) at h1
  change pairMeet H.original (i,j) = addressMeet H.skeleton (H.skeleton.terminal i,1)
      (H.skeleton.terminal j,1) at h2
  have h3 := located_meet B (H.skeleton.terminal i,1) (H.skeleton.terminal j,1)
    (Or.inl (H.skeleton.ends i).symm) (Or.inl (H.skeleton.ends j).symm)
    _ _ (located_terminal B i) (located_terminal B j)
  rw [B.after.skeleton.ends, B.after.skeleton.ends] at h3
  exact h1.trans (h3.trans h2.symm)

private theorem commonPath_depth {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) :
    fieldNodeDepth T (commonFieldPath T a b) = some (observationCommonLevel T a b) := by
  induction T with
  | leaf => rfl
  | advance U ih =>
    simpa only [fieldNodeDepth,commonFieldPath,observationCommonLevel] using ih a b
  | fork U V ihU ihV =>
    rcases a with a | a <;> rcases b with b | b
    · simpa only [fieldNodeDepth,commonFieldPath,observationCommonLevel,Sum.elim_inl] using ihU a b
    · rfl
    · rfl
    · simpa only [fieldNodeDepth,commonFieldPath,observationCommonLevel,Sum.elim_inr] using ihV a b

private theorem testedVertex_eq_ancestor_at_meet {k : ℕ} (H : HistoryTree k)
    (ab : Fin k × Fin k) (a : Fin (H.vertices+1))
    (ha : onAncestry H.skeleton a (H.skeleton.terminal ab.1))
    (hl : H.skeleton.level a = pairMeet H.original ab) :
    H.testedVertex ab = a := by
  let T := H.skeleton
  let p := commonFieldPath H.original.tree (H.original.labels ab.1) (H.original.labels ab.2)
  let b := H.contraction.point p
  have hb := testedVertex_ancestry H ab
  change onAncestry T b.1 (T.terminal ab.1) at hb
  have loc := H.contraction.location p _
    (commonPath_depth H.original.tree (H.original.labels ab.1) (H.original.labels ab.2))
  have hq : b.2 = T.level a := loc.2.trans hl.symm
  change b.1 = a
  by_contra hne
  rcases ancestry_comparable T hb ha with hba | hab
  · have hlt := ancestry_level_lt T hba hne
    have hle : b.2 ≤ T.level b.1 := loc.1.elim Eq.le (fun h => h.2.le)
    exact (hle.trans_lt hlt).ne hq
  · have hp := (onAncestry_split T a b.1).mp hab
    have ha' := hp.resolve_left (Ne.symm hne)
    have h0 : b.1 ≠ 0 := by
      intro h
      have hv := ancestry_level_lt T hab (Ne.symm hne)
      rw [h,T.rootLevel] at hv
      exact hv.not_ge (T.level a).property.1
    have he : T.level (T.parent b.1) < b.2 :=
      loc.1.elim (fun e => e ▸ (T.parentEarlier _ h0).2) And.left
    exact ((onAncestry_level_le T ha').trans_lt he).ne hq.symm

private theorem tag_iff_meet_and_stem (hSame : SameOriginalTerminalStatement) {k : ℕ}
    (H : HistoryTree k) (q : Level) (s : Fin k) (a : Fin (H.vertices+1))
    (ha : H.skeleton.level a = q) (hs : onAncestry H.skeleton a (H.skeleton.terminal s))
    (m : HistoryMark H.vertices) (M : List (HistoryMark H.vertices))
    (hm : H.marks = m :: M) (hmv : m.vertex = a) (hmr : m.rank = none) (hmn : m.name = 0)
    (hOnly : ∀ m ∈ H.marks, (m : HistoryMark H.vertices).rank = none → m.vertex = a)
    (ab : Fin k × Fin k) :
    atOriginalTag H ab q ↔ pairMeet H.original ab = q ∧ q ≤ pairMeet H.original (s,ab.1) := by
  have hM := hSame H.vertices k H.skeleton H.original ⟨H.contraction⟩ s ab.1
  change pairMeet H.original (s,ab.1) = terminalMeet H.skeleton s ab.1 at hM
  constructor
  · intro ht
    have hv := testedVertex_of_originalTag H a hOnly ht
    have hAn := testedVertex_ancestry H ab
    rw [hv] at hAn
    refine ⟨ht.1,?_⟩
    rw [hM,← ha]
    exact (vertex_ancestry_iff_terminalMeet H.skeleton hs ab.1).mp hAn
  · rintro ⟨hq,h⟩
    have hv := testedVertex_eq_ancestor_at_meet H ab a
      ((vertex_ancestry_iff_terminalMeet H.skeleton hs ab.1).mpr (ha.trans_le (h.trans_eq hM)))
      (ha.trans hq.symm)
    refine ⟨hq,Or.inl ?_⟩
    simp only [HistoryTree.testedOrigin, hv, hm, List.find?_cons, hmv, decide_true, ite_true,
      hmr, hmn]

end AppendMeets

section SkeletonCharts

private abbrev SkeletonTemplate (k m : ℕ) :=
  (v : ℕ) × ((Fin (v+1) → Fin (v+1)) × (Fin k → Fin (v+1)) × (Fin (v+1) → Fin m))

private def ascendWithParent {v : ℕ} (parent : Fin (v+1) → Fin (v+1)) (i : Fin (v+1)) :
    ℕ → Fin (v+1)
  | 0 => i
  | n+1 => parent (ascendWithParent parent i n)

private theorem ascendWithParent_eq {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    ascendWithParent T.parent i n = ascend T i n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascendWithParent,ascend,ih]

private def templateAncestry {k m : ℕ} (C : SkeletonTemplate k m) (a b : Fin (C.1+1)) : Prop :=
  ∃ n ≤ C.1, ascendWithParent C.2.1 b n = a

private def templateMeet {k m : ℕ} (C : SkeletonTemplate k m) (L : Fin (C.1+1) → Level)
    (i j : Fin k) : Level :=
  (Finset.univ.filter (fun a => templateAncestry C a (C.2.2.1 i) ∧
    templateAncestry C a (C.2.2.1 j))).sup L

private def templateValid {k m : ℕ} (C : SkeletonTemplate k m)
    (L : Fin (C.1+1) → Level) (M : Fin k → Fin k → Level) : Prop :=
  L 0 = 0 ∧ C.2.1 0 = 0 ∧
  (∀ i, i ≠ 0 → C.2.1 i < i ∧ L (C.2.1 i) < L i) ∧
  (∀ i, L (C.2.2.1 i) = 1) ∧
  (∀ i, L i < 1 → ∃ j, j ≠ 0 ∧ C.2.1 j = i) ∧
  (∀ i, L i = 1 → ∃ a, C.2.2.1 a = i) ∧
  (∀ i j, templateMeet C L i j = M i j) ∧
  (∀ a, a ≠ 0 → ∃ i j, templateAncestry C a (C.2.2.1 i) ∧ templateMeet C L i j = L a)

private def skeletonOfTemplate {k m : ℕ} (C : SkeletonTemplate k m)
    (L : Fin (C.1+1) → Level) {M : Fin k → Fin k → Level} (h : templateValid C L M) :
    MarkedSkeleton C.1 k :=
  ⟨L, C.2.1, C.2.2.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem skeletonOfTemplate_anc {k m : ℕ} (C : SkeletonTemplate k m)
    (L : Fin (C.1+1) → Level) {M : Fin k → Fin k → Level} (h : templateValid C L M)
    (a b : Fin (C.1+1)) :
    onAncestry (skeletonOfTemplate C L h) a b ↔ templateAncestry C a b := by
  unfold templateAncestry onAncestry
  have e (n : ℕ) : ascendWithParent C.2.1 b n = ascend (skeletonOfTemplate C L h) b n :=
    ascendWithParent_eq (skeletonOfTemplate C L h) b n
  simp_rw [e]

private theorem skeletonOfTemplate_meet {k m : ℕ} (C : SkeletonTemplate k m)
    (L : Fin (C.1+1) → Level) {M : Fin k → Fin k → Level} (h : templateValid C L M)
    (i j : Fin k) :
    terminalMeet (skeletonOfTemplate C L h) i j = templateMeet C L i j := by
  let T := skeletonOfTemplate C L h
  have e (i : Fin k) : (T.terminal i, (1 : Level)) = (T.terminal i, T.level (T.terminal i)) :=
    Prod.ext rfl (T.ends i).symm
  change addressMeet T (T.terminal i,1) (T.terminal j,1) = _
  rw [e i,e j,addressMeet_vertices]
  have hA (a b : Fin (C.1+1)) : onAncestry T a b ↔ templateAncestry C a b :=
    skeletonOfTemplate_anc C L h a b
  simp only [commonVertices, templateMeet, hA]
  rfl

private theorem measurableSet_templateValid {I : Type} [MeasurableSpace I] {k m : ℕ}
    (C : SkeletonTemplate k m) (L : I → Fin (C.1+1) → Level) (M : I → Fin k → Fin k → Level)
    (hL : ∀ i, Measurable (fun x => L x i)) (hM : ∀ i j, Measurable (fun x => M x i j)) :
    MeasurableSet {x | templateValid C (L x) (M x)} := by
  have hMeet (i j : Fin k) : Measurable (fun x => templateMeet C (L x) i j) := by
    let A := Finset.univ.filter (fun a => templateAncestry C a (C.2.2.1 i) ∧
      templateAncestry C a (C.2.2.1 j))
    change Measurable (fun x => A.sup (L x))
    by_cases hn : A.Nonempty
    · simp_rw [← Finset.sup'_eq_sup hn]
      have he : A.sup' hn (fun i x => L x i) = (fun x => A.sup' hn (L x)) := by
        funext x
        exact Finset.sup'_apply _ _ _
      exact he ▸ Finset.measurable_sup' hn (fun i _ => hL i)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp only [Finset.sup_empty,measurable_const]
  have hPar : MeasurableSet {x | ∀ i, i ≠ 0 → C.2.1 i < i ∧ L x (C.2.1 i) < L x i} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · by_cases hlt : C.2.1 i < i
      · simpa [hi,hlt] using measurableSet_lt (measurable_subtype_coe.comp (hL (C.2.1 i)))
          (measurable_subtype_coe.comp (hL i))
      · simp [hi,hlt]
  have hCont : MeasurableSet {x | ∀ i, L x i < 1 → ∃ j, j ≠ 0 ∧ C.2.1 j = i} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : ∃ j, j ≠ 0 ∧ C.2.1 j = i
    · simp [hi]
    · have hle : MeasurableSet {x : I | (1:ℝ) ≤ (L x i : ℝ)} :=
        measurableSet_le (measurable_const : Measurable (fun _ : I => (1:ℝ)))
          (measurable_subtype_coe.comp (hL i))
      simp only [hi, imp_false, not_lt]
      exact hle
  have hOcc : MeasurableSet {x | ∀ i, L x i = 1 → ∃ a, C.2.2.1 a = i} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : ∃ a, C.2.2.1 a = i
    · simp [hi]
    · simp only [hi, imp_false]
      exact (measurableSet_eq_fun (hL i) measurable_const (g := fun _ : I => (1:Level))).compl
  have hGen : MeasurableSet {x | ∀ a, a ≠ 0 → ∃ i j, templateAncestry C a (C.2.2.1 i) ∧
      templateMeet C (L x) i j = L x a} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iInter (fun a => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion (fun i => MeasurableSet.iUnion fun j =>
        (MeasurableSet.const _).inter (measurableSet_eq_fun (hMeet i j) (hL a))))
  have hterm : MeasurableSet {x : I | ∀ i, L x (C.2.2.1 i) = 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (hL (C.2.2.1 i)) measurable_const)
  have hEq : MeasurableSet {x : I | ∀ i j, templateMeet C (L x) i j = M x i j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hMeet i j) (hM i j))
  unfold templateValid
  simp only [Set.ofPred_and]
  exact (measurableSet_eq_fun (hL 0) measurable_const).inter
    ((MeasurableSet.const _).inter (hPar.inter
      (hterm.inter (hCont.inter (hOcc.inter (hEq.inter hGen))))))

end SkeletonCharts

private theorem ancestry_antisymm {v k : ℕ} (T : MarkedSkeleton v k)
    {a b : Fin (v+1)} (hab : onAncestry T a b) (hba : onAncestry T b a) : a = b := by
  by_contra hn
  exact (ancestry_level_lt T hab hn).not_ge (onAncestry_level_le T hba)

private theorem meetGenerated_skeleton_equiv {v w k : ℕ} (T : MarkedSkeleton v k)
    (J : MarkedSkeleton w k) (hk : 0 < k)
    (hM : ∀ i j, terminalMeet T i j = terminalMeet J i j)
    (hT : MeetGenerated T) (hJ : MeetGenerated J) :
    ∃ e : Fin (v+1) ≃ Fin (w+1), e 0 = 0 ∧ (∀ i, J.level (e i) = T.level i) ∧
      (∀ i, J.parent (e i) = e (T.parent i)) ∧ (∀ i, J.terminal i = e (T.terminal i)) := by
  obtain ⟨e,hlevel,ht⟩ := skeleton_vertices_equiv_of_terminalMeet T J hM hT hJ
  have h0 : e 0 = 0 := root_of_level_zero J ((hlevel 0).trans T.rootLevel)
  have hterm (i : Fin k) : J.terminal i = e (T.terminal i) := by
    have he := (ht (T.terminal i) i).mpr ⟨0,Nat.zero_le _,rfl⟩
    by_contra hn
    have hlt := ancestry_level_lt J he (Ne.symm hn)
    rw [hlevel,T.ends,J.ends] at hlt
    exact lt_irrefl _ hlt
  have hAnc (a b : Fin (v+1)) : onAncestry J (e a) (e b) ↔ onAncestry T a b := by
    have hd : ∃ i, onAncestry T b (T.terminal i) := by
      by_cases hb : b = 0
      · subst b
        let i : Fin k := ⟨0,hk⟩
        exact ⟨i, ancestry_of_ascend T (T.ascend_eq_root (T.terminal i) (T.terminal i).val le_rfl)⟩
      · obtain ⟨i,_,hi,_⟩ := hT b hb
        exact ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hd
    have hi' := (ht b i).mpr hi
    constructor
    · intro h
      apply ancestry_of_common_terminal T ((ht a i).mp (onAncestry_trans J h hi')) hi
      have hle := onAncestry_level_le J h
      rwa [hlevel,hlevel] at hle
    · intro h
      apply ancestry_of_common_terminal J ((ht a i).mpr (onAncestry_trans T h hi)) hi'
      rw [hlevel,hlevel]
      exact onAncestry_level_le T h
  refine ⟨e,h0,hlevel,?_ ,hterm⟩
  intro b
  by_cases h : b = 0
  · subst b
    simp only [h0,T.rootParent,J.rootParent]
  have he : e b ≠ 0 := fun he => h (e.injective (he.trans h0.symm))
  have hpa := (hAnc (T.parent b) b).mpr (ancestry_of_ascend T (n:=1) rfl)
  have hpb : onAncestry T (e.symm (J.parent (e b))) b :=
    (hAnc _ b).mp (by rw [e.apply_symm_apply]; exact ancestry_of_ascend J (n:=1) rfl)
  have hpa' := ((onAncestry_split J _ _).mp hpa).resolve_left
    (fun ht' => ((T.parentEarlier b h).1.ne (e.injective ht')))
  have hpb' := ((onAncestry_split T _ _).mp hpb).resolve_left
    (fun ht' => ((J.parentEarlier (e b) he).1.ne
      ((e.apply_symm_apply _).symm.trans (congrArg e ht'))))
  apply ancestry_antisymm J _ hpa'
  have hr := (hAnc _ (T.parent b)).mpr hpb'
  rwa [e.apply_symm_apply] at hr

private theorem skeleton_template_cover {k m v : ℕ} (T : MarkedSkeleton v k) (hT : MeetGenerated T)
    (u : Fin m → Level) (hzero : ∃ j, u j = 0) (hU : ∀ i j, ∃ z, u z = terminalMeet T i j) :
    ∃ c : SkeletonTemplate k m,
      templateValid c (u ∘ c.2.2.2) (terminalMeet T) := by
  have hlevel (a : Fin (v+1)) : ∃ z, u z = T.level a := by
    by_cases he : a = 0
    · simpa only [he,T.rootLevel] using hzero
    · obtain ⟨i,j,_,hl⟩ := hT a he
      simpa only [hl] using hU i j
  choose slot hslot using hlevel
  let C : SkeletonTemplate k m := ⟨v,T.parent,T.terminal,slot⟩
  have hL : u ∘ C.2.2.2 = T.level := funext hslot
  have hAn (a b : Fin (v+1)) : templateAncestry C a b ↔ onAncestry T a b := by
    unfold templateAncestry onAncestry
    change (∃ n ≤ v, ascendWithParent T.parent b n = a) ↔ _
    simp_rw [ascendWithParent_eq]
  have hM (i j : Fin k) : templateMeet C T.level i j = terminalMeet T i j := by
    unfold terminalMeet
    have e (l : Fin k) : (T.terminal l,(1:Level)) = (T.terminal l,T.level (T.terminal l)) :=
      Prod.ext rfl (T.ends l).symm
    rw [e i,e j,addressMeet_vertices]
    unfold templateMeet commonVertices
    change ({a | templateAncestry C a (T.terminal i) ∧ templateAncestry C a (T.terminal j)} :
      Finset (Fin (v+1))).sup T.level = _
    simp only [hAn]
  refine ⟨C,?_⟩
  rw [hL]
  refine ⟨T.rootLevel,T.rootParent,T.parentEarlier,T.ends,T.continues,T.occupied,hM,?_⟩
  intro a ha
  obtain ⟨i,j,hi,hl⟩ := hT a ha
  exact ⟨i,j,(hAn _ _).mpr hi,(hM i j).trans hl⟩

private theorem measurable_of_skeleton_charts {I : Type} [MeasurableSpace I] {k m : ℕ}
    (T : I → (v : ℕ) × MarkedSkeleton v k)
    (hT : ∀ t, MeetGenerated (T t).2)
    (u : I → Fin m → Level) (hu : ∀ z, Measurable (fun x => u x z))
    (hzero : ∀ x, ∃ z, u x z = 0)
    (hU : ∀ x i j, ∃ z, u x z = terminalMeet (T x).2 i j)
    (hm : ∀ i j, Measurable (fun t => terminalMeet (T t).2 i j))
    (F : I → (v : ℕ) → MarkedSkeleton v k → ℝ)
    (hInvariant : ∀ (x : I) {v : ℕ} (J : MarkedSkeleton v k), MeetGenerated J →
      (∀ i j, terminalMeet J i j = terminalMeet (T x).2 i j) →
      F x v J = F x (T x).1 (T x).2)
    (hChart : ∀ C : SkeletonTemplate k m,
      Measurable (fun x : {x : I // templateValid C (u x ∘ C.2.2.2) (terminalMeet (T x).2)} =>
        F x.val C.1 (skeletonOfTemplate C _ x.property))) :
    Measurable (fun x => F x (T x).1 (T x).2) := by
  let V (C : SkeletonTemplate k m) : Set I := {x | templateValid C (u x ∘ C.2.2.2) (terminalMeet (T x).2)}
  have hs (c) : MeasurableSet (V c) := measurableSet_templateValid c _ _ (fun j => hu (c.2.2.2 j)) hm
  have hExist (x : I) : ∃ c, x ∈ V c :=
    skeleton_template_cover (T x).2 (hT x) (u x) (hzero x) (hU x)
  have hac (c : SkeletonTemplate k m) (x : V c) :
      F x c.1 (skeletonOfTemplate c _ x.property) = F x (T x).1 (T x).2 := by
    have hM (i j : Fin k) :
        terminalMeet (skeletonOfTemplate c _ x.property) i j = terminalMeet (T x).2 i j :=
      (skeletonOfTemplate_meet c _ x.property i j).trans (x.property.2.2.2.2.2.2.1 i j)
    refine hInvariant x _ (fun a ha => ?_) hM
    obtain ⟨i,j,hi,hl⟩ := x.property.2.2.2.2.2.2.2 a ha
    exact ⟨i,j,(skeletonOfTemplate_anc c _ x.property _ _).mpr hi,
      (skeletonOfTemplate_meet c _ x.property i j).trans hl⟩
  intro s hs'
  let p (c : SkeletonTemplate k m) := fun (x : V c) =>
    F x c.1 (skeletonOfTemplate c _ x.property)
  have he : (fun x => F x (T x).1 (T x).2) ⁻¹' s =
      ⋃ c : SkeletonTemplate k m, Subtype.val '' ((p c) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_image]
    constructor
    · intro hx
      obtain ⟨c,hc⟩ := hExist x
      refine ⟨c,⟨x,hc⟩,?_,rfl⟩
      change F x c.1 (skeletonOfTemplate c _ hc) ∈ s
      rw [hac c ⟨x,hc⟩]
      exact hx
    · rintro ⟨c,y,hy,rfl⟩
      exact (hac c y) ▸ hy
  rw [he]
  exact MeasurableSet.iUnion (fun c =>
    (MeasurableEmbedding.subtype_coe (hs c)).measurableSet_image' (hChart c hs'))

private def rankEquiv {v w : ℕ} (e : Fin (v+1) ≃ Fin (w+1)) :
    AddressChoice v ≃ᵐ AddressChoice w := by
  let f : Fin (v+1) ≃ᵐ Fin (w+1) :=
    ⟨e,measurable_of_countable _,measurable_of_countable _⟩
  exact f.sumCongr (f.prodCongr (MeasurableEquiv.refl ℝ))

private theorem meetIso_ascend {v w k : ℕ} (T : MarkedSkeleton v k) (J : MarkedSkeleton w k)
    (e : Fin (v+1) ≃ Fin (w+1)) (hp : ∀ i, J.parent (e i) = e (T.parent i))
    (i : Fin (v+1)) (j : ℕ) : ascend J (e i) j = e (ascend T i j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [ascend,ih,hp]

private theorem meetIso_addressMeet {v w k : ℕ} (T : MarkedSkeleton v k) (J : MarkedSkeleton w k)
    (e : Fin (v+1) ≃ Fin (w+1)) (hp : ∀ i, J.parent (e i) = e (T.parent i))
    (hl : ∀ i, J.level (e i) = T.level i) (a b : TreeAddress v) :
    addressMeet J (e a.1,a.2) (e b.1,b.2) = addressMeet T a b := by
  have hAn (i j : Fin (v+1)) : onAncestry J (e i) (e j) ↔ onAncestry T i j := by
    constructor
    · rintro ⟨n,_,h⟩
      exact ancestry_of_ascend T (e.injective ((meetIso_ascend T J e hp j n).symm.trans h))
    · rintro ⟨n,_,h⟩
      exact ancestry_of_ascend J ((meetIso_ascend T J e hp j n).trans (congrArg e h))
  simp only [addressMeet,Equiv.apply_eq_iff_eq,hAn]
  have he : {r : ℝ | ∃ i, onAncestry J i (e a.1) ∧ onAncestry J i (e b.1) ∧ r = (J.level i : ℝ)} =
      {r : ℝ | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i,ha,hb,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      exact ⟨i,(hAn _ _).mp ha,(hAn _ _).mp hb,congrArg Subtype.val (hl i)⟩
    · rintro ⟨i,ha,hb,rfl⟩
      exact ⟨e i,(hAn _ _).mpr ha,(hAn _ _).mpr hb,congrArg Subtype.val (hl i).symm⟩
  rw [he]

private theorem meetIso_outgoingCount {v w k : ℕ} (T : MarkedSkeleton v k) (J : MarkedSkeleton w k)
    (e : Fin (v+1) ≃ Fin (w+1)) (h0 : e 0 = 0)
    (hp : ∀ i, J.parent (e i) = e (T.parent i)) (ht : ∀ i, J.terminal i = e (T.terminal i))
    (a : Fin (v+1)) : outgoingCount J (e a) = outgoingCount T a := by
  have hc : (Finset.univ.filter fun j => j ≠ 0 ∧ T.parent j = a).card =
      (Finset.univ.filter fun j => j ≠ 0 ∧ J.parent j = e a).card := by
    apply Finset.card_bijective e e.bijective
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hp]
    rw [← h0]
    simp only [ne_eq,Equiv.apply_eq_iff_eq]
  have he : (Finset.univ.filter fun i => J.terminal i = e a) =
      (Finset.univ.filter fun i => T.terminal i = a) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ht,Equiv.apply_eq_iff_eq]
  simp only [outgoingCount,he,hc]

private theorem meetIso_choiceAddress {v w k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (J : MarkedSkeleton w k) (e : Fin (v+1) ≃ Fin (w+1))
    (hl : ∀ i, J.level (e i) = T.level i) (x : AddressChoice v) :
    choiceAddress D J (rankEquiv e x) = (e (choiceAddress D T x).1,(choiceAddress D T x).2) := by
  cases x with
  | inl x =>
    change (e x,J.level (e x)) = (e x,T.level x)
    rw [hl]
  | inr x => rfl

private theorem meetIso_rankMeasure {v w k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (J : MarkedSkeleton w k)
    (e : Fin (v+1) ≃ Fin (w+1)) (h0 : e 0 = 0) (hl : ∀ i, J.level (e i) = T.level i)
    (hp : ∀ i, J.parent (e i) = e (T.parent i)) (ht : ∀ i, J.terminal i = e (T.terminal i)) :
    (addressRankMeasure D T).map (rankEquiv e) = addressRankMeasure D J := by
  unfold addressRankMeasure
  have he := (rankEquiv e).measurable
  rw [Measure.map_finset_sum' he.aemeasurable]
  apply Finset.sum_equiv e (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
  intro i _
  rw [Measure.map_add _ _ he,Measure.map_smul _ he.aemeasurable,Measure.map_dirac' he,
    hl,meetIso_outgoingCount T J e h0 hp ht]
  congr 1
  let f : ℝ → AddressChoice v := fun r => .inr (i,r)
  have hf : Measurable f := measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hq : {r | legalAddress J (e i,freeQuantile D r)} =
      {r | legalAddress T (i,freeQuantile D r)} := by
    ext r
    simp only [legalAddress,Set.mem_ofPred_eq,hl,hp]
  change (((freeRanks D.s).restrict _).map f).map (rankEquiv e) =
    (((freeRanks D.s).restrict _).map (fun r => Sum.inr (e i,r)))
  rw [hq,Measure.map_map he hf]
  rfl

private theorem rankedEvaluation_transport {v w k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (J : MarkedSkeleton w k) (e : Fin (v+1) ≃ Fin (w+1))
    (h0 : e 0 = 0) (hl : ∀ i, J.level (e i) = T.level i)
    (hp : ∀ i, J.parent (e i) = e (T.parent i)) (ht : ∀ i, J.terminal i = e (T.terminal i))
    (F : RankedSourceTests w k) :
    rankedSourceEvaluation D J F =
      rankedSourceEvaluation D T ⟨F.oldPair, fun i x => F.oldFresh i (rankEquiv e x),
        fun x y => F.separate (rankEquiv e x) (rankEquiv e y),
        fun x => F.same (rankEquiv e x),fun x z => F.branch (rankEquiv e x) z, F.independent⟩ := by
  unfold rankedSourceEvaluation
  dsimp only
  rw [← meetIso_rankMeasure D T J e h0 hl hp ht]
  simp_rw [integral_map_equiv (rankEquiv e),meetIso_choiceAddress D T J e hl]

section ScalarCharts

private abbrev MeetMatrix (k : ℕ) := Fin k → Fin k → Level

private theorem measurable_discrete_sections {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Countable Y] [MeasurableSingletonClass Y]
    (f : X × Y → Z) (h : ∀ y, Measurable (fun x => f (x,y))) : Measurable f := by
  intro S hS
  have he : f ⁻¹' S = ⋃ y : Y, Prod.fst ⁻¹' ((fun x => f (x,y)) ⁻¹' S) ∩ Prod.snd ⁻¹' {y} := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro hy
      exact ⟨y,hy,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact hj
  rw [he]
  exact MeasurableSet.iUnion fun y =>
    (measurable_fst (h y hS)).inter (measurable_snd (measurableSet_singleton _))

private def matrixLevels {k : ℕ} (M : MeetMatrix k) :
    Fin (Fintype.card (Fin 2 ⊕ (Fin k × Fin k))) → Level :=
  fun i => ((Fintype.equivFin (Fin 2 ⊕ (Fin k × Fin k))).symm i).elim
    (fun j => if j = 0 then 0 else 1) (fun p => M p.1 p.2)

private theorem matrixLevels_zero {k : ℕ} (M : MeetMatrix k) :
    ∃ z, matrixLevels M z = 0 := by
  refine ⟨Fintype.equivFin _ (.inl 0),?_⟩
  simp [matrixLevels]

private theorem matrixLevels_one {k : ℕ} (M : MeetMatrix k) :
    ∃ z, matrixLevels M z = 1 := by
  refine ⟨Fintype.equivFin _ (.inl 1),?_⟩
  simp [matrixLevels]

private theorem matrixLevels_entry {k : ℕ} (M : MeetMatrix k) (i j : Fin k) :
    ∃ z, matrixLevels M z = M i j := by
  refine ⟨Fintype.equivFin _ (.inr (i,j)),?_⟩
  simp [matrixLevels]

private theorem measurable_matrixLevels {X : Type} [MeasurableSpace X] {k : ℕ}
    (M : X → MeetMatrix k) (hm : ∀ i j, Measurable (fun x => M x i j)) (z) :
    Measurable (fun x => matrixLevels (M x) z) := by
  unfold matrixLevels
  cases (Fintype.equivFin (Fin 2 ⊕ (Fin k × Fin k))).symm z with
  | inl i => exact measurable_const
  | inr p => exact hm p.1 p.2

private def NativeMeets {k : ℕ} (G : OriginalTree k) (M : MeetMatrix k) : Prop :=
  ∀ i j, pairMeet G (i,j) = M i j

private theorem measurableSet_realizedMatrix {X : Type} [MeasurableSpace X] {k : ℕ}
    (M : X → MeetMatrix k) (hm : ∀ i j, Measurable (fun x => M x i j)) :
    MeasurableSet {x | ∃ G : OriginalTree k, NativeMeets G (M x)} := by
  let m := Fintype.card (Fin 2 ⊕ (Fin k × Fin k))
  let u (x : X) : Fin m → Level := matrixLevels (M x)
  let _ : Countable (ScheduledTemplate k m) := countable_scheduledTemplate k m
  let L (c : ScheduledTemplate k m) (x : X) := templateSchedule c (u x)
  let S (c : ScheduledTemplate k m) : Set X := {x | Antitone (L c x) ∧
    L c x 0 = 1 ∧ L c x c.1 = 0 ∧
    ∀ i j, meetLevel (L c x) (c.2.2.1 i) (c.2.2.1 j) = M x i j}
  have hS (c) : MeasurableSet (S c) := by
    have hL (j : ℕ) : Measurable (fun x : X => L c x j) := by
      by_cases hj : j ≤ c.1
      · simpa only [L, templateSchedule,dite_eq_left hj] using
          measurable_matrixLevels M hm (c.2.2.2 ⟨j,Nat.lt_succ_of_le hj⟩)
      · simp only [L, templateSchedule,dite_eq_right hj,measurable_const]
    have hanti : MeasurableSet {x : X | Antitone (L c x)} := by
      change MeasurableSet {x : X | ∀ i j : ℕ, i ≤ j → L c x j ≤ L c x i}
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter (fun i => MeasurableSet.iInter fun j => ?_)
      by_cases h : i ≤ j
      · simpa [h] using
          measurableSet_le (measurable_subtype_coe.comp (hL j))
            (measurable_subtype_coe.comp (hL i))
      · simp [h]
    refine hanti.inter ((measurableSet_eq_fun (hL 0) measurable_const).inter
      ((measurableSet_eq_fun (hL c.1) measurable_const).inter ?_))
    change MeasurableSet {x : X | ∀ i j : Fin k,
      meetLevel (L c x) (c.2.2.1 i) (c.2.2.1 j) = M x i j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
      measurableSet_eq_fun (hL _) (hm i j)))
  suffices he : {x | ∃ G : OriginalTree k, NativeMeets G (M x)} = ⋃ c, S c by
    rw [he]
    exact MeasurableSet.iUnion hS
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨G,hG⟩
    let Q := floorToLevels (u x) ∘ G.level
    have hAnt : Antitone Q := (floorToLevels_mono _).comp_antitone G.schedule.1
    have ha₀ : Q G.depth = 0 := by
      obtain ⟨i, hi⟩ := matrixLevels_zero (M x)
      change floorToLevels (u x) (G.level G.depth) = 0
      rw [G.schedule.2.2, ← hi, floorToLevels_fix]
    have ha₁ : Q 0 = 1 := by
      obtain ⟨i, hi⟩ := matrixLevels_one (M x)
      change floorToLevels (u x) (G.level 0) = 1
      rw [G.schedule.2.1, ← hi, floorToLevels_fix]
    have hSelect (j : Fin (G.depth+1)) : ∃ i, u x i = Q j :=
      floorToLevels_in_range (u x) (matrixLevels_zero (M x)) _
    choose slot hslot using hSelect
    let c : ScheduledTemplate k m := ⟨G.depth,G.tree,G.labels,slot⟩
    have hc : L c x = Q := by
      funext j
      by_cases hj : j ≤ G.depth
      · unfold L templateSchedule
        rw [dite_eq_left hj]
        exact hslot ⟨j,Nat.lt_succ_of_le hj⟩
      · have hq : Q j = 0 := le_antisymm ((hAnt (by omega)).trans_eq ha₀) (Q j).property.1
        unfold L templateSchedule
        rw [dite_eq_right hj,hq]
    refine ⟨c,?_⟩
    change Antitone (L c x) ∧ L c x 0 = 1 ∧ L c x G.depth = 0 ∧
      ∀ i j, L c x (observationCommonLevel G.tree (G.labels i) (G.labels j)) = M x i j
    rw [hc]
    refine ⟨hAnt,ha₁,ha₀,fun i j => ?_⟩
    obtain ⟨z,hz⟩ := matrixLevels_entry (M x) i j
    change floorToLevels (u x) (pairMeet G (i,j)) = M x i j
    rw [hG,← hz,floorToLevels_fix]
  · rintro ⟨c,hc⟩
    exact ⟨⟨c.1,c.2.1,L c x,⟨hc.1,hc.2.1,hc.2.2.1⟩,c.2.2.1⟩, hc.2.2.2⟩

private structure ScalarRowData (D : Trial) : Prop where
  admissible : AdmissibleRow (responseScalarRow D)
  mono : Monotone (varianceMap D)
  zero : varianceMap D 0 = 0
  one : varianceMap D 1 = 1

private theorem scalarRowData_of_clock (D : Trial) (hg : VarianceClockGeometry D)
    (hm : VarianceClockMassTransport D) : ScalarRowData D := by
  obtain ⟨_,_,hpos,_,hmono,hzero,hone,_⟩ := hg
  refine ⟨⟨⟨D.floorRange.1,lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩,hm.2.1,
    (fun _ => le_rfl),fun i => ?_⟩,hmono.monotone,hzero,hone⟩
  refine ⟨mul_zero _,fun a b h => mul_le_mul_of_nonneg_left h hpos.le,?_⟩
  refine ⟨⟨scalarSpeed D,hpos.le⟩,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (scalarSpeed D * (a : ℝ)) (scalarSpeed D * (b : ℝ)) ≤
    scalarSpeed D * dist (a : ℝ) (b : ℝ)
  rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hpos.le]

private def matrixSpinMoment {k : ℕ} (D : Trial) (F : (Fin k → Configuration 1) → ℝ)
    (M : MeetMatrix k) : ℝ :=
  if h : ∃ G, NativeMeets G M then spinMomentOnRow D F (Classical.choose h) else 0

private theorem matrixSpinMoment_eq {k : ℕ} (hMarginal : OriginalMarginalStatement)
    (D : Trial) (hD : ScalarRowData D) (hk : 2 ≤ k)
    (F : (Fin k → Configuration 1) → ℝ) (G : OriginalTree k) (M : MeetMatrix k)
    (h : NativeMeets G M) : matrixSpinMoment D F M = spinMomentOnRow D F G := by
  have hex : ∃ J, NativeMeets J M := ⟨G,h⟩
  rw [matrixSpinMoment,dite_eq_left hex]
  exact spinMoment_congr_meets hMarginal D hD.admissible hD.mono hD.zero hD.one hk F
    _ _ (fun i j => (Classical.choose_spec hex i j).trans (h i j).symm)

private theorem measurable_matrixSpinMoment {X : Type} [MeasurableSpace X] {k : ℕ}
    (hMarginal : OriginalMarginalStatement) (D : Trial) (hD : ScalarRowData D)
    (hk : 2 ≤ k) (F : (Fin k → Configuration 1) → ℝ)
    (M : X → MeetMatrix k) (hm : ∀ i j, Measurable (fun x => M x i j)) :
    Measurable (fun x => matrixSpinMoment D F (M x)) := by
  let S : Set X := {x | ∃ G : OriginalTree k, NativeMeets G (M x)}
  let G (x : S) : OriginalTree k := Classical.choose x.property
  have hs : MeasurableSet S := measurableSet_realizedMatrix M hm
  have hg (x : S) : NativeMeets (G x) (M x) := Classical.choose_spec x.property
  have h := measurable_spinMoment_of_meets hMarginal D hD.admissible hD.mono hD.zero hD.one
    hk G F (fun x : S => matrixLevels (M x)) (fun z => (measurable_matrixLevels M hm z).comp
      measurable_subtype_coe) (fun _ => matrixLevels_zero _) (fun _ => matrixLevels_one _)
    (fun x : S => M x) (fun i j => (hm i j).comp measurable_subtype_coe) hg
      (fun _ => matrixLevels_entry _)
  have he (x : S) : matrixSpinMoment D F (M x) = spinMomentOnRow D F (G x) :=
    matrixSpinMoment_eq hMarginal D hD hk F (G x) (M x) (hg x)
  apply measurable_of_restrict_of_restrict_compl hs
  · change Measurable (fun x : S => matrixSpinMoment D F (M x))
    simp_rw [he]
    exact h
  · change Measurable (fun x : (Sᶜ : Set X) => matrixSpinMoment D F (M x))
    have he' : (fun x : (Sᶜ : Set X) => matrixSpinMoment D F (M x)) = fun _ => 0 := by
      funext x
      exact dite_eq_right x.property
    rw [he']
    exact measurable_const

end ScalarCharts

section AppendCharts

private theorem addressMeet_comm {v k : ℕ} (T : MarkedSkeleton v k) (a b : TreeAddress v) :
    addressMeet T a b = addressMeet T b a := by
  unfold addressMeet
  by_cases he : a.1 = b.1
  · simp [he,min_comm]
  have hs : {r : ℝ | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧ r = (T.level i : ℝ)} =
      {r : ℝ | ∃ i, onAncestry T i b.1 ∧ onAncestry T i a.1 ∧ r = (T.level i : ℝ)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    exact exists_congr (fun i => by rw [and_left_comm])
  by_cases h₁ : onAncestry T a.1 b.1 <;> by_cases h₂ : onAncestry T b.1 a.1
  · exact (he (ancestry_antisymm T h₁ h₂)).elim
  · simp [he,Ne.symm he,h₁,h₂]
  · simp [he,Ne.symm he,h₁,h₂]
  · simp [he,Ne.symm he,h₁,h₂,hs]

private theorem nativeMeet_comm (hSame : SameOriginalTerminalStatement)
    {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    pairMeet H.original (i,j) = pairMeet H.original (j,i) :=
  (hSame H.vertices k H.skeleton H.original ⟨H.contraction⟩ i j).trans
    ((addressMeet_comm H.skeleton _ _).trans
      (hSame H.vertices k H.skeleton H.original ⟨H.contraction⟩ j i).symm)

private def reindexSkeleton {v k l : ℕ} (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) : MarkedSkeleton v k where
  level := T.level
  parent := T.parent
  terminal := T.terminal ∘ e
  rootLevel := T.rootLevel
  rootParent := T.rootParent
  parentEarlier := T.parentEarlier
  ends := fun i => T.ends (e i)
  continues := T.continues
  occupied := fun i hi => by
    obtain ⟨a,ha⟩ := T.occupied i hi
    exact ⟨e.symm a, by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using ha⟩

private theorem reindex_rankMeasure {v k l : ℕ} (D : Trial) (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) : addressRankMeasure D (reindexSkeleton T e) = addressRankMeasure D T := by
  have h (a : Fin (v+1)) : outgoingCount (reindexSkeleton T e) a = outgoingCount T a := by
    have hc : (Finset.univ.filter fun j : Fin k => (reindexSkeleton T e).terminal j = a).card =
        (Finset.univ.filter fun j : Fin l => T.terminal j = a).card :=
      Finset.card_bijective e e.bijective (fun i => by
        constructor
        · intro hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
        · intro hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
    exact congrArg ((Finset.univ.filter fun j => j ≠ 0 ∧ T.parent j = a).card + ·) hc
  unfold addressRankMeasure
  simp only [h]
  rfl

private theorem rankedEvaluation_reindex {v k l : ℕ} (D : Trial) (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) (F : RankedSourceTests v k) :
    rankedSourceEvaluation D (reindexSkeleton T e) F =
      rankedSourceEvaluation D T ⟨fun i j => F.oldPair (e.symm i) (e.symm j),
        fun i => F.oldFresh (e.symm i),F.separate,F.same,F.branch,F.independent⟩ := by
  unfold rankedSourceEvaluation
  dsimp only
  rw [reindex_rankMeasure]
  have hOld :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j) =
        (∑ i : Fin l, ∑ j : Fin l, if i = j then 0 else F.oldPair (e.symm i) (e.symm j)) := by
    apply Finset.sum_equiv e (fun _ => by simp)
    intro i _
    apply Finset.sum_equiv e (fun _ => by simp)
    intro j _
    simp
  have hFresh :
      (∑ i : Fin k, ∫ a, F.oldFresh i a ∂addressRankMeasure D T) =
        ∑ i : Fin l, ∫ a, F.oldFresh (e.symm i) a ∂addressRankMeasure D T := by
    apply Finset.sum_equiv e (fun _ => by simp)
    intro i _
    simp
  rw [hOld,hFresh]
  rfl

private def reindexOriginal {k l : ℕ} (G : OriginalTree l) (e : Fin k ≃ Fin l) :
    OriginalTree k := ⟨G.depth,G.tree,G.level,G.schedule,e.trans G.labels⟩

private theorem reindex_ancestry {v k l : ℕ} (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) (a b : Fin (v+1)) :
    onAncestry (reindexSkeleton T e) a b ↔ onAncestry T a b := by
  unfold onAncestry
  simp_rw [← ascendWithParent_eq]
  rfl

private theorem addressMeet_reindex {v k l : ℕ} (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) (a b : TreeAddress v) :
    addressMeet (reindexSkeleton T e) a b = addressMeet T a b := by
  have hL (i : Fin (v+1)) : (reindexSkeleton T e).level i = T.level i := rfl
  simp only [addressMeet,reindex_ancestry,hL]

private theorem meetGenerated_reindex {v k l : ℕ} (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) (h : MeetGenerated T) : MeetGenerated (reindexSkeleton T e) := by
  intro a ha
  obtain ⟨i,j,hi,hj⟩ := h a ha
  refine ⟨e.symm i,e.symm j,?_,?_⟩
  · apply (reindex_ancestry T e _ _).mpr
    change onAncestry T a (T.terminal (e (e.symm i)))
    rwa [e.apply_symm_apply]
  · change addressMeet (reindexSkeleton T e) (T.terminal (e (e.symm i)),1)
      (T.terminal (e (e.symm j)),1) = T.level a
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,addressMeet_reindex]
    exact hj

private def appendMatrix {v k l : ℕ} (T : MarkedSkeleton v k)
    (port : Fin l → TreeAddress v) (fresh : MeetMatrix l) : MeetMatrix (k+l) :=
  fun i j => match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
  | .inl i, .inl j => terminalMeet T i j
  | .inl i, .inr j => addressMeet T (T.terminal i,1) (port j)
  | .inr i, .inl j => addressMeet T (T.terminal j,1) (port i)
  | .inr i, .inr j => fresh i j

private def exitsMeet {v k : ℕ} (T : MarkedSkeleton v k) (port : Fin 2 → TreeAddress v) :
    MeetMatrix 2 := fun i j => if i = j then 1 else addressMeet T (port i) (port j)

private structure InsertionChart (v k l : ℕ) where
  port : Fin l → TreeAddress v
  fresh : MeetMatrix l
  tested : Fin (k+l) × Fin (k+l)

private def oldChart {v k : ℕ} (i j : Fin k) : InsertionChart v k 0 :=
  ⟨Fin.elim0,Fin.elim0,(i.castAdd 0,j.castAdd 0)⟩

private def oldFreshChart {v k : ℕ} (i : Fin k) (a : TreeAddress v) :
    InsertionChart v k 1 :=
  ⟨fun _ => a,fun _ _ => 1,(i.castAdd 1,Fin.natAdd k 0)⟩

private def twoFreshChart {v k : ℕ} (T : MarkedSkeleton v k) (a b : TreeAddress v) :
    InsertionChart v k 2 :=
  let port (i : Fin 2) := if i = 0 then a else b
  ⟨port,exitsMeet T port,(Fin.natAdd k 0,Fin.natAdd k 1)⟩

private def chartTests {X : Type} {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (x : X)
    (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ) :
    RankedSourceTests v k :=
  let eval := fun (n : ℕ) (C : InsertionChart v k n) =>
    F n x (appendMatrix T C.port C.fresh) C.tested
  ⟨fun i j => if i = j then 0 else eval 0 (oldChart i j),
    fun i b => eval 1 (oldFreshChart i (choiceAddress D T b)),
    fun b c => eval 2 (twoFreshChart T (choiceAddress D T b) (choiceAddress D T c)),
    fun b => eval 2 (twoFreshChart T (choiceAddress D T b) (choiceAddress D T b)),
    fun _ _ => 0,fun _ => 0⟩

private abbrev chartIntegral {X : Type} {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (x : X) (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ) : ℝ :=
  rankedSourceEvaluation D T (chartTests D T x F)

private theorem chartIntegral_invariant {X : Type} {v w k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (J : MarkedSkeleton w k) (x : X)
    (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ)
    (hk : 0 < k) (hT : MeetGenerated T) (hJ : MeetGenerated J)
    (hM : ∀ i j, terminalMeet J i j = terminalMeet T i j) :
    chartIntegral D J x F = chartIntegral D T x F := by
  obtain ⟨e,h0,hl,hp,ht⟩ := meetGenerated_skeleton_equiv T J hk (fun i j => (hM i j).symm) hT hJ
  rw [show chartIntegral D J x F = _ from rankedEvaluation_transport D T J e h0 hl hp ht _]
  let lift (a : TreeAddress v) : TreeAddress w := (e a.1,a.2)
  have hMatrix (n : ℕ) (port : Fin n → TreeAddress v) (fresh : MeetMatrix n) :
      appendMatrix J (lift ∘ port) fresh = appendMatrix T port fresh := by
    funext i j
    unfold appendMatrix
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp only [hM,Function.comp_apply,lift,ht]
    all_goals exact meetIso_addressMeet T J e hp hl (_,1) _
  have hc (b : AddressChoice v) : choiceAddress D J (rankEquiv e b) =
      lift (choiceAddress D T b) := meetIso_choiceAddress D T J e hl b
  have hTwoFresh (a b : TreeAddress v) :
      appendMatrix J (twoFreshChart J (lift a) (lift b)).port
          (twoFreshChart J (lift a) (lift b)).fresh =
      appendMatrix T (twoFreshChart T a b).port (twoFreshChart T a b).fresh := by
    let port (i : Fin 2) := if i = 0 then a else b
    have he : (twoFreshChart J (lift a) (lift b)).port = lift ∘ port := by
      funext i
      by_cases h : i = 0 <;> simp [twoFreshChart,port,h]
    rw [he,← hMatrix]
    congr 1
    funext i j
    simp only [twoFreshChart,exitsMeet]
    congr 1
    have hf (z : Fin 2) : (if z = 0 then lift a else lift b) = lift (port z) := by
      by_cases h : z = 0 <;> simp [port,h]
    simp only [hf]
    exact meetIso_addressMeet T J e hp hl (port i) (port j)
  have hold (i j : Fin k) :
      appendMatrix J (oldChart (v := w) i j).port (oldChart (v := w) i j).fresh =
      appendMatrix T (oldChart (v := v) i j).port (oldChart (v := v) i j).fresh := by
    have he : (oldChart (v := w) i j).port = lift ∘ (oldChart (v := v) i j).port :=
      funext fun i => Fin.elim0 i
    rw [he,hMatrix]
    rfl
  have hfresh (i : Fin k) (b : TreeAddress v) :
      appendMatrix J (oldFreshChart i (lift b)).port (oldFreshChart i (lift b)).fresh =
      appendMatrix T (oldFreshChart i b).port (oldFreshChart i b).fresh :=
    hMatrix 1 (fun _ => b) (fun _ _ => 1)
  apply congrArg (rankedSourceEvaluation D T)
  unfold chartTests
  congr 1
  · funext i j
    simp only [hold]
    rfl
  · funext i b
    simp only [hc,hfresh]
    rfl
  · funext a b
    simp only [hc,hTwoFresh]
    rfl
  · funext a
    simp only [hc,hTwoFresh]
    rfl

end AppendCharts

section ChartAgreement

private theorem nativeMeet_self (hSame : SameOriginalTerminalStatement)
    {k : ℕ} (H : HistoryTree k) (i : Fin k) : pairMeet H.original (i,i) = 1 := by
  rw [show pairMeet H.original (i,i) = _ from
    hSame H.vertices k H.skeleton H.original ⟨H.contraction⟩ i i]
  simp only [addressMeet,ite_true,min_self]

private theorem vertexAncestor_iff_meet {v k : ℕ} (T : MarkedSkeleton v k)
    (a b : Fin (v+1)) :
    onAncestry T a b ↔ addressMeet T (a,T.level a) (b,T.level b) = T.level a := by
  rw [addressMeet_vertices]
  constructor
  · intro h
    apply le_antisymm
    · exact Finset.sup_le (fun i hi => onAncestry_level_le T (Finset.mem_filter.mp hi).2.1)
    · exact Finset.le_sup (f := T.level)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨0,Nat.zero_le _,rfl⟩,h⟩)
  · intro hl
    obtain ⟨i,hi,hval⟩ := Finset.exists_mem_eq_sup (commonVertices T a b)
      (commonVertices_nonempty T a b) T.level
    obtain ⟨hia,hib⟩ := (Finset.mem_filter.mp hi).2
    have he : i = a := by
      by_contra hn
      exact (ancestry_level_lt T hia hn).ne (hval.symm.trans hl)
    exact he ▸ hib

private theorem keepVertex_level {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i : Fin (H.vertices+1)) : B.after.skeleton.level (B.keep.vertex i) = H.skeleton.level i := by
  have h := B.keep.same_time (i,H.skeleton.level i) (Or.inl rfl)
  rw [B.keep.keep_vertex] at h
  exact h

private theorem freshExit_ancestor {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (a : Fin (B.after.vertices+1)) (l : Fin B.arity) (he : FreshExit B a l) :
    onAncestry B.after.skeleton a (B.after.skeleton.terminal l) := by
  have h := he.2
  dsimp only at h
  split at h
  · exact ancestry_of_ascend B.after.skeleton (n := 0) h
  · exact ancestry_of_ascend B.after.skeleton (n := 1) h.2.1

private theorem appendMeetGenerated (hSame : SameOriginalTerminalStatement) (hObs : ObservedAddressStatement)
    (D : Trial) (hD : ScalarRowData D) {k l : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hH : MeetGenerated H.skeleton)
    (b : Fin l → TreeAddress H.vertices) (v : Fin l → Fin (B.after.vertices+1))
    (label : Fin l → Fin B.arity)
    (hLegal : ∀ i, legalAddress H.skeleton (b i))
    (hLoc : ∀ i, Located B (b i) (v i))
    (hExit : ∀ i, FreshExit B (v i) (label i))
    (hCover : ∀ a, (∃ j, B.keep.vertex j = a) ∨ (∃ i, v i = a) ∨
      ∃ i, B.after.skeleton.terminal (label i) = a) :
    MeetGenerated B.after.skeleton := by
  let T := B.after.skeleton
  have sameMeet (i j : Fin B.arity) : pairMeet B.after.original (i,j) = terminalMeet T i j :=
    hSame B.after.vertices B.arity T B.after.original ⟨B.after.contraction⟩ i j
  intro a ha
  rcases hCover a with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have hj : j ≠ 0 := by
      intro hj
      have h0 := keepVertex_level B j
      rw [hj,H.skeleton.rootLevel] at h0
      exact ha (hj.symm ▸ root_of_level_zero B.after.skeleton h0)
    obtain ⟨i,l,hi,hl⟩ := hH j hj
    refine ⟨B.keep.spin i,B.keep.spin l,?_,?_⟩
    · apply (vertexAncestor_iff_meet T _ _).mpr
      have he := located_meet B (j,H.skeleton.level j) (H.skeleton.terminal i,1)
        (Or.inl rfl) (Or.inl (H.skeleton.ends i).symm) _ _ (B.keep.keep_vertex j) (located_terminal B i)
      rw [he,keepVertex_level B j,← H.skeleton.ends i]
      exact (vertexAncestor_iff_meet H.skeleton _ _).mp hi
    · rw [keepVertex_level B j, ← sameMeet, pairMeet_keep hSame,
        show pairMeet H.original (i,l) = terminalMeet H.skeleton i l from
          hSame H.vertices k H.skeleton H.original ⟨H.contraction⟩ i l]
      exact hl
  · obtain ⟨i,hi⟩ := (hObs 1 k (responseScalarRow D) hD.admissible H (b j) (hLegal j)).1
    have hb : addressMeet H.skeleton (b j) (H.skeleton.terminal i,1) = (b j).2 := by
      unfold addressMeet
      dsimp only
      by_cases he : (b j).1 = H.skeleton.terminal i
      · rw [ite_eq_left he,min_eq_left (show (b j).2 ≤ (1 : Level) from (b j).2.property.2)]
      · rw [ite_eq_right he,ite_eq_left hi]
    have hTime : T.level (v j) = (b j).2 := by
      have h := B.keep.same_time (b j) (hLegal j)
      rw [show B.keep.point (b j) = _ from hLoc j] at h
      exact h
    refine ⟨label j,B.keep.spin i,freshExit_ancestor B _ _ (hExit j),?_⟩
    rw [← sameMeet,nativeMeet_comm hSame B.after (label j) (B.keep.spin i),
      freshExit_old_pairMeet hSame B _ (hLegal j) _ (hLoc j) _ (hExit j),
      addressMeet_comm,hb,hTime]
  · exact ⟨label j,label j,⟨0,Nat.zero_le _,rfl⟩,
      ((sameMeet _ _).symm.trans (nativeMeet_self hSame B.after _)).trans (T.ends (label j)).symm⟩

private structure ChartsAppend {k l n : ℕ} {H : HistoryTree l} (e : Fin k ≃ Fin l)
    (B : AddressedAppend H) (C : InsertionChart H.vertices k n) where
  labels : Fin (k+n) ≃ Fin B.arity
  old : ∀ i, labels (Fin.castAdd n i) = B.keep.spin (e i)
  first : labels C.tested.1 = B.first
  second : labels C.tested.2 = B.second
  meets : NativeMeets (reindexOriginal B.after.original labels)
    (appendMatrix (reindexSkeleton H.skeleton e) C.port C.fresh)

private theorem chartsAppend_of_exits (hSame : SameOriginalTerminalStatement)
    {k l n : ℕ} {H : HistoryTree l} (e : Fin k ≃ Fin l) (B : AddressedAppend H)
    (C : InsertionChart H.vertices k n)
    (v : Fin n → Fin (B.after.vertices+1)) (lab : Fin n → Fin B.arity)
    (hv : ∀ i, Located B (C.port i) (v i))
    (hl : ∀ i, legalAddress H.skeleton (C.port i))
    (he : ∀ i, FreshExit B (v i) (lab i))
    (hinj : Function.Injective lab)
    (hm : ∀ i j, pairMeet B.after.original (lab i,lab j) = C.fresh i j)
    (h₁ : (finSumFinEquiv.symm C.tested.1).elim (B.keep.spin ∘ e) lab = B.first)
    (h₂ : (finSumFinEquiv.symm C.tested.2).elim (B.keep.spin ∘ e) lab = B.second) :
    Nonempty (ChartsAppend e B C) := by
  let f : Fin (k+n) → Fin B.arity := (Sum.elim (B.keep.spin ∘ e) lab) ∘ finSumFinEquiv.symm
  have ho (i : Fin k) : f (Fin.castAdd n i) = B.keep.spin (e i) := by
    simp [f]
  have hn (i : Fin n) : f (Fin.natAdd k i) = lab i := by
    simp [f]
  have hsur : Function.Surjective f := by
    intro j
    rcases B.exhaustive j with ⟨i,rfl⟩ | rfl | rfl
    · exact ⟨Fin.castAdd n (e.symm i), (ho _).trans (congrArg B.keep.spin (e.apply_symm_apply i))⟩
    · exact ⟨C.tested.1,h₁⟩
    · exact ⟨C.tested.2,h₂⟩
  have hinjSum : Function.Injective (Sum.elim (B.keep.spin ∘ e) lab) := by
    rintro (i|i) (j|j) hh
    · exact congrArg Sum.inl ((B.keep.spin_injective.comp e.injective) hh)
    · exact ((he j).1 (e i) hh).elim
    · exact ((he i).1 (e j) hh.symm).elim
    · exact congrArg Sum.inr (hinj hh)
  have hi : Function.Injective f := hinjSum.comp finSumFinEquiv.symm.injective
  let fEquiv := Equiv.ofBijective f ⟨hi,hsur⟩
  refine ⟨⟨fEquiv,ho,h₁,h₂,?_⟩⟩
  intro i j
  change pairMeet B.after.original (f i,f j) = appendMatrix _ C.port C.fresh i j
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
  simp only [f,Function.comp_apply,appendMatrix,Equiv.symm_apply_apply]
  rcases a with i|i <;> rcases b with j|j <;> simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  · rw [pairMeet_keep hSame B]
    unfold terminalMeet
    rw [addressMeet_reindex]
    exact hSame H.vertices l H.skeleton H.original ⟨H.contraction⟩ (e i) (e j)
  · rw [addressMeet_reindex]
    exact freshExit_old_pairMeet hSame B _ (hl j) _ (hv j) _ (he j) (e i)
  · rw [addressMeet_reindex]
    exact (nativeMeet_comm hSame B.after (lab i) _).trans
      (freshExit_old_pairMeet hSame B _ (hl i) _ (hv i) _ (he i) (e j))
  · exact hm i j

private theorem chartOldPair_agrees (hSame : SameOriginalTerminalStatement)
    {k l : ℕ} {H : HistoryTree l} (e : Fin k ≃ Fin l) (B : AddressedAppend H) (i j : Fin k)
    (hi : B.first = B.keep.spin (e i)) (hj : B.second = B.keep.spin (e j)) :
    Nonempty (ChartsAppend e B (oldChart i j)) := by
  apply chartsAppend_of_exits hSame e B (oldChart i j)
    Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  · exact fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i
  · change (finSumFinEquiv.symm (Fin.castAdd 0 i)).elim _ _ = B.first
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact hi.symm
  · change (finSumFinEquiv.symm (Fin.castAdd 0 j)).elim _ _ = B.second
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact hj.symm

private theorem chartOldFresh_agrees (hSame : SameOriginalTerminalStatement)
    {k l : ℕ} {H : HistoryTree l} (e : Fin k ≃ Fin l) (B : AddressedAppend H) (i : Fin k)
    (b : TreeAddress H.vertices) (v : Fin (B.after.vertices+1))
    (hL : legalAddress H.skeleton b) (hV : Located B b v)
    (h₁ : B.first = B.keep.spin (e i)) (hE : FreshExit B v B.second) :
    Nonempty (ChartsAppend e B (oldFreshChart i b)) := by
  apply chartsAppend_of_exits hSame e B (oldFreshChart i b)
    (fun _ => v) (fun _ => B.second) (fun _ => hV) (fun _ => hL) (fun _ => hE)
  · exact fun i j _ => Subsingleton.elim i j
  · exact fun _ _ => nativeMeet_self hSame B.after B.second
  · simpa [oldFreshChart] using h₁.symm
  · simp [oldFreshChart]

private theorem chartTwoFresh_agrees (hSame : SameOriginalTerminalStatement)
    {k l : ℕ} {H : HistoryTree l} (e : Fin k ≃ Fin l) (B : AddressedAppend H)
    (b c : TreeAddress H.vertices) (v w : Fin (B.after.vertices+1))
    (hL₁ : legalAddress H.skeleton b) (hL₂ : legalAddress H.skeleton c)
    (hV₁ : Located B b v) (hV₂ : Located B c w)
    (hE₁ : FreshExit B v B.first) (hE₂ : FreshExit B w B.second)
    (hd : DistinctExitFields B v w) :
    Nonempty (ChartsAppend e B (twoFreshChart (reindexSkeleton H.skeleton e) b c)) := by
  let C := twoFreshChart (reindexSkeleton H.skeleton e) b c
  let V (j : Fin 2) := if j = 0 then v else w
  let lab (j : Fin 2) := if j = 0 then B.first else B.second
  have hv (i : Fin 2) : Located B (C.port i) (V i) := by
    by_cases h : i = 0 <;> simp [C,twoFreshChart,V,h,hV₁,hV₂]
  have hl (i : Fin 2) : legalAddress H.skeleton (C.port i) := by
    by_cases h : i = 0 <;> simp [C,twoFreshChart,h,hL₁,hL₂]
  have he (i : Fin 2) : FreshExit B (V i) (lab i) := by
    by_cases h : i = 0 <;> simp [V,lab,h,hE₁,hE₂]
  have hi : Function.Injective lab := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lab,B.distinct,Ne.symm B.distinct]
  have hm : pairMeet B.after.original (B.first,B.second) = addressMeet H.skeleton b c :=
    (freshExit_pairMeet hSame B _ _ hE₁ hE₂ hd).trans
      (located_meet B b c hL₁ hL₂ _ _ hV₁ hV₂)
  have hs : pairMeet B.after.original (B.second,B.first) = addressMeet H.skeleton c b :=
    (nativeMeet_comm hSame B.after _ _).trans (hm.trans (addressMeet_comm _ _ _))
  apply chartsAppend_of_exits hSame e B C V lab hv hl he hi
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [C,twoFreshChart,exitsMeet,lab,hm,hs,nativeMeet_self hSame B.after,addressMeet_reindex]
  · simp [C,twoFreshChart,lab]
  · simp [C,twoFreshChart,lab]

end ChartAgreement

section TransitionMeasurability

private theorem measurable_choiceAddress_family {X : Type} [MeasurableSpace X] {v k : ℕ}
    (D : Trial) (T : X → MarkedSkeleton v k) (h : ∀ i, Measurable (fun x => (T x).level i)) :
    Measurable (fun p : X × AddressChoice v => choiceAddress D (T p.1) p.2) := by
  have hS : Measurable (fun p : X × Fin (v+1) => (p.2,(T p.1).level p.2)) := by
    refine measurable_snd.prodMk (measurable_discrete_sections _ h)
  have hR : Measurable (fun p : X × (Fin (v+1) × ℝ) => (p.2.1,freeQuantile D p.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_freeQuantile D).comp (measurable_snd.comp measurable_snd))
  convert (hS.sumElim hR).comp (MeasurableEquiv.prodSumDistrib X (Fin (v+1)) (Fin (v+1) × ℝ)).measurable using 1
  funext p
  rcases p with ⟨x,i|b⟩ <;> rfl

private theorem measurable_addressMeet_family {X : Type} [MeasurableSpace X] {v k : ℕ}
    (T : X → MarkedSkeleton v k) (h : ∀ i, Measurable (fun x => (T x).level i))
    (P : Fin (v+1) → Fin (v+1)) (hP : ∀ x, (T x).parent = P)
    (a b : X → TreeAddress v) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => addressMeet (T x) (a x) (b x)) := by
  let A (i j : Fin (v+1)) := ∃ n ≤ v, ascendWithParent P j n = i
  have hA (x : X) (i j : Fin (v+1)) : onAncestry (T x) i j ↔ A i j := by
    unfold onAncestry A
    rw [← hP x]
    simp only [ascendWithParent_eq]
  let f (p : X × (Fin (v+1) × Fin (v+1))) :=
    addressMeet (T p.1) (p.2.1,(a p.1).2) (p.2.2,(b p.1).2)
  have hm : Measurable f := by
    apply measurable_discrete_sections
    rintro ⟨i,j⟩
    dsimp only [f]
    by_cases e : i = j
    · simpa only [addressMeet,e,ite_true,Function.comp_apply] using
        (measurable_snd.comp ha).min (measurable_snd.comp hb)
    by_cases h₁ : A i j
    · simpa only [addressMeet,e,ite_false,hA,h₁,ite_true,Function.comp_def] using measurable_snd.comp ha
    by_cases h₂ : A j i
    · simpa only [addressMeet,e,ite_false,hA,h₁,h₂,ite_true,Function.comp_def] using measurable_snd.comp hb
    let C : Finset (Fin (v+1)) := Finset.univ.filter (fun r => A r i ∧ A r j)
    have he (x : X) :
        addressMeet (T x) (i,(a x).2) (j,(b x).2) = C.sup (T x).level := by
      have hc : commonVertices (T x) i j = C := by
        ext r
        simp only [commonVertices,C,Finset.mem_filter,Finset.mem_univ,true_and,hA]
      rw [← hc,← addressMeet_vertices]
      simp only [addressMeet,e,hA,h₁,h₂,ite_false]
    simp_rw [he]
    induction C using Finset.induction_on with
    | empty => exact measurable_const
    | @insert i s hi ih =>
      simpa only [Finset.sup_insert] using (h i).max ih
  exact hm.comp (measurable_id.prodMk ((measurable_fst.comp ha).prodMk (measurable_fst.comp hb)))

private theorem measurable_appendMatrix {X : Type} [MeasurableSpace X] {v k n : ℕ}
    (T : X → MarkedSkeleton v k) (h : ∀ i, Measurable (fun x => (T x).level i))
    (P : Fin (v+1) → Fin (v+1)) (hP : ∀ x, (T x).parent = P)
    (L : Fin k → Fin (v+1)) (hL : ∀ x, (T x).terminal = L)
    (port : X → Fin n → TreeAddress v) (hp : ∀ i, Measurable (fun x => port x i))
    (fresh : X → MeetMatrix n) (hf : ∀ i j, Measurable (fun x => fresh x i j)) :
    Measurable (fun x => appendMatrix (T x) (port x) (fresh x)) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval fun j => ?_)
  unfold appendMatrix
  cases finSumFinEquiv.symm i with
  | inl i =>
    cases finSumFinEquiv.symm j with
    | inl j =>
      simpa only [terminalMeet,hL] using measurable_addressMeet_family T h P hP
        (fun _ => (L i,1)) (fun _ => (L j,1)) measurable_const measurable_const
    | inr j =>
      simpa only [hL] using measurable_addressMeet_family T h P hP
        (fun _ => (L i,1)) (fun x => port x j) measurable_const (hp j)
  | inr i =>
    cases finSumFinEquiv.symm j with
    | inl j =>
      simpa only [hL] using measurable_addressMeet_family T h P hP
        (fun _ => (L j,1)) (fun x => port x i) measurable_const (hp i)
    | inr j => exact hf i j

private theorem measurable_twoFreshMatrix {X : Type} [MeasurableSpace X] {v k : ℕ}
    (T : X → MarkedSkeleton v k) (h : ∀ i, Measurable (fun x => (T x).level i))
    (P : Fin (v+1) → Fin (v+1)) (hP : ∀ x, (T x).parent = P)
    (L : Fin k → Fin (v+1)) (hL : ∀ x, (T x).terminal = L)
    (a b : X → TreeAddress v) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => appendMatrix (T x) (twoFreshChart (T x) (a x) (b x)).port
      (twoFreshChart (T x) (a x) (b x)).fresh) := by
  let port (x : X) (i : Fin 2) := if i = 0 then a x else b x
  have hp (i : Fin 2) : Measurable (fun x => port x i) := by
    by_cases hi : i = 0 <;> simp [port,hi,ha,hb]
  change Measurable (fun x => appendMatrix (T x) (port x) (exitsMeet (T x) (port x)))
  apply measurable_appendMatrix T h P hP L hL port hp
  intro i j
  by_cases he : i = j
  · simp only [exitsMeet,he,ite_true,measurable_const]
  · simpa only [exitsMeet,he,ite_false] using
      measurable_addressMeet_family T h P hP (fun x => port x i) (fun x => port x j) (hp i) (hp j)

private theorem measurable_chartIntegral {X I : Type} [MeasurableSpace X] [MeasurableSpace I] {v k : ℕ}
    (D : Trial) (T : I → MarkedSkeleton v k) (h : ∀ i, Measurable (fun x => (T x).level i))
    (P : Fin (v+1) → Fin (v+1)) (hP : ∀ x, (T x).parent = P)
    (L : Fin k → Fin (v+1)) (hL : ∀ x, (T x).terminal = L)
    (x : I → X) (hx : Measurable x)
    (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ)
    (hF : ∀ n ab, Measurable (fun y : X × MeetMatrix (k+n) => F n y.1 y.2 ab)) :
    Measurable (fun t => chartIntegral D (T t) (x t) F) := by
  have hd (i : Fin (v+1)) : Measurable (fun t => outgoingCount (T t) i) := by
    simp only [outgoingCount,hP,hL]
    exact measurable_const
  have hμ := measurable_rankMeasure D T h (fun i => by simpa only [hP] using h (P i)) hd
  have hA := measurable_choiceAddress_family D T h
  apply measurable_rankedEvaluation D T hμ
  · intro i j
    by_cases hij : i = j
    · simp only [chartTests,hij,ite_true,measurable_const]
    simp only [chartTests,hij,ite_false]
    exact (hF 0 (oldChart (v := v) i j).tested).comp (hx.prodMk
      (measurable_appendMatrix T h P hP L hL _ (fun i => Fin.elim0 i) _ (fun i => Fin.elim0 i)))
  · intro i
    exact (hF 1 (i.castAdd 1,Fin.natAdd k 0)).comp ((hx.comp measurable_fst).prodMk
      (measurable_appendMatrix (T ∘ Prod.fst) (fun j => (h j).comp measurable_fst)
        P (fun t => hP t.1) L (fun t => hL t.1) _ (fun _ => hA) _ (fun _ _ => measurable_const)))
  · let fst : (I × AddressChoice v) × AddressChoice v → I := Prod.fst ∘ Prod.fst
    have hf : Measurable fst := measurable_fst.comp measurable_fst
    have hB : Measurable (fun p : (I × AddressChoice v) × AddressChoice v =>
        choiceAddress D (T p.1.1) p.2) := hA.comp (hf.prodMk measurable_snd)
    exact (hF 2 (Fin.natAdd k 0,Fin.natAdd k 1)).comp ((hx.comp hf).prodMk
      (measurable_twoFreshMatrix (T ∘ fst) (fun j => (h j).comp hf)
        P (fun t => hP t.1.1) L (fun t => hL t.1.1) _ _ (hA.comp measurable_fst) hB))
  · have hc : Measurable (fun p : I × AddressChoice v => cdf D (choiceAddress D (T p.1) p.2).2) :=
      (Paper.parisiCDF_measurable D.profile.val).comp
        (measurable_subtype_coe.comp (measurable_snd.comp hA))
    exact hc.mul ((hF 2 (Fin.natAdd k 0,Fin.natAdd k 1)).comp ((hx.comp measurable_fst).prodMk
      (measurable_twoFreshMatrix (T ∘ Prod.fst) (fun j => (h j).comp measurable_fst)
        P (fun t => hP t.1) L (fun t => hL t.1) _ _ hA hA)))
  · simp only [chartTests,ite_self,measurable_const]
  · exact measurable_const

private def MatrixSkeleton {k : ℕ} (M : MeetMatrix k) (T : (v : ℕ) × MarkedSkeleton v k) : Prop :=
  MeetGenerated T.2 ∧ ∀ i j, terminalMeet T.2 i j = M i j

private theorem measurableSet_matrixSkeleton {X : Type} [MeasurableSpace X] {k : ℕ}
    (M : X → MeetMatrix k) (hm : ∀ i j, Measurable (fun x => M x i j)) :
    MeasurableSet {x | ∃ T, MatrixSkeleton (M x) T} := by
  let m := Fintype.card (Fin 2 ⊕ (Fin k × Fin k))
  let u (x : X) : Fin m → Level := matrixLevels (M x)
  let V (C : SkeletonTemplate k m) : Set X := {x | templateValid C (u x ∘ C.2.2.2) (M x)}
  have he : {x | ∃ T, MatrixSkeleton (M x) T} = ⋃ c, V c := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨v,T⟩,hT,hM⟩
      have hM' : terminalMeet T = M x := funext fun i => funext (hM i)
      have hcover (i j : Fin k) : ∃ z, u x z = terminalMeet T i j :=
        hM' ▸ matrixLevels_entry (M x) i j
      obtain ⟨C,hC⟩ := skeleton_template_cover T hT (u x) (matrixLevels_zero _) hcover
      refine ⟨C,?_⟩
      change templateValid C _ (M x)
      rw [← hM']
      exact hC
    · rintro ⟨C,hC⟩
      let T := skeletonOfTemplate C _ hC
      have he (i j : Fin k) : terminalMeet T i j = M x i j :=
        (skeletonOfTemplate_meet C _ hC i j).trans (hC.2.2.2.2.2.2.1 i j)
      refine ⟨⟨C.1,T⟩,fun a ha => ?_,he⟩
      obtain ⟨i,j,hi,hl⟩ := hC.2.2.2.2.2.2.2 a ha
      exact ⟨i,j,(skeletonOfTemplate_anc C _ hC _ _).mpr hi,
        (skeletonOfTemplate_meet C _ hC _ _).trans hl⟩
  rw [he]
  exact MeasurableSet.iUnion fun c =>
    measurableSet_templateValid c _ _ (fun i => measurable_matrixLevels M hm (c.2.2.2 i)) hm

private def matrixIntegral {X : Type} {k : ℕ} (D : Trial) (M : MeetMatrix k) (x : X)
    (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ) : ℝ :=
  if h : ∃ T, MatrixSkeleton M T then chartIntegral D (Classical.choose h).2 x F else 0

private theorem matrixIntegral_eq {X : Type} {v k : ℕ}
    (D : Trial) (M : MeetMatrix k) (x : X)
    (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ)
    (T : MarkedSkeleton v k) (hk : 0 < k) (hT : MatrixSkeleton M ⟨v,T⟩) :
    matrixIntegral D M x F = chartIntegral D T x F := by
  have he : ∃ T, MatrixSkeleton M T := ⟨_,hT⟩
  rw [matrixIntegral,dite_eq_left he]
  have hJ := Classical.choose_spec he
  exact chartIntegral_invariant D T _ _ _ hk hT.1 hJ.1
    (fun i j => (hJ.2 i j).trans (hT.2 i j).symm)

set_option maxHeartbeats 1000000 in
private theorem measurable_matrixIntegral {X I : Type} [MeasurableSpace X] [MeasurableSpace I] {k : ℕ}
    (D : Trial) (hk : 0 < k) (M : I → MeetMatrix k) (hm : ∀ i j, Measurable (fun t => M t i j))
    (x : I → X) (hx : Measurable x)
    (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ)
    (hF : ∀ n ab, Measurable (fun y : X × MeetMatrix (k+n) => F n y.1 y.2 ab)) :
    Measurable (fun t => matrixIntegral D (M t) (x t) F) := by
  let S : Set I := {t | ∃ T, MatrixSkeleton (M t) T}
  have hs : MeasurableSet S := measurableSet_matrixSkeleton M hm
  apply measurable_of_restrict_of_restrict_compl hs
  · let T (t : S) := Classical.choose t.property
    have hT (t : S) : MatrixSkeleton (M t) (T t) := Classical.choose_spec t.property
    let u (t : S) := matrixLevels (M t)
    have hu (z) : Measurable (fun t : S => u t z) :=
      (measurable_matrixLevels M hm z).comp measurable_subtype_coe
    have htm (i j : Fin k) : Measurable (fun t : S => terminalMeet (T t).2 i j) := by
      simp_rw [fun t : S => (hT t).2 i j]
      exact (hm i j).comp measurable_subtype_coe
    have he (t : S) : matrixIntegral D (M t) (x t) F = chartIntegral D (T t).2 (x t) F :=
      matrixIntegral_eq D _ _ _ _ hk (hT t)
    change Measurable (fun t : S => matrixIntegral D (M t) (x t) F)
    simp_rw [he]
    have hU (t : S) (i j : Fin k) : ∃ z, u t z = terminalMeet (T t).2 i j := by
      rw [(hT t).2]
      exact matrixLevels_entry _ i j
    apply measurable_of_skeleton_charts T (fun t => (hT t).1) u hu
      (fun _ => matrixLevels_zero _) hU htm (fun t _ J => chartIntegral D J (x t) F)
    · intro t v J hJ h
      exact chartIntegral_invariant D (T t).2 J (x t) F hk (hT t).1 hJ h
    · intro C
      let W : Set S := {t | templateValid C (u t ∘ C.2.2.2) (terminalMeet (T t).2)}
      let J (t : W) : MarkedSkeleton C.1 k := skeletonOfTemplate C _ t.property
      change Measurable (fun t : W => chartIntegral D (J t) (x t.val.val) F)
      exact measurable_chartIntegral D J (fun j => (hu (C.2.2.2 j)).comp measurable_subtype_coe)
        C.2.1 (fun _ => rfl) C.2.2.1 (fun _ => rfl)
        (fun t => x t.val.val) ((hx.comp measurable_subtype_coe).comp measurable_subtype_coe) F hF
  · have he : (fun t : (Sᶜ : Set I) => matrixIntegral D (M t) (x t) F) = fun _ => 0 := by
      funext t
      exact dite_eq_right t.property
    change Measurable (fun t : (Sᶜ : Set I) => matrixIntegral D (M t) (x t) F)
    rw [he]
    exact measurable_const

end TransitionMeasurability

section ActualTransitions

private def ChartMove {v k : ℕ} : WithinMove v k → Prop
  | .branch _ _ => False
  | _ => True

private theorem chartIntegral_eq_within {X : Type} {k l : ℕ} {D : Trial}
    (hSame : SameOriginalTerminalStatement) {H : HistoryTree l} (e : Fin k ≃ Fin l)
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    (x : X) (F : (n : ℕ) → X → MeetMatrix (k+n) → (Fin (k+n) × Fin (k+n)) → ℝ)
    (f : WithinMove H.vertices l → ℝ)
    (hBranch : ∀ b w, LegalMove D H (.branch b w) → f (.branch b w) = 0)
    (hAgree : ∀ n (u : WithinMove H.vertices l) (C : InsertionChart H.vertices k n),
      LegalMove D H u → ChartMove u → ChartsAppend e (u.apply A) C →
        f u = F n x (appendMatrix (reindexSkeleton H.skeleton e) C.port C.fresh) C.tested) :
    chartIntegral D (reindexSkeleton H.skeleton e) x F = withinMoveIntegral (D := D) H f := by
  let T := reindexSkeleton H.skeleton e
  let eval := fun (n : ℕ) (C : InsertionChart H.vertices k n) => F n x
    (appendMatrix T C.port C.fresh) C.tested
  let f' : WithinMove H.vertices l → ℝ := fun u => match u with
    | .oldPair i j _ => eval 0 (oldChart (e.symm i) (e.symm j))
    | .oldFresh i b => eval 1 (oldFreshChart (e.symm i) (choiceAddress D T b))
    | .separate b c => eval 2 (twoFreshChart T (choiceAddress D T b) (choiceAddress D T c))
    | .same b => eval 2 (twoFreshChart T (choiceAddress D T b) (choiceAddress D T b))
    | .branch _ _ => 0
  change rankedSourceEvaluation D T (chartTests D T x F) = _
  rw [show rankedSourceEvaluation D T (chartTests D T x F) = _ from
    rankedEvaluation_reindex D H.skeleton e _]
  calc
    _ = withinMoveIntegral (D := D) H f' := by
      apply congrArg (rankedSourceEvaluation D H.skeleton)
      simp only [chartTests]
      congr 1
      funext i j
      by_cases h : i = j
      · simp [h]
      · have he : e.symm i ≠ e.symm j := fun hh => h (e.symm.injective hh)
        rw [ite_eq_right he, dite_eq_left (show i ≠ j from h)]
    _ = withinMoveIntegral (D := D) H f := by
      apply withinMoveIntegral_congr_legal
      intro u hu
      cases u with
      | oldPair i j h =>
        obtain ⟨hi,hj,_,_⟩ := hA.1 i j h
        have hi' : (A.oldPair i j h).first = (A.oldPair i j h).keep.spin (e (e.symm i)) := by
          simpa only [Equiv.apply_symm_apply] using hi
        have hj' : (A.oldPair i j h).second = (A.oldPair i j h).keep.spin (e (e.symm j)) := by
          simpa only [Equiv.apply_symm_apply] using hj
        obtain ⟨P⟩ := chartOldPair_agrees hSame e _ _ _ hi' hj'
        exact (hAgree 0 (.oldPair i j h) _ hu trivial P).symm
      | oldFresh i b =>
        obtain ⟨a,ha,hi,hExit,_,_⟩ := hA.2.1 i b hu
        have hi' : (A.oldFresh i b).first = (A.oldFresh i b).keep.spin (e (e.symm i)) := by
          simpa only [Equiv.apply_symm_apply] using hi
        obtain ⟨P⟩ := chartOldFresh_agrees hSame e _ (e.symm i) _ _
          (legalChoice_address hu) ha hi' hExit
        exact (hAgree 1 (.oldFresh i b) _ hu trivial P).symm
      | separate b c =>
        obtain ⟨i,j,hi,hj,h₁,h₂,hd,_,_⟩ := hA.2.2.1 b c hu.1 hu.2
        obtain ⟨P⟩ := chartTwoFresh_agrees hSame e _ _ _ _ _
          (legalChoice_address hu.1) (legalChoice_address hu.2) hi hj h₁ h₂ hd
        exact (hAgree 2 (.separate b c) _ hu trivial P).symm
      | same b =>
        obtain ⟨i,hi,h₁,h₂,hd,_,_⟩ := hA.2.2.2.1 b hu
        obtain ⟨P⟩ := chartTwoFresh_agrees hSame e _ _ _ _ _
          (legalChoice_address hu) (legalChoice_address hu) hi hi h₁ h₂ hd
        exact (hAgree 2 (.same b) _ hu trivial P).symm
      | branch b w => exact (hBranch b w hu).symm

private theorem appendMeetGenerated_of_list (hSame : SameOriginalTerminalStatement) (hObs : ObservedAddressStatement)
    (D : Trial) (hD : ScalarRowData D) {k l : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hH : MeetGenerated H.skeleton)
    (b : Fin l → TreeAddress H.vertices) (v : Fin l → Fin (B.after.vertices+1))
    (label : Fin l → Fin B.arity)
    (hLegal : ∀ i, legalAddress H.skeleton (b i))
    (hLoc : ∀ i, Located B (b i) (v i))
    (hExit : ∀ i, FreshExit B (v i) (label i))
    (hCover : OnlyAppendVertices B (List.ofFn b) (List.ofFn (B.after.skeleton.terminal ∘ label))) :
    MeetGenerated B.after.skeleton := by
  apply appendMeetGenerated hSame hObs D hD B hH b v label hLegal hLoc hExit
  intro a
  rcases hCover a with h | ⟨c,hc,hl⟩ | h
  · exact Or.inl h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact Or.inr (Or.inl ⟨i,congrArg Prod.fst ((show B.keep.point (b i) = _ from hLoc i).symm.trans hl)⟩)
  · exact Or.inr (Or.inr (List.mem_ofFn.mp h))

private theorem chartMove_meetGenerated (hSame : SameOriginalTerminalStatement)
    (hObs : ObservedAddressStatement) (D : Trial) (hD : ScalarRowData D)
    {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (hA : CanonicalAppendGeometry A) (hH : MeetGenerated H.skeleton)
    (u : WithinMove H.vertices k) (hu : LegalMove D H u) (hc : ChartMove u) :
    MeetGenerated (u.apply A).after.skeleton := by
  cases u with
  | oldPair i j h =>
    apply appendMeetGenerated_of_list (l := 0) hSame hObs D hD (A.oldPair i j h) hH
      Fin.elim0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    exact (hA.1 i j h).2.2.1
  | oldFresh i b =>
    obtain ⟨a,ha,_,hExit,hCover,_⟩ := hA.2.1 i b hu
    exact appendMeetGenerated_of_list (l := 1) hSame hObs D hD (A.oldFresh i b) hH
      (fun _ => choiceAddress D H.skeleton b) (fun _ => a) (fun _ => (A.oldFresh i b).second)
      (fun _ => legalChoice_address hu) (fun _ => ha) (fun _ => hExit) hCover
  | separate b c =>
    obtain ⟨a,v,ha,hv,h₁,h₂,_,hCover,_⟩ := hA.2.2.1 b c hu.1 hu.2
    apply appendMeetGenerated_of_list (l := 2) hSame hObs D hD (A.separate b c) hH
      (fun j => if j = 0 then choiceAddress D H.skeleton b else choiceAddress D H.skeleton c)
      (fun j => if j = 0 then a else v)
      (fun j => if j = 0 then (A.separate b c).first else (A.separate b c).second)
    · intro j
      by_cases h : j = 0 <;> simp [h,legalChoice_address hu.1,legalChoice_address hu.2]
    · intro j
      by_cases h : j = 0 <;> simp [h,ha,hv]
    · intro j
      by_cases h : j = 0 <;> simp [h,h₁,h₂]
    · exact hCover
  | same b =>
    obtain ⟨a,ha,h₁,h₂,_,hCover,_⟩ := hA.2.2.2.1 b hu
    apply appendMeetGenerated_of_list (l := 2) hSame hObs D hD (A.same b) hH
      (fun _ => choiceAddress D H.skeleton b) (fun _ => a)
      (fun j => if j = 0 then (A.same b).first else (A.same b).second)
      (fun _ => legalChoice_address hu) (fun _ => ha)
    · intro j
      by_cases h : j = 0 <;> simp [h,h₁,h₂]
    · intro j
      rcases hCover j with h | ⟨c,hc,hLoc⟩ | h
      · exact Or.inl h
      · have he : c = choiceAddress D H.skeleton b := by simpa only [List.mem_singleton] using hc
        subst c
        exact Or.inr (Or.inl ⟨_,by simp [List.ofFn_succ],hLoc⟩)
      · exact Or.inr (Or.inr h)
  | branch b w => exact hc.elim

private def TagAnchor {k : ℕ} (H : HistoryTree k) (q : Level) (s : Fin k) : Prop :=
  ∃ (a : Fin (H.vertices+1)) (m : HistoryMark H.vertices) (M : List (HistoryMark H.vertices)),
    H.skeleton.level a = q ∧ onAncestry H.skeleton a (H.skeleton.terminal s) ∧
    H.marks = m :: M ∧ m.vertex = a ∧ m.rank = none ∧ m.name = 0 ∧
    ∀ j ∈ H.marks, (j : HistoryMark H.vertices).rank = none → j.vertex = a

private theorem TagAnchor.tag_iff (hSame : SameOriginalTerminalStatement)
    {k : ℕ} {H : HistoryTree k} {q : Level} {s : Fin k} (h : TagAnchor H q s) (ab : Fin k × Fin k) :
    atOriginalTag H ab q ↔ pairMeet H.original ab = q ∧ q ≤ pairMeet H.original (s,ab.1) := by
  obtain ⟨a,j,M,ha,hs,hM,hv,hr,hna,hOnly⟩ := h
  exact tag_iff_meet_and_stem hSame H q s a ha hs j M hM hv hr hna hOnly ab

private theorem keptVertex_ancestry {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (a : Fin (H.vertices+1)) (s : Fin k) (h : onAncestry H.skeleton a (H.skeleton.terminal s)) :
    onAncestry B.after.skeleton (B.keep.vertex a) (B.after.skeleton.terminal (B.keep.spin s)) := by
  apply (vertexAncestor_iff_meet _ _ _).mpr
  have he := located_meet B (a,H.skeleton.level a) (H.skeleton.terminal s,1)
    (Or.inl rfl) (Or.inl (H.skeleton.ends s).symm) _ _ (B.keep.keep_vertex a) (located_terminal B s)
  rw [he,keepVertex_level B a,← H.skeleton.ends s]
  exact (vertexAncestor_iff_meet _ _ _).mp h

private theorem legalMove_appendMarks {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : LegalMove D H u) :
    ∃ extra, AppendMarks (u.apply A) extra := by
  cases u with
  | oldPair i j h => exact ⟨[],(hA.1 i j h).2.2.2⟩
  | oldFresh i b =>
    obtain ⟨v,_,_,_,_,h⟩ := hA.2.1 i b hu
    exact ⟨_,h⟩
  | separate b c =>
    obtain ⟨v,w,_,_,_,_,_,_,h⟩ := hA.2.2.1 b c hu.1 hu.2
    exact ⟨_,h⟩
  | same b =>
    obtain ⟨v,_,_,_,_,_,h⟩ := hA.2.2.2.1 b hu
    exact ⟨_,h⟩
  | branch b w =>
    obtain ⟨v,z,_,_,_,_,_,_,_,_,_,h⟩ := hA.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    exact ⟨_,h⟩

private theorem TagAnchor.keep {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : LegalMove D H u)
    {q : Level} {s : Fin k} (h : TagAnchor H q s) :
    TagAnchor (u.apply A).after q ((u.apply A).keep.spin s) := by
  let B := u.apply A
  obtain ⟨a,m,M,ha,hs,hm,he,hr,hn,hOnly⟩ := h
  obtain ⟨extra,hx⟩ := legalMove_appendMarks hA u hu
  let lift : HistoryMark H.vertices → HistoryMark B.after.vertices :=
    fun m => ⟨m.name,m.rank,B.keep.vertex m.vertex⟩
  refine ⟨B.keep.vertex a,lift m,M.map lift ++ extra,
    (keepVertex_level B a).trans ha,keptVertex_ancestry B a s hs,?_,
    congrArg B.keep.vertex he,hr,hn,keep_rank_none_of_legal_move hA u hu a hOnly⟩
  rw [hx.2,hm]
  rfl

private theorem TagAnchor.kept_pair (hSame : SameOriginalTerminalStatement)
    {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) {q : Level} {s : Fin k}
    (h : TagAnchor H q s) (h' : TagAnchor B.after q (B.keep.spin s)) (ab : Fin k × Fin k) :
    atOriginalTag B.after (B.keep.spin ab.1,B.keep.spin ab.2) q ↔ atOriginalTag H ab q := by
  rw [h'.tag_iff hSame,h.tag_iff hSame, pairMeet_keep hSame B, pairMeet_keep hSame B]

private theorem branch_not_originalTag (hSame : SameOriginalTerminalStatement)
    {D : Trial} {k : ℕ} {H : HistoryTree k} {A : AddressedSource D H}
    (hA : CanonicalAppendGeometry A) (b : AddressChoice H.vertices) (w : ℝ)
    (hu : LegalMove D H (.branch b w)) {q : Level} {s : Fin k} (h : TagAnchor H q s) :
    ¬ atOriginalTag (A.branch b w).after ((A.branch b w).first,(A.branch b w).second) q := by
  let B := A.branch b w
  obtain ⟨a,m,M,ha,hs,hm,hv,hr,hn,hOnly⟩ := h
  obtain ⟨i,z,hi,hz,ht,hnz,hp,h₁,h₂,hd,_,_⟩ := hA.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
  have hMeet : pairMeet B.after.original (B.first,B.second) = B.after.skeleton.level z := by
    rw [freshExit_pairMeet hSame B z z h₁ h₂ hd]
    simp only [addressMeet,ite_true,min_self]
  have hz' := testedVertex_eq_ancestor_at_meet B.after (B.first,B.second) z
    (freshExit_ancestor B z B.first h₁) hMeet.symm
  intro htest
  have ha' := testedVertex_of_originalTag B.after (B.keep.vertex a)
    (keep_rank_none_of_legal_move hA (.branch b w) hu a hOnly) htest
  have he := ha'.symm.trans hz'
  exact hz (a,H.skeleton.level a) (Or.inl rfl) (he ▸ B.keep.keep_vertex a)

end ActualTransitions

section TaggedScalarModel

private def pairSlots {n : ℕ} (a b c : Fin n × Fin n) : Fin 3 → Fin n × Fin n
  | 0 => a
  | 1 => b
  | _ => c

private def scalarBlock {n : ℕ} (p : Fin 3 → Fin n × Fin n) (S : Finset (Fin 3))
    (σ : Fin n → Configuration 1) : ℝ :=
  ∏ i ∈ S, Paper.spinSign (σ (p i).1 0) * Paper.spinSign (σ (p i).2 0)

private def matrixCumulant {n : ℕ} (D : Trial) (M : MeetMatrix n)
    (a b c : Fin n × Fin n) : ℝ :=
  let v := fun S => matrixSpinMoment D (scalarBlock (pairSlots a b c) S) M
  v {0,1,2} - v {0} * v {1,2} - v {1} * v {0,2} - v {2} * v {0,1} +
    2 * v {0} * v {1} * v {2}

private theorem measurable_matrixCumulant {X : Type} [MeasurableSpace X] {n : ℕ}
    (hMarginal : OriginalMarginalStatement) (D : Trial) (hD : ScalarRowData D)
    (hn : 2 ≤ n) (M : X → MeetMatrix n) (hm : ∀ i j, Measurable (fun x => M x i j))
    (a b c : Fin n × Fin n) : Measurable (fun x => matrixCumulant D (M x) a b c) := by
  have hv (s : Finset (Fin 3)) := measurable_matrixSpinMoment hMarginal D hD hn
    (scalarBlock (pairSlots a b c) s) M hm
  unfold matrixCumulant
  dsimp only
  exact ((((hv {0,1,2}).sub ((hv {0}).mul (hv {1,2}))).sub ((hv {1}).mul (hv {0,2}))).sub
    ((hv {2}).mul (hv {0,1}))).add ((((hv {0}).const_mul 2).mul (hv {1})).mul (hv {2}))

private theorem scalarSourceCumulant_eq_matrix {k n : ℕ} {H : HistoryTree k}
    (hMarginal : OriginalMarginalStatement) (D : Trial) (hD : ScalarRowData D)
    (X : ConnectedSummand H) (left right : Fin k)
    (hn : 2 ≤ n) (e : Fin n ≃ Fin X.arity) (M : MeetMatrix n)
    (hm : NativeMeets (reindexOriginal X.history.original e) M)
    (a b c : Fin n × Fin n)
    (ha : (e a.1,e a.2) = (X.original left,X.original right))
    (hb : (e b.1,e b.2) = X.first)
    (hc : (e c.1,e c.2) = X.second) :
    scalarSourceCumulant D X left right = matrixCumulant D M a b c := by
  have hp (i : Fin 3) :
      (e ((pairSlots a b c i).1), e ((pairSlots a b c i).2)) = X.pair left right i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have he (s : Finset (Fin 3)) : matrixSpinMoment D (scalarBlock (pairSlots a b c) s) M =
      scalarPairMoment D X left right s := by
    rw [matrixSpinMoment_eq hMarginal D hD hn _ _ _ hm]
    unfold spinMomentOnRow scalarPairMoment scalarBlock
    dsimp only [reindexOriginal,Equiv.trans_apply]
    apply integral_congr_ae
    filter_upwards with z
    apply Finset.prod_congr rfl
    intro i _
    rw [← hp]
    rfl
  simp only [scalarSourceCumulant,matrixCumulant,he]

private def NumericTag {n : ℕ} (M : MeetMatrix n) (q : Level)
    (stem : Fin n) (ab : Fin n × Fin n) : Prop :=
  M ab.1 ab.2 = q ∧ q ≤ M stem ab.1

private theorem measurableSet_numericTag {X : Type} [MeasurableSpace X] {n : ℕ}
    (M : X → MeetMatrix n) (hm : ∀ i j, Measurable (fun x => M x i j))
    (q : X → Level) (hq : Measurable q) (stem : Fin n) (ab : Fin n × Fin n) :
    MeasurableSet {x | NumericTag (M x) (q x) stem ab} :=
  (measurableSet_eq_fun (hm ab.1 ab.2) hq).inter
    (measurableSet_le (measurable_subtype_coe.comp hq) (measurable_subtype_coe.comp (hm stem ab.1)))

private def forkPair (n : ℕ) : Fin (2+n) × Fin (2+n) :=
  (Fin.castAdd n (0 : Fin 2), Fin.castAdd n (1 : Fin 2))

private def keepPair {k : ℕ} (n : ℕ) (p : Fin k × Fin k) : Fin (k+n) × Fin (k+n) :=
  (p.1.castAdd n,p.2.castAdd n)

private def modelTaggedIntegrand (D : Trial) {n : ℕ} (m : ℕ)
    (x : Level × (Fin (2+n) × Fin (2+n))) (M : MeetMatrix (2+n+m))
    (b : Fin (2+n+m) × Fin (2+n+m)) : ℝ :=
  let orig := keepPair m (forkPair n)
  let a := keepPair m x.2
  if NumericTag M x.1 orig.1 a ∧ NumericTag M x.1 orig.1 b then matrixCumulant D M orig a b else 0

private def modelSecond (D : Trial) (n : ℕ) (q : Level) (M : MeetMatrix (2+n))
    (a : Fin (2+n) × Fin (2+n)) : ℝ :=
  matrixIntegral D M (q,a) (modelTaggedIntegrand D)

private theorem measurable_modelTaggedIntegrand
    (hMarginal : OriginalMarginalStatement) (D : Trial) (hD : ScalarRowData D)
    {n : ℕ} (m : ℕ) (b : Fin (2+n+m) × Fin (2+n+m)) :
    Measurable (fun x : (Level × (Fin (2+n) × Fin (2+n))) × MeetMatrix (2+n+m) =>
      modelTaggedIntegrand D m x.1 x.2 b) := by
  let X := Level × MeetMatrix (2+n+m)
  let F (y : X × (Fin (2+n) × Fin (2+n))) := modelTaggedIntegrand D m (y.1.1,y.2) y.1.2 b
  have hF : Measurable F := by
    apply measurable_discrete_sections
    intro p
    let a := keepPair m p
    let orig := keepPair m (forkPair n)
    have hM (i j : Fin (2+n+m)) : Measurable (fun x : X => x.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    have h := measurable_matrixCumulant hMarginal D hD (by omega) Prod.snd hM orig a b
    have hs := (measurableSet_numericTag Prod.snd hM Prod.fst measurable_fst orig.1 a).inter
      (measurableSet_numericTag Prod.snd hM Prod.fst measurable_fst orig.1 b)
    exact h.ite hs measurable_const
  exact hF.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst))

private theorem measurable_modelSecond (hMarginal : OriginalMarginalStatement)
    (D : Trial) (hD : ScalarRowData D) (n : ℕ) (a : Fin (2+n) × Fin (2+n)) :
    Measurable (fun x : Level × MeetMatrix (2+n) => modelSecond D n x.1 x.2 a) := by
  have hM (i j : Fin (2+n)) : Measurable (fun x : Level × MeetMatrix (2+n) => x.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_matrixIntegral D (by omega) Prod.snd hM (fun x => (x.1,a))
    (measurable_fst.prodMk measurable_const) (modelTaggedIntegrand D)
    (measurable_modelTaggedIntegrand hMarginal D hD)

private def forkMatrix (q : Level) : MeetMatrix 2 :=
  fun i j => if i = j then 1 else q

private def modelFirst (D : Trial) (q : Level) : ℝ :=
  matrixIntegral D (forkMatrix q) q (modelSecond D)

private theorem measurable_modelFirst (hMarginal : OriginalMarginalStatement)
    (D : Trial) (hD : ScalarRowData D) : Measurable (modelFirst D) := by
  have hM (i j : Fin 2) : Measurable (fun x => forkMatrix x i j) := by
    by_cases h : i = j
    · simp only [forkMatrix,h,ite_true,measurable_const]
    · simp only [forkMatrix,h,ite_false]
      exact measurable_id
  exact measurable_matrixIntegral D (by decide) forkMatrix hM id measurable_id _
    (measurable_modelSecond hMarginal D hD)

private theorem terminalMeet_reindex {v k l : ℕ} (T : MarkedSkeleton v l)
    (e : Fin k ≃ Fin l) (i j : Fin k) :
    terminalMeet (reindexSkeleton T e) i j = terminalMeet T (e i) (e j) :=
  addressMeet_reindex T e _ _

private theorem chartOutput_matrixSkeleton (hSame : SameOriginalTerminalStatement)
    {k l n : ℕ} {H : HistoryTree l} (e : Fin k ≃ Fin l)
    (B : AddressedAppend H) (C : InsertionChart H.vertices k n) (P : ChartsAppend e B C)
    (hg : MeetGenerated B.after.skeleton) :
    MatrixSkeleton (appendMatrix (reindexSkeleton H.skeleton e) C.port C.fresh)
      ⟨B.after.vertices,reindexSkeleton B.after.skeleton P.labels⟩ := by
  refine ⟨meetGenerated_reindex _ _ hg,fun i j => ?_⟩
  rw [terminalMeet_reindex]
  exact (hSame B.after.vertices B.arity B.after.skeleton B.after.original
    ⟨B.after.contraction⟩ (P.labels i) (P.labels j)).symm.trans (P.meets i j)

private theorem modelSecond_eq_actual (hSame : SameOriginalTerminalStatement)
    (hMarginal : OriginalMarginalStatement) (D : Trial) (hD : ScalarRowData D)
    (q : Level) (A : ConnectedAppends D 2) (hTag : TagAnchor A.base q 0)
    (u : A.FirstChoice) (hu : LegalMove D A.base u)
    (n : ℕ) (C : InsertionChart A.base.vertices 2 n)
    (P : ChartsAppend (Equiv.refl _) (u.apply A.first) C)
    (hgen : MeetGenerated (u.apply A.first).after.skeleton) :
    modelSecond D n q
        (appendMatrix (reindexSkeleton A.base.skeleton (Equiv.refl _)) C.port C.fresh) C.tested =
      withinMoveIntegral (D := D) (u.apply A.first).after (fun v =>
        let X := A.summand u v
        if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q
        then scalarSourceCumulant D X 0 1 else 0) := by
  let U := u.apply A.first
  have htU := hTag.keep A.firstGeometry u hu
  unfold modelSecond
  rw [matrixIntegral_eq D _ _ _ _ (by omega) (chartOutput_matrixSkeleton hSame _ _ _ P hgen)]
  apply chartIntegral_eq_within hSame P.labels (A.second u) (A.secondGeometry u)
  · intro b w hv
    have hn := branch_not_originalTag hSame (A.secondGeometry u) b w hv htU
    change (if atOriginalTag _ _ q ∧ atOriginalTag _ _ q then _ else _) = _
    apply ite_eq_right
    intro h
    exact hn h.2
  · intro m v J hv hc W
    let V := v.apply (A.second u)
    let X := A.summand u v
    let M := appendMatrix (reindexSkeleton U.after.skeleton P.labels) J.port J.fresh
    let orig := keepPair m (forkPair n)
    let a := keepPair m C.tested
    let b := J.tested
    let e := W.labels
    have htV := htU.keep (A.secondGeometry u) v hv
    have hOrig : (e orig.1,e orig.2) = (X.original 0,X.original 1) := by
      simp only [e,orig,keepPair,forkPair,W.old,P.old,Equiv.refl_apply,X,ConnectedAppends.summand,
        Function.comp_apply]
    have ha : (e a.1,e a.2) = X.first := by
      simp only [e,a,keepPair,W.old,P.first,P.second,X,ConnectedAppends.summand]
    have hb : (e b.1,e b.2) = X.second := Prod.ext W.first W.second
    have hAnchor : e orig.1 = V.keep.spin (U.keep.spin 0) := congrArg Prod.fst hOrig
    have hnum (ab : Fin (2+n+m) × Fin (2+n+m)) :
        atOriginalTag V.after (e ab.1,e ab.2) q ↔ NumericTag M q orig.1 ab := by
      rw [htV.tag_iff hSame]
      change (pairMeet V.after.original (e ab.1,e ab.2) = q ∧
        q ≤ pairMeet V.after.original (V.keep.spin (U.keep.spin 0),e ab.1)) ↔ _
      rw [← hAnchor]
      have hEval (i j : Fin (2+n+m)) : pairMeet V.after.original (e i,e j) = M i j :=
        W.meets i j
      simp only [NumericTag,hEval]
    have h1 : atOriginalTag X.history X.first q ↔ NumericTag M q orig.1 a := by
      rw [← ha]
      exact hnum a
    have h2 : atOriginalTag X.history X.second q ↔ NumericTag M q orig.1 b := by
      rw [← hb]
      exact hnum b
    change (if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q
      then scalarSourceCumulant D X 0 1 else 0) = modelTaggedIntegrand D m (q,C.tested) M b
    unfold modelTaggedIntegrand
    dsimp only
    rw [h1,h2,scalarSourceCumulant_eq_matrix hMarginal D hD X 0 1 (by omega) e M W.meets
      _ _ _ hOrig ha hb]

private theorem singleFork_tagAnchor {D : Trial} {q : Level} (A : singleForkAppendsChoice D q) :
    TagAnchor A.val.base q 0 := by
  let H := A.val.base
  obtain ⟨a,ha,hs,hOnly⟩ := singleFork_base_mark A
  obtain ⟨m,hm,hn,hr,hp⟩ := A.property.2.1
  have hv := hOnly m hm hr
  have hEq (n : HistoryMark H.vertices) (h : n ∈ H.marks) : n = m := by
    have hh := H.marksBelow n h
    change n.name < A.val.base.nextMark at hh
    rw [A.property.2.2] at hh
    exact H.marksNamed n h m hm (by omega)
  have hList : H.marks = [m] := by
    cases he : H.marks with
    | nil => rw [he] at hm; exact (List.not_mem_nil hm).elim
    | cons i is =>
      have hi := hEq i (he ▸ List.mem_cons_self)
      have hEmpty : is = [] := by
        by_contra h
        obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil is h
        have hj' := hEq j (he ▸ List.mem_cons_of_mem i hj)
        have nd := H.marksNodup
        rw [he,List.nodup_cons] at nd
        exact nd.1 (hi.symm ▸ hj' ▸ hj)
      simp [hi,hEmpty]
  exact ⟨a,m,[],ha,hs,hList,hv,hr,hn,hOnly⟩

private theorem singleFork_nativeMeets (hSame : SameOriginalTerminalStatement)
    {D : Trial} {q : Level} (A : singleForkAppendsChoice D q) :
    NativeMeets A.val.base.original (forkMatrix q) := by
  intro i j
  by_cases h : i = j
  · subst j
    exact (nativeMeet_self hSame A.val.base i).trans (by simp [forkMatrix])
  have hm : pairMeet A.val.base.original (0,1) = q := by
    obtain ⟨h,e⟩ := A.property.1
    rw [e]
    rfl
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · simpa [forkMatrix] using hm
  · simpa [forkMatrix,nativeMeet_comm hSame A.val.base 1 0] using hm
  · exact (h rfl).elim

private theorem singleFork_valid_path (p : List FieldStep)
    (h : fieldNodeDepth singleForkTree p ≠ none) :
    p = [] ∨ p = [.advance] ∨ p = [.advance,.left] ∨ p = [.advance,.right] ∨
      p = [.advance,.left,.advance] ∨ p = [.advance,.right,.advance] := by
  unfold singleForkTree at h
  rcases p with _|⟨u,p⟩
  · exact Or.inl rfl
  cases u <;> try simp [fieldNodeDepth] at h
  rcases p with _|⟨v,p⟩
  · exact Or.inr (Or.inl rfl)
  cases v <;> try simp [fieldNodeDepth] at h
  all_goals
    rcases p with _|⟨w,p⟩
    · simp
    cases w <;> try simp [fieldNodeDepth] at h
    rcases p with _|⟨a,p⟩
    · simp
    · simp [fieldNodeDepth] at h

private theorem singleFork_meetGenerated (hSame : SameOriginalTerminalStatement)
    {D : Trial} {q : Level} (A : singleForkAppendsChoice D q) :
    MeetGenerated A.val.base.skeleton := by
  let H := A.val.base
  let T := H.skeleton
  obtain ⟨anti,hOrig⟩ := A.property.1
  obtain ⟨m,hm,hn,hr,hM⟩ := A.property.2.1
  have hd : fieldNodeDepth H.original.tree [.advance] = some 1 := by
    change fieldNodeDepth A.val.base.original.tree _ = _
    rw [hOrig]
    rfl
  have hl : fieldNodeDepth H.original.tree [.advance,.left] = some 1 := by
    change fieldNodeDepth A.val.base.original.tree _ = _
    rw [hOrig]
    rfl
  have hR : fieldNodeDepth H.original.tree [.advance,.right] = some 1 := by
    change fieldNodeDepth A.val.base.original.tree _ = _
    rw [hOrig]
    rfl
  have hLeft : H.contraction.point [.advance,.left] = H.contraction.point [.advance] := by
    have h := H.contraction.edge [.advance] .left _ _ hd hl
    simpa using h
  have hRight : H.contraction.point [.advance,.right] = H.contraction.point [.advance] := by
    have h := H.contraction.edge [.advance] .right _ _ hd hR
    simpa using h
  have hTerm (i : Fin 2) : terminalNode H.original.tree (H.original.labels i) =
      if i = 0 then [.advance,.left,.advance] else [.advance,.right,.advance] := by
    change terminalNode A.val.base.original.tree (A.val.base.original.labels i) = _
    rw [hOrig]
    fin_cases i <;> rfl
  have hMarkAnc : onAncestry T m.vertex (T.terminal 0) := by
    have hpath : [.advance] <+: terminalNode H.original.tree (H.original.labels 0) := by
      rw [hTerm,ite_eq_left rfl]
      exact List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩
    have h := contracted_path_ancestor H hpath (Marked.fieldNodeDepth_terminalNode _ (H.original.labels 0))
    have hm' : H.contraction.point [.advance] = (m.vertex,T.level m.vertex) := hM
    simpa only [hm',H.contraction.terminals] using h
  have hLev : T.level m.vertex = q := by
    have h := (H.contraction.location _ _ hd).2
    change (H.contraction.point [.advance]).2 = A.val.base.original.level 1 at h
    rw [hM,hOrig] at h
    exact h
  have hmt (i j : Fin 2) : terminalMeet T i j = forkMatrix q i j :=
    (hSame H.vertices 2 T H.original ⟨H.contraction⟩ i j).symm.trans (singleFork_nativeMeets hSame A i j)
  intro a ha
  obtain ⟨p,j,hj,hpoint⟩ := H.contraction.onto a
  have hp : fieldNodeDepth singleForkTree p ≠ none := by
    have hh : fieldNodeDepth A.val.base.original.tree p = some j := hj
    rw [hOrig] at hh
    rw [show fieldNodeDepth singleForkTree p = some j from hh]
    exact Option.some_ne_none _
  have hAtMark (h : H.contraction.point p = H.contraction.point [.advance]) :
      ∃ i j, onAncestry T a (T.terminal i) ∧ terminalMeet T i j = T.level a := by
    have he : a = m.vertex := congrArg Prod.fst (hpoint.symm.trans (h.trans hM))
    exact ⟨0,1,he ▸ hMarkAnc, (hmt 0 1).trans (by simp [forkMatrix,he,hLev])⟩
  have hAtEnd (i : Fin 2) (h : p = terminalNode H.original.tree (H.original.labels i)) :
      ∃ i j, onAncestry T a (T.terminal i) ∧ terminalMeet T i j = T.level a := by
    have he : a = T.terminal i := congrArg Prod.fst (hpoint.symm.trans
      ((congrArg H.contraction.point h).trans (H.contraction.terminals i)))
    exact ⟨i,i,he ▸ ⟨0,Nat.zero_le _,rfl⟩, (hmt i i).trans (by simp [forkMatrix,he,T.ends i])⟩
  rcases singleFork_valid_path p hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (ha (congrArg Prod.fst (hpoint.symm.trans H.contraction.root))).elim
  · exact hAtMark rfl
  · exact hAtMark hLeft
  · exact hAtMark hRight
  · exact hAtEnd 0 (by rw [hTerm]; rfl)
  · exact hAtEnd 1 (by rw [hTerm]; rfl)

private theorem withinMoveIntegral_zero (D : Trial) {k : ℕ} (H : HistoryTree k) :
    withinMoveIntegral (D := D) H (fun _ => 0) = 0 := by
  simp [withinMoveIntegral,rankedSourceEvaluation]

private theorem modelFirst_eq_restricted (hSame : SameOriginalTerminalStatement)
    (hMarginal : OriginalMarginalStatement) (hObserved : ObservedAddressStatement)
    (D : Trial) (hD : ScalarRowData D)
    (q : Level) (A : singleForkAppendsChoice D q) :
    modelFirst D q = restrictedCumulantSum D A.val 0 1 q q := by
  let H := A.val.base
  let e : Fin 2 ≃ Fin 2 := Equiv.refl _
  have hg := singleFork_meetGenerated hSame A
  have ht := singleFork_tagAnchor A
  have hm : MatrixSkeleton (forkMatrix q) ⟨H.vertices,reindexSkeleton H.skeleton e⟩ := by
    refine ⟨meetGenerated_reindex _ _ hg,fun i j => ?_⟩
    rw [terminalMeet_reindex]
    exact (hSame H.vertices 2 H.skeleton H.original ⟨H.contraction⟩ i j).symm.trans
      (singleFork_nativeMeets hSame A i j)
  unfold modelFirst restrictedCumulantSum ConnectedAppends.integral
  rw [matrixIntegral_eq D _ _ _ _ (by decide) hm]
  apply chartIntegral_eq_within hSame e A.val.first A.val.firstGeometry
  · intro b w hu
    let u : A.val.FirstChoice := .branch b w
    let U := u.apply A.val.first
    have htU := ht.keep A.val.firstGeometry u hu
    have hnot := branch_not_originalTag hSame A.val.firstGeometry b w hu ht
    calc
      _ = withinMoveIntegral (D := D) U.after (fun _ => 0) := by
        apply withinMoveIntegral_congr_legal
        intro v hv
        let V := v.apply (A.val.second u)
        have htV := htU.keep (A.val.secondGeometry u) v hv
        have htKeep := htU.kept_pair hSame V htV (U.first,U.second)
        apply ite_eq_right
        intro h
        exact hnot (htKeep.mp h.1)
      _ = 0 := withinMoveIntegral_zero D U.after
  · intro n u C hu hC P
    exact (modelSecond_eq_actual hSame hMarginal D hD q A.val ht u hu n C P
      (chartMove_meetGenerated hSame hObserved D hD A.val.firstGeometry hg u hu hC)).symm

end TaggedScalarModel

end SKUpper

public theorem SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.main : SKUpper.SourceRealizationStatement → SKUpper.CompensatedSourcePrunedRecordLawStatement → SKUpper.RetainedStemContinuationStatement → SKUpper.PhysicalSourceEndpointStatement → SKUpper.VarianceMapTransportStatement → SKUpper.SingleForkTwiceTaggedPhysicalFactorStatement := by
  intro hReal hRecord _hRetained _hEndpoint hClock D K tag htag hD
  have hFactor (q : Level) (hq : prescribedOriginal D q) (h : Nonempty (singleForkAppendsChoice D q)) :=
    SKUpper.taggedPrefix_factor hRecord hClock D K tag htag hD q hq (Classical.choice h)
  refine ⟨hFactor,?_⟩
  have hClockData : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := hClock D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h
    | middle => exact h
  have hScalar := SKUpper.scalarRowData_of_clock D hClockData.1 hClockData.2
  have hSame := hRecord.2.1
  have hMarginal := hRecord.2.2.2.1
  have hObserved := hRecord.2.2.2.2.2
  refine SKUpper.taggedPrefix_measurable_of_restricted D hFactor (SKUpper.modelFirst D)
    (SKUpper.measurable_modelFirst hMarginal D hScalar).aestronglyMeasurable (fun q _ => ?_)
  have h := SKUpper.singleForkAppends_nonempty_of_realization hReal D K tag hD q
  rw [dite_eq_left h]
  exact SKUpper.modelFirst_eq_restricted hSame hMarginal hObserved D hScalar q (Classical.choice h)
