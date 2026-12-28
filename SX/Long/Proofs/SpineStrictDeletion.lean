module
public import SX.Long.Statements.SpineRoutes

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.CompactShape
open SKSharp.Heat.MarkedNames SKSharp.UpperFlank SKSharp.Path Thermal Scalar
open Paper FRSB Cavity SKRow.Schedule

set_option maxHeartbeats 1000000

private lemma sd_stamp_eq_iff {i j : Fin 6} :
    SKSharp.Long.Spine.stamp i = SKSharp.Long.Spine.stamp j ↔ i = j := by
  constructor
  · intro h
    have h1 : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have h2 : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  · rintro rfl
    rfl

private lemma sd_stamp_ne_zero (j : Fin 6) : SKSharp.Long.Spine.stamp j ≠ 0 := by
  intro h
  have h' : ((j.val : ℝ) + 1) / 8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) < ((j.val : ℝ) + 1) / 8 := by positivity
  linarith

private lemma sd_stamp_ne_one (j : Fin 6) : SKSharp.Long.Spine.stamp j ≠ 1 := by
  intro h
  have h' : ((j.val : ℝ) + 1) / 8 = 1 := congrArg Subtype.val h
  have hj : (j.val : ℝ) < 6 := by exact_mod_cast j.isLt
  linarith

private lemma sd_s10 : SKSharp.Long.Spine.stamp 1 ≠ SKSharp.Long.Spine.stamp 0 :=
  fun e => absurd (sd_stamp_eq_iff.mp e) (by decide)

private lemma sd_s01 : SKSharp.Long.Spine.stamp 0 ≠ SKSharp.Long.Spine.stamp 1 :=
  fun e => absurd (sd_stamp_eq_iff.mp e) (by decide)

private lemma sd_place0 (q t : Level) :
    SKSharp.Long.Spine.place q t (SKSharp.Long.Spine.stamp 0) = q := by
  simp [SKSharp.Long.Spine.place]

private lemma sd_place1 (q t : Level) :
    SKSharp.Long.Spine.place q t (SKSharp.Long.Spine.stamp 1) = t := by
  simp [SKSharp.Long.Spine.place, sd_s10]

private lemma sd_placeZero (q t : Level) : SKSharp.Long.Spine.place q t 0 = 0 := by
  simp [SKSharp.Long.Spine.place, (sd_stamp_ne_zero 0).symm, (sd_stamp_ne_zero 1).symm]

private lemma sd_placeOne (q t : Level) : SKSharp.Long.Spine.place q t 1 = 1 := by
  simp [SKSharp.Long.Spine.place, (sd_stamp_ne_one 0).symm, (sd_stamp_ne_one 1).symm]

private lemma sd_initial_eq : SKSharp.Long.Spine.initial =
    .fork (SKSharp.Long.Spine.stamp 0)
      (.cons (CompactTree.twig (.inl (some 0, false)))
        (.cons (CompactTree.twig (.inl (some 0, true)))
          (.cons (scalarPairTree (.inl SKSharp.Long.Spine.left) (.inl SKSharp.Long.Spine.right)
            (SKSharp.Long.Spine.stamp 1)) .nil))) := rfl

private lemma sd_initial_forkNodes (x : ClockLevel) (hx : x ∈ (SKSharp.Long.Spine.initial).forkNodes) :
    x = SKSharp.Long.Spine.stamp 0 ∨ x = SKSharp.Long.Spine.stamp 1 := by
  rw [sd_initial_eq] at hx
  simpa [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig,
    scalarPairTree] using hx

private lemma sd_s0_mem : SKSharp.Long.Spine.stamp 0 ∈ (SKSharp.Long.Spine.initial).forkNodes := by
  rw [sd_initial_eq]
  simp [CompactTree.forkNodes]

private lemma sd_s1_mem : SKSharp.Long.Spine.stamp 1 ∈ (SKSharp.Long.Spine.initial).forkNodes := by
  rw [sd_initial_eq]
  simp [CompactTree.forkNodes, CompactTree.forestForkNodes, CompactTree.twig, scalarPairTree]

private lemma sd_unused :
    Unused (0 : ClockLevel) SKSharp.Long.Spine.initial SKSharp.Long.Spine.insertions := by
  refine ⟨by simp [SKSharp.Long.Spine.insertions, sd_stamp_eq_iff], fun x hx => ?_⟩
  simp only [SKSharp.Long.Spine.insertions, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    refine ⟨sd_stamp_ne_zero _, fun hf => ?_⟩ <;>
    rcases sd_initial_forkNodes _ hf with h | h <;>
    exact absurd (sd_stamp_eq_iff.mp h) (by decide)

private lemma sd_top_free : (1 : ClockLevel) ∉ SKSharp.Long.Spine.insertions.map Prod.snd := by
  intro h
  simp only [SKSharp.Long.Spine.insertions, List.map_cons, List.map_nil, List.mem_cons,
    List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h <;> exact sd_stamp_ne_one _ h.symm

private noncomputable def sdNames : Multiset SKSharp.Long.Spine.N :=
  (↑(SKSharp.Long.Spine.insertions.map Prod.fst) : Multiset SKSharp.Long.Spine.N) +
    SKSharp.Long.Spine.initial.labels

private lemma sd_names_eq : sdNames =
    (↑[mark 0 false, mark 0 true, mark 1 false, mark 1 true,
      .inl (some 0, false), .inl (some 0, true), .inl SKSharp.Long.Spine.left,
      .inl SKSharp.Long.Spine.right] : Multiset SKSharp.Long.Spine.N) := by
  rw [sdNames, sd_initial_eq]
  rfl

private lemma sd_names_nodup : sdNames.Nodup := by
  rw [sd_names_eq, Multiset.coe_nodup]
  simp [mark, SKSharp.Long.Spine.left, SKSharp.Long.Spine.right]

private lemma sd_left_mem : (.inl SKSharp.Long.Spine.left : SKSharp.Long.Spine.N) ∈ sdNames := by
  rw [sd_names_eq]
  simp

private lemma sd_mark_mem (i : Fin 2) (e : Bool) : (mark i.val e : SKSharp.Long.Spine.N) ∈ sdNames := by
  rw [sd_names_eq]
  fin_cases i <;> cases e <;> simp

private def keepOld (x : SKSharp.Long.Spine.N) : Prop :=
  x ≠ Sum.inl (some (0 : Fin 1), false) ∧ x ≠ Sum.inl (some (0 : Fin 1), true)

private lemma keepOld_left : keepOld (.inl SKSharp.Long.Spine.left) := by
  simp [keepOld, SKSharp.Long.Spine.left]

private lemma keepOld_right : keepOld (.inl SKSharp.Long.Spine.right) := by
  simp [keepOld, SKSharp.Long.Spine.right]

private lemma keepOld_mark (i : ℕ) (e : Bool) : keepOld (mark i e) := by
  simp [keepOld, mark]

private lemma sd_initial_trim : SKSharp.Long.Spine.initial.trimKeep keepOld =
    some (scalarPairTree (.inl SKSharp.Long.Spine.left) (.inl SKSharp.Long.Spine.right)
      (SKSharp.Long.Spine.stamp 1)) := by
  rw [sd_initial_eq]
  simp [CompactTree.trimKeep, CompactForest.trimKeep, CompactTree.twig, scalarPairTree,
    keepOld, SKSharp.Long.Spine.left, SKSharp.Long.Spine.right]

private instance sdFreeFinite (d : SKSharp.Long.Row) : IsFiniteMeasure (freeMeasure d.D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s

private instance sdWFinite (d : SKSharp.Long.Row) :
    IsFiniteMeasure (CompactWeights.ofFree d.D.s (freeMeasure d.D)).free :=
  inferInstanceAs (IsFiniteMeasure (freeMeasure d.D))

private lemma sd_atomless (d : SKSharp.Long.Row) (p : Level) : freeMeasure d.D {p} = 0 :=
  SKSharp.actualFree_atomless d.geo.clock d.geo.mass p

private lemma sd_mass (d : SKSharp.Long.Row) : d.D.s + (freeMeasure d.D).real univ = 1 := by
  rw [measureReal_def, show freeMeasure d.D univ = ENNReal.ofReal (1 - d.D.s) from
    parisiFreeMeasure_univ d.D.profile.val d.D.s,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (d.D.floorRange.2.trans (by norm_num)))]
  ring

private lemma sd_ccpc_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (σ τ : Configuration D.N) :
    |centeredPairClipAt D H q σ τ| ≤ 2 * H := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hMean : |clipMeanAt D H q| ≤ H := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact pairClipAt_abs_le D hH q z)).trans_eq (by rw [probReal_univ, mul_one])
  unfold centeredPairClipAt
  exact (abs_sub _ _).trans ((add_le_add (clip_abs_bound hH) hMean).trans_eq (by ring))

noncomputable section

private def sdW (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) : ℝ :=
  nativePairRead d.D d.ht.1 z.2 (fun s => centeredPairClipAt d.D d.H z.2 s.1 s.2)
    (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω) *
    (if b then anchorPredictor d.D d.ht.1 z.1 ω else 1)

private lemma sd_nativePairRead_bd (D : Trial) (hρ : 0 < D.ρ) (q : Level) (F : PairSpin D → ℝ)
    {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) (x : AnisotropicObservationState D.N) :
    ‖nativePairRead D hρ q F x‖ ≤ C := by
  unfold nativePairRead
  let _ : IsMarkovKernel (nativeTerminal D hρ q) := inferInstance
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (nativeTerminal D hρ q ×ₖ nativeTerminal D hρ q) x) (.of_forall hF)

private lemma sdW_meas (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList) :
    Measurable (sdW d b z) := by
  unfold sdW
  refine Measurable.mul ?_ ?_
  · exact (nativePairRead_measurable d.D d.ht.1 z.2 _).comp
      (measurable_anisotropicNativeObservation _ _ _)
  · by_cases hb : b = true
    · simp only [hb, ite_true]
      exact anchorPredictor_measurable d.D d.ht.1 z.1
    · simp only [hb]
      exact measurable_const

private lemma sdW_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (ω : AnisotropicDisorderBrownianSample d.D.N) :
    ‖sdW d b z ω‖ ≤ 2 * d.H * 2 := by
  unfold sdW
  rw [norm_mul]
  have h1 : ‖nativePairRead d.D d.ht.1 z.2 (fun s => centeredPairClipAt d.D d.H z.2 s.1 s.2)
      (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω)‖ ≤ 2 * d.H :=
    sd_nativePairRead_bd d.D d.ht.1 z.2 _ (fun s => by
      rw [Real.norm_eq_abs]
      exact sd_ccpc_bound d.D hH z.2 s.1 s.2) _
  have h2 : ‖(if b then anchorPredictor d.D d.ht.1 z.1 ω else 1)‖ ≤ 2 := by
    split_ifs
    · exact anchorPredictor_bound d.D d.ht.1 z.1 ω
    · norm_num
  exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)

private lemma sd_prefix_eq (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (T : SKSharp.Long.Spine.Tree) :
    SKSharp.Long.Spine.prefixPayoff d b z True T = clippedAnchorNamed (trialCompleted d.D d.ht.1)
      d.D.profile.val d.D.s (.inl SKSharp.Long.Spine.left) T SKSharp.Long.Spine.pairOnly
      (mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly T) (sdW d b z) := by
  simp only [SKSharp.Long.Spine.prefixPayoff, ↓reduceIte]
  congr 1
  funext x
  simp [mixedProjectedTest]

private lemma sd_prefix_cont (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (P : CompactShape SKSharp.Long.Spine.N) :
    Continuous (fun q : clocks P =>
      SKSharp.Long.Spine.prefixPayoff d b z True (CompactShape.realize P q)) := by
  simp only [sd_prefix_eq]
  exact clippedAnchorNamed_cont (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
    (.inl SKSharp.Long.Spine.left) P SKSharp.Long.Spine.pairOnly
    (fun q => mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly
      (CompactShape.realize P q))
    (fun a => mixedProjectedTest_cont d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly P a)
    (sdW d b z) (sdW_meas d b z) (fun ω => sdW_bound d hH b z ω)

private lemma sd_prefix_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) :
    ∃ C : ℝ, ∀ T : SKSharp.Long.Spine.Tree,
      ‖SKSharp.Long.Spine.prefixPayoff d b z True T‖ ≤ C := by
  exact ⟨_, fun T => by
    rw [sd_prefix_eq]
    have hG : ∀ a, ‖mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly T a‖ ≤ 2 :=
      fun a => (mixedProjectedTest_bound d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly
        zero_le_one (fun _ => by simp) T a).trans (by norm_num)
    exact clippedAnchorNamed_bound (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (.inl SKSharp.Long.Spine.left) T SKSharp.Long.Spine.pairOnly
      _ _ (by norm_num) (by linarith) hG (fun ω => sdW_bound d hH b z ω)⟩

private def Hfun (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (T : SKSharp.Long.Spine.Tree) : ℝ :=
  SKSharp.Long.Spine.coef d b * projectedScalarFactor d.D SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right 0 1 T * SKSharp.Long.Spine.prefixPayoff d b z True T

private lemma Hfun_cont (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (P : CompactShape SKSharp.Long.Spine.N) :
    Continuous (fun q : clocks P => Hfun d b z (CompactShape.realize P q)) := by
  unfold Hfun
  exact (continuous_const.mul (projectedScalarFactor_cont d.D d.hc SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right 0 1 P)).mul (sd_prefix_cont d hH b z P)

private lemma Hfun_tree_meas (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) :
    TreeTestMeasurable (fun _ : Unit => Hfun d b z) := fun P => by
  let _ := clockBorel P
  exact (Hfun_cont d hH b z P).measurable.comp measurable_snd

private lemma Hfun_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SKSharp.Long.Spine.Tree, ‖Hfun d b z V‖ ≤ C := by
  obtain ⟨Cp, hCp⟩ := sd_prefix_bound d hH b z
  have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans (hCp SKSharp.Long.Spine.initial)
  refine ⟨‖SKSharp.Long.Spine.coef d b‖ * 6 * Cp,
    mul_nonneg (mul_nonneg (norm_nonneg _) (by norm_num)) hCp0, fun V => ?_⟩
  unfold Hfun
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (projectedScalarFactor_bound d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 V)
    (norm_nonneg _)) (hCp V) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by norm_num))

private lemma Hfun_stable (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList) :
    Rearranged.Stable (Hfun d b z) := by
  intro T U e
  unfold Hfun
  rw [projectedScalarFactor_stable d.D d.hc SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 e,
    sd_prefix_eq, sd_prefix_eq]
  by_cases hN : T.labels.Nodup
  · have he : mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly T =
        mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly U := by
      funext a
      simp only [mixedProjectedTest, markedFluctuation, e.share, e.level _ _ hN]
    rw [he, clippedAnchorNamed_stable _ _ _ _ e]
  · have hU : ¬U.labels.Nodup := e.labels ▸ hN
    simp only [clippedAnchorNamed, ite_eq_right hN, ite_eq_right hU]

private lemma Hfun_trim (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (V J : SKSharp.Long.Spine.Tree) (hV : V.orderedForks) (hn : V.labels.Nodup)
    (ha : (.inl SKSharp.Long.Spine.left : SKSharp.Long.Spine.N) ∈ V.labels)
    (hm : ∀ e, (mark 0 e : SKSharp.Long.Spine.N) ∈ V.labels)
    (hJ : V.trimKeep keepOld = some J) :
    Hfun d b z V = Hfun d b z J := by
  have ho := forward 0 V (Deletion.from_strict hV)
  have hJo := V.trimKeep_forward keepOld 0 ho hJ
  have hFacts := CompactTree.trimKeep_facts keepOld 0 V hV J hJ
  have hJn : J.labels.Nodup := hFacts.labels.symm ▸ hn.filter keepOld
  have hJa : (.inl SKSharp.Long.Spine.left : SKSharp.Long.Spine.N) ∈ J.labels :=
    hFacts.labels.symm ▸ Multiset.mem_filter.mpr ⟨ha, keepOld_left⟩
  have hGeo := V.trim_pair_geometry keepOld J hV (keepOld_mark 0 false) (keepOld_mark 0 true)
    (by convert Multiset.count_eq_one_of_mem hn (hm false))
    (by convert Multiset.count_eq_one_of_mem hn (hm true)) hJ
  have he : mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly V =
      mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly J := by
    funext a
    simp only [mixedProjectedTest, markedFluctuation, hGeo.1, hGeo.2]
  have hM : ∀ x ∈ SKSharp.Long.Spine.pairOnly, keepOld x := by
    intro x hx
    simp only [SKSharp.Long.Spine.pairOnly, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact keepOld_mark 0 false
    · exact keepOld_mark 0 true
  unfold Hfun
  rw [projectedScalarFactor_trim d.D d.hc SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1
      keepOld keepOld_left keepOld_right (keepOld_mark 0) (keepOld_mark 1) V J hV hJ,
    sd_prefix_eq, sd_prefix_eq, he,
    clippedAnchorNamed_eq _ _ _ _ V ho _ _ _ hn ha, clippedAnchorNamed_eq _ _ _ _ J hJo _ _ _ hJn hJa,
    V.anchoredNamed_onTrim (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (.inl SKSharp.Long.Spine.left) J ho hn ha SKSharp.Long.Spine.pairOnly _ _ keepOld keepOld_left hM hJ]

private def gOld : List (ClockGate SKSharp.Long.Spine.N) := [(mark 0 false, mark 0 true, true)]
private def gCur : List (ClockGate SKSharp.Long.Spine.N) := [(mark 1 false, mark 1 true, true)]

private def Gf (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList) (q t : ClockLevel)
    (V : SKSharp.Long.Spine.Tree) : ℝ :=
  if V.labels.Nodup then
    clockGateProduct (hardClockGate q) gOld V * clockGateProduct (hardClockGate t) gCur V *
      Hfun d b z V
  else 0

private lemma Gf_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (q t : ClockLevel) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V, ‖Gf d b z q t V‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := Hfun_bound d hH b z
  refine ⟨C, hC, fun V => ?_⟩
  unfold Gf
  split_ifs
  · rw [norm_mul, norm_mul]
    have h0 := norm_clockGateProduct_le_one (hardClockGate_range q) gOld V
    have h1 := norm_clockGateProduct_le_one (hardClockGate_range t) gCur V
    calc _ ≤ 1 * 1 * C :=
          mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) zero_le_one) (hb V) (norm_nonneg _)
            (by norm_num)
      _ = C := by ring
  · simpa using hC

private lemma Gf_meas (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (q t : ClockLevel) :
    TreeTestMeasurable (fun _ : Unit => Gf d b z q t) := by
  intro P
  have h0 : Measurable (fun p : Unit × clocks P =>
      clockGateProduct (hardClockGate q) gOld (CompactShape.realize P p.2)) :=
    (measurable_clockGateProduct (measurable_hardClockGate q) gOld P).comp measurable_snd
  have h1 : Measurable (fun p : Unit × clocks P =>
      clockGateProduct (hardClockGate t) gCur (CompactShape.realize P p.2)) :=
    (measurable_clockGateProduct (measurable_hardClockGate t) gCur P).comp measurable_snd
  have h2 := Hfun_tree_meas d hH b z P
  simp only [Gf, labels_realize]
  exact Measurable.ite (MeasurableSet.const _) ((h0.mul h1).mul h2) measurable_const

private lemma Gf_ready (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (q t : ClockLevel) : Deletion.Ready (Gf d b z q t) := by
  refine ⟨?_, Gf_meas d hH b z q t, ?_⟩
  · intro T U e
    unfold Gf
    rw [← e.labels]
    split_ifs with hn
    · rw [clockGateProduct_rearranged e hn q gOld, clockGateProduct_rearranged e hn t gCur,
        Hfun_stable d b z e]
    · rfl
  · intro _
    obtain ⟨C, hC, hb⟩ := Gf_bound d hH b z q t
    exact ⟨C, hC, fun V _ => hb V⟩

private lemma sd_run_zero (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (σ : Times)
    (h01 : σ (SKSharp.Long.Spine.stamp 0) < σ (SKSharp.Long.Spine.stamp 1))
    (h1 : σ (SKSharp.Long.Spine.stamp 1) < 1) :
    (SKSharp.Long.Spine.initial.retimeClocks σ).run (.ofFree d.D.s (freeMeasure d.D)) 0
      (SKSharp.Long.Spine.insertions.map Prod.fst)
      (Gf d b z (σ (SKSharp.Long.Spine.stamp 0)) (σ (SKSharp.Long.Spine.stamp 1))) = 0 := by
  let w := CompactWeights.ofFree d.D.s (freeMeasure d.D)
  let q := σ (SKSharp.Long.Spine.stamp 0)
  let t := σ (SKSharp.Long.Spine.stamp 1)
  let xs := SKSharp.Long.Spine.insertions.map Prod.fst
  let T0 := SKSharp.Long.Spine.initial.retimeClocks σ
  let U0 := (scalarPairTree (.inl SKSharp.Long.Spine.left) (.inl SKSharp.Long.Spine.right)
    (SKSharp.Long.Spine.stamp 1) : SKSharp.Long.Spine.Tree).retimeClocks σ
  have hν : ∀ p, freeMeasure d.D {p} = 0 := sd_atomless d
  have hT : T0.orderedForks := by
    simp only [T0]
    rw [sd_initial_eq]
    simp [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.twig, scalarPairTree,
      CompactTree.orderedForks, CompactTree.orderedForest]
    exact h01
  have hTrim : T0.trimKeep keepOld = some U0 := by
    simp only [T0, U0]
    rw [CompactTree.retime_trim, sd_initial_trim]
    rfl
  have hqU : q ∉ U0.forkNodes := by
    simp [U0, q, scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
      CompactTree.twig, CompactTree.forkNodes, CompactTree.forestForkNodes]
    exact ne_of_lt h01
  have hq1 : q < 1 := lt_trans h01 h1
  have hk : ∀ x ∈ xs, keepOld x := by
    intro x hx
    simp only [xs, SKSharp.Long.Spine.insertions, List.map_cons, List.map_nil, List.mem_cons,
      List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact keepOld_mark _ _
  have hProj : T0.run w 0 xs (Gf d b z q t) =
      T0.run w 0 xs (fun V => Gf d b z q t ((V.trimKeep keepOld).getD U0)) := by
    apply Sites.run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T0 hT
    intro V hV _ hVl
    have hL : V.labels = sdNames := by
      rw [hVl]
      simp only [T0, CompactTree.retime_labels, sdNames, xs]
    have hVn : V.labels.Nodup := hL ▸ sd_names_nodup
    obtain ⟨J, hJ⟩ := Sites.keep_member keepOld (.inl SKSharp.Long.Spine.left) keepOld_left V
      (hL ▸ sd_left_mem)
    rw [hJ, Option.getD_some]
    have hJn : J.labels.Nodup :=
      (CompactTree.trimKeep_facts keepOld 0 V hV J hJ).labels.symm ▸ hVn.filter _
    have hmem (i : Fin 2) (e : Bool) : (mark i.val e : SKSharp.Long.Spine.N) ∈ V.labels :=
      hL ▸ sd_mark_mem i e
    have hg0 : clockGateProduct (hardClockGate q) gOld V = clockGateProduct (hardClockGate q) gOld J := by
      apply clockGateProduct_trim hV hVn keepOld hJ q gOld
      intro g hg
      simp only [gOld, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨hmem 0 false, hmem 0 true⟩, keepOld_mark _ _, keepOld_mark _ _⟩
    have hg1 : clockGateProduct (hardClockGate t) gCur V = clockGateProduct (hardClockGate t) gCur J := by
      apply clockGateProduct_trim hV hVn keepOld hJ t gCur
      intro g hg
      simp only [gCur, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨hmem 1 false, hmem 1 true⟩, keepOld_mark _ _, keepOld_mark _ _⟩
    have hH' := Hfun_trim d b z V J hV hVn (hL ▸ sd_left_mem) (fun e => hmem 0 e) hJ
    unfold Gf
    rw [ite_eq_left hVn, ite_eq_left hJn, hg0, hg1, hH']
  rw [hProj, Deletion.run_trimKeep (sd_mass d) hν (Deletion.from_strict hT) hTrim hk
    (Gf_ready d hH b z q t) U0]
  have hUo : U0.orderedForks := (CompactTree.trimKeep_facts keepOld 0 T0 hT U0 hTrim).ordered
  have hZero : U0.run w 0 xs (Gf d b z q t) = U0.run w 0 xs (fun _ => 0) := by
    apply CompactTree.run_congr_support w {q} (hν q) 0 xs U0 hUo
    intro V hv
    have hN : q ∉ V.forkNodes := by
      intro hqV
      have hqW := (CompactTree.mem_windowForks {q} q V).mpr ⟨mem_singleton q, hqV⟩
      rw [hv.2.1] at hqW
      exact hqU ((CompactTree.mem_windowForks {q} q U0).mp hqW).2
    have he := V.sharedLevel_ne_noClock q hq1 (mark 0 false) (mark 0 true) hN
    have hG : clockGateProduct (hardClockGate q) gOld V = 0 := by
      simp [clockGateProduct, gOld, clockGateFactor, hardClockGate, he]
    unfold Gf
    rw [hG]
    simp
  rw [hZero]
  simpa only [zero_mul] using Sites.run_mul w 0 xs U0 0 (fun _ => 1)

private lemma sd_gate_select (r : SKSharp.Long.Spine.Rte) :
    clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 0)) gOld r.tree *
      clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) gCur r.tree =
      (if SKSharp.Long.Spine.old r ∧ SKSharp.Long.Spine.live r then 1 else 0) := by
  simp only [SKSharp.Long.Spine.old, SKSharp.Long.Spine.split, SKSharp.Long.Spine.live,
    clockGateProduct, gOld, gCur, mixedSplitGates, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, clockGateFactor, hardClockGate]
  by_cases hA : r.tree.shareLeaf (mark 0 false) (mark 0 true) <;>
  by_cases hB : r.tree.sharedLevel (mark 0 false) (mark 0 true) = SKSharp.Long.Spine.stamp 0 <;>
  by_cases hC : r.tree.shareLeaf (mark 1 false) (mark 1 true) <;>
  by_cases hE : r.tree.sharedLevel (mark 1 false) (mark 1 true) = SKSharp.Long.Spine.stamp 1 <;>
  simp [hA, hB, hC, hE, sd_s01]

private lemma sd_filter_sum {α : Type} (xs : List α) (p : α → Bool)
    (f g : α → ℝ) (h : ∀ x ∈ xs, (if p x then f x else 0) = g x) :
    ((xs.filter p).map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    by_cases hp : p x
    · simp only [List.filter_cons, hp, ite_true, List.map_cons, List.sum_cons] at hx ⊢
      rw [hx, ih']
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons] at hx ⊢
      rw [← hx, ih', zero_add]

public theorem SpineStrictDeletion : SKSharp.Long.Spine.StrictDeletionStatement := by
  intro _ d hd b z _ t hzt ht
  have hH : 0 ≤ d.H := hd.pos.1.le
  let σ := SKSharp.Long.Spine.place z.2 t
  let ν := freeMeasure d.D
  let w := CompactWeights.ofFree d.D.s ν
  have hν : ∀ p, ν {p} = 0 := sd_atomless d
  have hσ0 : σ (SKSharp.Long.Spine.stamp 0) = z.2 := sd_place0 z.2 t
  have hσ1 : σ (SKSharp.Long.Spine.stamp 1) = t := sd_place1 z.2 t
  have hσz : σ 0 = 0 := sd_placeZero z.2 t
  have hTop : σ 1 = 1 := sd_placeOne z.2 t
  let G := Gf d b z (σ (SKSharp.Long.Spine.stamp 0)) (σ (SKSharp.Long.Spine.stamp 1))
  obtain ⟨C, hC, hCb⟩ := Gf_bound d hH b z (σ (SKSharp.Long.Spine.stamp 0))
    (σ (SKSharp.Long.Spine.stamp 1))

  have hRun := sd_run_zero d hH b z σ (by rw [hσ0, hσ1]; exact hzt) (by rw [hσ1]; exact ht)
  have hPanels := run_panels (CompactWeights.ofFree_bounded d.D.s ν)
    (CompactWeights.ofFree_left_measurable d.D.s ν) (CompactWeights.ofFree_right_measurable d.D.s ν)
    (Gf_meas d hH b z (σ (SKSharp.Long.Spine.stamp 0)) (σ (SKSharp.Long.Spine.stamp 1))) hC hCb
    sd_unused σ
  rw [hσz, hRun] at hPanels

  let c (r : SKSharp.Long.Spine.Rte) : ℝ :=
    clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 0)) gOld r.tree *
      clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) gCur r.tree
  have hRoute (r : SKSharp.Long.Spine.Rte)
      (hr : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) :
      integrateSlots w.free (r.panel w G) r.freeSlots σ =
        c r * integrateSlots ν (fun τ => SKSharp.Long.Spine.scalar d b r τ *
          SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks τ)) r.freeSlots σ := by
    have hUnique0 : ∀ q ∈ insert 1 SKSharp.Long.Spine.initial.forkNodes,
        q ≠ SKSharp.Long.Spine.stamp 0 → σ q ≠ σ (SKSharp.Long.Spine.stamp 0) := by
      intro q hq hne
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [hTop, hσ0]
        exact (lt_trans hzt ht).ne'
      · rcases sd_initial_forkNodes q hq with rfl | rfl
        · exact absurd rfl hne
        · rw [hσ1, hσ0]
          exact hzt.ne'
    have hUnique1 : ∀ q ∈ insert 1 SKSharp.Long.Spine.initial.forkNodes,
        q ≠ SKSharp.Long.Spine.stamp 1 → σ q ≠ σ (SKSharp.Long.Spine.stamp 1) := by
      intro q hq hne
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [hTop, hσ1]
        exact ht.ne'
      · rcases sd_initial_forkNodes q hq with rfl | rfl
        · rw [hσ1, hσ0]
          exact hzt.ne
        · exact absurd rfl hne
    have hA := Route.slotGate_agrees_ae hν hr σ hTop (SKSharp.Long.Spine.stamp 0) sd_unused
      sd_s0_mem sd_top_free hUnique0 gOld
    have hB := Route.slotGate_agrees_ae hν hr σ hTop (SKSharp.Long.Spine.stamp 1) sd_unused
      sd_s1_mem sd_top_free hUnique1 gCur
    have hn : r.tree.labels.Nodup := by
      rw [route_names hr]
      exact sd_names_nodup
    have hS : SlotsAE ν (fun τ => r.panel w G τ = c r * r.panel w (Hfun d b z) τ) r.freeSlots σ := by
      refine SlotsAE.mono r.freeSlots σ (SlotsAE.and r.freeSlots σ hA hB) ?_
      intro τ hτ
      simp only [Route.panel, G, Gf, CompactTree.retime_labels, ite_eq_left hn, hτ.1, hτ.2, c]
      ring
    have hI : integrateSlots ν (fun τ => SKSharp.Long.Spine.scalar d b r τ *
          SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks τ)) r.freeSlots σ =
        integrateSlots ν (r.panel w (Hfun d b z)) r.freeSlots σ := by
      congr 1
      funext τ
      simp only [SKSharp.Long.Spine.scalar, Hfun, Route.panel]
      ring
    rw [hI]
    change integrateSlots ν (r.panel w G) r.freeSlots σ = _
    rw [SlotsAE.integrateSlots_congr r.freeSlots σ hS,
      integrateSlots_factor _ _ _ _ (fun _ _ _ _ => rfl)]

  simp only [SKSharp.Long.Spine.deletedSum]
  refine Eq.trans ?_ hPanels.symm
  unfold SKSharp.Long.Spine.panels
  apply sd_filter_sum
  intro r hr
  change _ = integrateSlots w.free (r.panel w G) r.freeSlots σ
  rw [hRoute r hr]
  change _ = (clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 0)) gOld r.tree *
      clockGateProduct (hardClockGate (SKSharp.Long.Spine.stamp 1)) gCur r.tree) * _
  rw [sd_gate_select r]
  by_cases hl : SKSharp.Long.Spine.live r <;> by_cases ho : SKSharp.Long.Spine.old r <;>
    simp [hl, ho, σ, ν]

end

end SKSharp.Long.Proofs
