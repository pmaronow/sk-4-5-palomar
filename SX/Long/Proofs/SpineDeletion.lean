module
public import SX.Long.Statements.SpineRoutes

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.CompactShape
open SKSharp.Heat.MarkedNames SKSharp.UpperFlank SKSharp.Path Thermal Scalar
open Paper FRSB Cavity SKRow.Schedule

set_option maxHeartbeats 1000000

private lemma stamp_eq_iff {i j : Fin 6} :
    SKSharp.Long.Spine.stamp i = SKSharp.Long.Spine.stamp j ↔ i = j := by
  constructor
  · intro h
    have h1 : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have h2 : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  · rintro rfl
    rfl

private lemma stamp_ne_zero (j : Fin 6) : SKSharp.Long.Spine.stamp j ≠ 0 := by
  intro h
  have h' : ((j.val : ℝ) + 1) / 8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) < ((j.val : ℝ) + 1) / 8 := by positivity
  linarith

private lemma stamp1_ne0 : SKSharp.Long.Spine.stamp 1 ≠ SKSharp.Long.Spine.stamp 0 :=
  fun e => absurd (stamp_eq_iff.mp e) (by decide)

private lemma place_stamp1 (q t : Level) :
    SKSharp.Long.Spine.place q t (SKSharp.Long.Spine.stamp 1) = t := by
  simp [SKSharp.Long.Spine.place, stamp1_ne0]

private lemma place_eq_update (q t : Level) :
    SKSharp.Long.Spine.place q t =
      Function.update (SKSharp.Long.Spine.place q q) (SKSharp.Long.Spine.stamp 1) t := by
  funext x
  by_cases hx : x = SKSharp.Long.Spine.stamp 1
  · subst hx
    simp [place_stamp1]
  · rw [Function.update_of_ne hx]
    simp [SKSharp.Long.Spine.place, hx]

private lemma initial_forkNodes (x : ClockLevel) (hx : x ∈ (SKSharp.Long.Spine.initial).forkNodes) :
    x = SKSharp.Long.Spine.stamp 0 ∨ x = SKSharp.Long.Spine.stamp 1 := by
  simp only [SKSharp.Long.Spine.initial, SKSharp.jointTree, SKSharp.jointPast,
    SKSharp.Heat.Placement.combTree, SKSharp.Heat.Placement.comb,
    Spine.pairChart, SKSharp.Scalar.scalarPairTree, Spine.plug,
    SKSharp.Heat.CompactTree.forkNodes, SKSharp.Heat.CompactTree.forestForkNodes,
    SKSharp.Heat.CompactForest.append, SKSharp.Heat.CompactTree.twig, List.ofFn_succ,
    List.ofFn_zero, Finset.mem_insert, Finset.union_empty, Finset.empty_union] at hx
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

private lemma unused_initial :
    Unused (0 : ClockLevel) SKSharp.Long.Spine.initial SKSharp.Long.Spine.insertions := by
  refine ⟨by simp [SKSharp.Long.Spine.insertions, stamp_eq_iff], fun x hx => ?_⟩
  simp only [SKSharp.Long.Spine.insertions, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    refine ⟨stamp_ne_zero _, fun hf => ?_⟩ <;>
    rcases initial_forkNodes _ hf with h | h <;>
    exact absurd (stamp_eq_iff.mp h) (by decide)

private lemma stamp1_not_free (r : Route (SKSharp.Long.Spine.N))
    (hr : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) :
    SKSharp.Long.Spine.stamp 1 ∉ r.freeSlots := by
  intro h
  have hs := (freeSlots_sub hr).subset h
  simp [SKSharp.Long.Spine.insertions, stamp_eq_iff] at hs

instance freeMeasureFinite (d : SKSharp.Long.Row) : IsFiniteMeasure (freeMeasure d.D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s

instance freeFinite (d : SKSharp.Long.Row) :
    IsFiniteMeasure (CompactWeights.ofFree d.D.s (freeMeasure d.D)).free :=
  inferInstanceAs (IsFiniteMeasure (freeMeasure d.D))

private lemma freeAtomless (d : SKSharp.Long.Row) (p : Level) : freeMeasure d.D {p} = 0 :=
  SKSharp.actualFree_atomless d.geo.clock d.geo.mass p

private lemma ccpc_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (σ τ : Configuration D.N) :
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

private def Wb (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) : ℝ :=
  nativePairRead d.D d.ht.1 z.2 (fun s => centeredPairClipAt d.D d.H z.2 s.1 s.2)
    (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω) *
    (if b then anchorPredictor d.D d.ht.1 z.1 ω else 1)

private lemma nativePairRead_bd (D : Trial) (hρ : 0 < D.ρ) (q : Level) (F : PairSpin D → ℝ)
    {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) (x : AnisotropicObservationState D.N) :
    ‖nativePairRead D hρ q F x‖ ≤ C := by
  unfold nativePairRead
  let _ : IsMarkovKernel (nativeTerminal D hρ q) := inferInstance
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (nativeTerminal D hρ q ×ₖ nativeTerminal D hρ q) x) (.of_forall hF)

private lemma Wb_meas (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList) :
    Measurable (Wb d b z) := by
  unfold Wb
  refine Measurable.mul ?_ ?_
  · exact (nativePairRead_measurable d.D d.ht.1 z.2 _).comp
      (measurable_anisotropicNativeObservation _ _ _)
  · by_cases hb : b = true
    · simp only [hb, ite_true]
      exact anchorPredictor_measurable d.D d.ht.1 z.1
    · simp only [hb]
      exact measurable_const

private lemma Wb_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (ω : AnisotropicDisorderBrownianSample d.D.N) :
    ‖Wb d b z ω‖ ≤ 2 * d.H * 2 := by
  unfold Wb
  rw [norm_mul]
  have h1 : ‖nativePairRead d.D d.ht.1 z.2 (fun s => centeredPairClipAt d.D d.H z.2 s.1 s.2)
      (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω)‖ ≤ 2 * d.H :=
    nativePairRead_bd d.D d.ht.1 z.2 _ (fun s => by
      rw [Real.norm_eq_abs]
      exact ccpc_bound d.D hH z.2 s.1 s.2) _
  have h2 : ‖(if b then anchorPredictor d.D d.ht.1 z.1 ω else 1)‖ ≤ 2 := by
    split_ifs
    · exact anchorPredictor_bound d.D d.ht.1 z.1 ω
    · norm_num
  exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)

private lemma prefix_eq (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (T : SKSharp.Long.Spine.Tree) :
    SKSharp.Long.Spine.prefixPayoff d b z True T = clippedAnchorNamed (trialCompleted d.D d.ht.1)
      d.D.profile.val d.D.s (.inl SKSharp.Long.Spine.left) T SKSharp.Long.Spine.pairOnly
      (mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly T) (Wb d b z) := by
  simp only [SKSharp.Long.Spine.prefixPayoff, ↓reduceIte]
  congr 1
  funext x
  simp [mixedProjectedTest]

private lemma prefix_cont (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (P : CompactShape SKSharp.Long.Spine.N) :
    Continuous (fun q : clocks P =>
      SKSharp.Long.Spine.prefixPayoff d b z True (CompactShape.realize P q)) := by
  simp only [prefix_eq]
  exact clippedAnchorNamed_cont (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
    (.inl SKSharp.Long.Spine.left) P SKSharp.Long.Spine.pairOnly
    (fun q => mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly
      (CompactShape.realize P q))
    (fun a => mixedProjectedTest_cont d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly P a)
    (Wb d b z) (Wb_meas d b z) (fun ω => Wb_bound d hH b z ω)

private lemma prefix_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) :
    ∃ C : ℝ, ∀ T : SKSharp.Long.Spine.Tree,
      ‖SKSharp.Long.Spine.prefixPayoff d b z True T‖ ≤ C := by
  exact ⟨_, fun T => by
    rw [prefix_eq]
    have hG : ∀ a, ‖mixedProjectedTest d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly T a‖ ≤ 2 :=
      fun a => (mixedProjectedTest_bound d.D (fun _ => (1 : ℝ)) 0 SKSharp.Long.Spine.pairOnly
        zero_le_one (fun _ => by simp) T a).trans (by norm_num)
    exact clippedAnchorNamed_bound (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (.inl SKSharp.Long.Spine.left) T SKSharp.Long.Spine.pairOnly
      _ _ (by norm_num) (by linarith) hG (fun ω => Wb_bound d hH b z ω)⟩

private def Hfun (d : SKSharp.Long.Row) (b : SKSharp.Long.Spine.Mode) (z : LongList)
    (T : SKSharp.Long.Spine.Tree) : ℝ :=
  SKSharp.Long.Spine.coef d b * projectedScalarFactor d.D SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right 0 1 T * SKSharp.Long.Spine.prefixPayoff d b z True T

private lemma Hfun_cont (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (P : CompactShape SKSharp.Long.Spine.N) :
    Continuous (fun q : clocks P => Hfun d b z (CompactShape.realize P q)) := by
  unfold Hfun
  exact (continuous_const.mul (projectedScalarFactor_cont d.D d.hc SKSharp.Long.Spine.left
    SKSharp.Long.Spine.right 0 1 P)).mul (prefix_cont d hH b z P)

private lemma Hfun_tree_meas (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) :
    TreeTestMeasurable (fun _ : Unit => Hfun d b z) := fun P => by
  let _ := clockBorel P
  exact (Hfun_cont d hH b z P).measurable.comp measurable_snd

private lemma Hfun_bound (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SKSharp.Long.Spine.Tree, ‖Hfun d b z V‖ ≤ C := by
  obtain ⟨Cp, hCp⟩ := prefix_bound d hH b z
  have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans (hCp SKSharp.Long.Spine.initial)
  refine ⟨‖SKSharp.Long.Spine.coef d b‖ * 6 * Cp,
    mul_nonneg (mul_nonneg (norm_nonneg _) (by norm_num)) hCp0, fun V => ?_⟩
  unfold Hfun
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (projectedScalarFactor_bound d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1 V)
    (norm_nonneg _)) (hCp V) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by norm_num))

private lemma panel_regular (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (r : Route SKSharp.Long.Spine.N)
    (hr : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) :
    SKSharp.Heat.Placement.Regular
      (r.panel (CompactWeights.ofFree d.D.s (freeMeasure d.D)) (Hfun d b z)) := by
  obtain ⟨C, hC, hb⟩ := Hfun_bound d hH b z
  exact Route.regular_panel (CompactWeights.ofFree_bounded d.D.s (freeMeasure d.D))
    (CompactWeights.ofFree_left_measurable d.D.s (freeMeasure d.D))
    (CompactWeights.ofFree_right_measurable d.D.s (freeMeasure d.D))
    (Hfun_tree_meas d hH b z) hC hb hr

private lemma regular_F (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (r : Route SKSharp.Long.Spine.N)
    (hr : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) :
    SKSharp.Heat.Placement.Regular
      (fun σ => SKSharp.Long.Spine.scalar d b r σ *
        SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) := by
  have e : (fun σ => SKSharp.Long.Spine.scalar d b r σ *
        SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) =
      r.panel (CompactWeights.ofFree d.D.s (freeMeasure d.D)) (Hfun d b z) := by
    funext σ
    simp only [SKSharp.Long.Spine.scalar, Hfun, Route.panel]
    ring
  rw [e]
  exact panel_regular d hH b z r hr

private lemma cont_update (d : SKSharp.Long.Row) (hH : 0 ≤ d.H) (b : SKSharp.Long.Spine.Mode)
    (z : LongList) (R : Route SKSharp.Long.Spine.N)
    (τ : Times) (u : ClockLevel) :
    Continuous (fun x : ClockLevel => Hfun d b z (R.tree.retimeClocks (Function.update τ u x))) := by
  rw [continuous_iff_continuousAt]
  intro q
  let S := (shapeOf R.tree).1
  let p := (shapeOf R.tree).2
  have hMap (x : ClockLevel) : Hfun d b z (R.tree.retimeClocks (Function.update τ u x)) =
      Hfun d b z (CompactShape.realize S (mapClocks (Function.update τ u x) S p)) := by
    rw [realize_mapClocks_retime, show CompactShape.realize S p = R.tree from realize_shapeOf R.tree]
  have hu' (v : ClockLevel) : Tendsto (fun x : ClockLevel => Function.update τ u x v) (𝓝 q)
      (𝓝 (Function.update τ u q v)) := by
    by_cases hv : v = u
    · rw [hv]
      simp only [Function.update_self]
      exact tendsto_id
    · simp only [Function.update_of_ne hv]
      exact tendsto_const_nhds
  have hT : Tendsto (fun x : ClockLevel => mapClocks (Function.update τ u x) S p) (𝓝 q)
      (𝓝 (mapClocks (Function.update τ u q) S p)) :=
    (clockTendsto_iff S _ _).mp (treeClockTendsto_retime S p hu')
  unfold ContinuousAt
  simp only [hMap]
  exact (Hfun_cont d hH b z S).continuousAt.tendsto.comp hT

private lemma tendsto_route (d : SKSharp.Long.Row) (hd : SKSharp.Long.Spine.Data d)
    (b : SKSharp.Long.Spine.Mode) (z : LongList) (r : Route SKSharp.Long.Spine.N)
    (hr : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial) :
    Tendsto (fun t : Level => integrateSlots (freeMeasure d.D)
        (fun σ => SKSharp.Long.Spine.scalar d b r σ *
          SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) r.freeSlots
        (SKSharp.Long.Spine.place z.2 t))
      (𝓝[>] z.2)
      (𝓝 (integrateSlots (freeMeasure d.D)
        (fun σ => SKSharp.Long.Spine.scalar d b r σ *
          SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) r.freeSlots
        (SKSharp.Long.Spine.place z.2 z.2))) := by
  have hH : 0 ≤ d.H := (hd.pos.1).le
  have hc : ∀ e ∈ r.draws, e.Clean := Route.clean_draws unused_initial r hr
  have hL := (ofFree_continuous d.D.s (fun p => freeAtomless d p)).1
  have hR := (ofFree_continuous d.D.s (fun p => freeAtomless d p)).2
  have hlim : ∀ τ, Tendsto (fun k : ClockLevel =>
      Hfun d b z (r.tree.retimeClocks (Function.update τ (SKSharp.Long.Spine.stamp 1) (id k))))
      (𝓝[>] z.2)
      (𝓝 (Hfun d b z (r.tree.retimeClocks (Function.update τ (SKSharp.Long.Spine.stamp 1) z.2)))) :=
    fun τ => ((cont_update d hH b z r τ (SKSharp.Long.Spine.stamp 1)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  obtain ⟨B, _, hB⟩ := (panel_regular d hH b z r hr).bound
  have key := Route.integrateSlots_moving_tendsto
    (w := CompactWeights.ofFree d.D.s (freeMeasure d.D))
    (fun p => freeAtomless d p) r hc (SKSharp.Long.Spine.stamp 1)
    (stamp1_not_free r hr) id z.2 (tendsto_id.mono_left nhdsWithin_le_nhds) hL hR
    (SKSharp.Long.Spine.place z.2 z.2) (fun σ => Hfun d b z (r.tree.retimeClocks σ))
    (times_eval (Hfun d b z) (Hfun_tree_meas d hH b z) r.tree) B (fun τ => hB τ) hlim
  have hup : Function.update (SKSharp.Long.Spine.place z.2 z.2) (SKSharp.Long.Spine.stamp 1) z.2 =
      SKSharp.Long.Spine.place z.2 z.2 :=
    Function.update_eq_self_iff.mpr (place_stamp1 z.2 z.2).symm
  rw [hup] at key
  have e1 : (fun σ => SKSharp.Long.Spine.scalar d b r σ *
        SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) =
      (fun τ => r.factor (CompactWeights.ofFree d.D.s (freeMeasure d.D)) τ *
        Hfun d b z (r.tree.retimeClocks τ)) := by
    funext σ
    simp only [SKSharp.Long.Spine.scalar, Hfun]
    ring
  rw [e1]
  refine Tendsto.congr (fun t => ?_) key
  rw [place_eq_update z.2 t]
  try rfl

private lemma good_lt_one (d : SKSharp.Long.Row) (z : LongList)
    (hz : SKSharp.Long.Spine.Good d z) : z.1 < 1 := by
  have h := hz.1
  simp only [args, jointDomain, Set.mem_ofPred_eq] at h
  exact (h.2 z.1 (by simp)).1.2

private lemma mix_bounds {v1 v2 h m : ℝ} (hv : v2 ≤ v1) (hh : h ∈ Icc (0:ℝ) 1)
    (hm : m = (1 - h) * v2 + h * v1) : v2 ≤ m ∧ m ≤ v1 := by
  constructor <;> nlinarith [hh.1, hh.2]

private lemma clock_bounds (d : SKSharp.Long.Row) (z : LongList)
    (hz : SKSharp.Long.Spine.Good d z) (b : SKSharp.Long.Spine.Mode) (h : ℝ)
    (hh : h ∈ Icc (0:ℝ) 1) :
    z.2 ≤ SKSharp.Long.Spine.clockAt d b h z ∧ SKSharp.Long.Spine.clockAt d b h z ≤ z.1 := by
  have h12 : z.2 ≤ z.1 := hz.2.1
  by_cases hb : b = true
  · simp only [SKSharp.Long.Spine.clockAt, hb, ite_true]
    exact ⟨h12, le_rfl⟩
  · simp only [SKSharp.Long.Spine.clockAt, hb]
    have hv12 : (varianceMap d.D z.2 : ℝ) ≤ (varianceMap d.D z.1 : ℝ) := by
      have := (trialClockEquiv_strictMono d.D d.hc).monotone h12
      rw [trialClockEquiv_eq] at this
      exact this
    generalize hm : (1 - h) * (varianceMap d.D z.2 : ℝ) + h * (varianceMap d.D z.1 : ℝ) = m
    obtain ⟨hm2, hm1⟩ := mix_bounds hv12 hh hm.symm
    have hv1le : (varianceMap d.D z.1 : ℝ) ≤ 1 := (varianceMap d.D z.1).2.2
    have hv2nn : (0 : ℝ) ≤ (varianceMap d.D z.2 : ℝ) := (varianceMap d.D z.2).2.1
    have hm01 : m ∈ Icc (0 : ℝ) 1 := ⟨hv2nn.trans hm2, hm1.trans hv1le⟩
    have hk : ((kernelLevel m : Level) : ℝ) = m :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hm01)
    have hvt : (varianceMap d.D ((trialClockEquiv d.D d.hc).symm (kernelLevel m)) : ℝ) = m := by
      have := Homeomorph.apply_symm_apply (trialClockEquiv d.D d.hc) (kernelLevel m)
      rw [trialClockEquiv_eq] at this
      rw [this, hk]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := trialClockEquiv_strictMono d.D d.hc hlt
      rw [trialClockEquiv_eq] at h1
      have h1' : (varianceMap d.D ((trialClockEquiv d.D d.hc).symm (kernelLevel m)) : ℝ) <
          (varianceMap d.D z.2 : ℝ) := h1
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := trialClockEquiv_strictMono d.D d.hc hlt
      rw [trialClockEquiv_eq] at h1
      have h1' : (varianceMap d.D z.1 : ℝ) <
          (varianceMap d.D ((trialClockEquiv d.D d.hc).symm (kernelLevel m)) : ℝ) := h1
      linarith

private lemma tie_zero (d : SKSharp.Long.Row) (hd : SKSharp.Long.Spine.Data d)
    (hStrict : ∀ d' : SKSharp.Long.Row, SKSharp.Long.Spine.Data d' → ∀ (b' : SKSharp.Long.Spine.Mode)
      (z' : LongList), SKSharp.Long.Spine.Good d' z' → ∀ t : Level, z'.2 < t → t < 1 →
      SKSharp.Long.Spine.deletedSum d' b' z' t = 0)
    (b : SKSharp.Long.Spine.Mode) (z : LongList) (hz : SKSharp.Long.Spine.Good d z) :
    SKSharp.Long.Spine.deletedSum d b z z.2 = 0 := by
  have hlt : z.2 < 1 := lt_of_le_of_lt hz.2.1 (good_lt_one d z hz)
  have : (𝓝[>] z.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hlt⟩
  have hterm : ∀ r ∈ SKSharp.Long.Spine.panels, Tendsto (fun t : Level =>
      if SKSharp.Long.Spine.old r then integrateSlots (freeMeasure d.D)
        (fun σ => SKSharp.Long.Spine.scalar d b r σ *
          SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) r.freeSlots
        (SKSharp.Long.Spine.place z.2 t) else 0) (𝓝[>] z.2)
      (𝓝 (if SKSharp.Long.Spine.old r then integrateSlots (freeMeasure d.D)
        (fun σ => SKSharp.Long.Spine.scalar d b r σ *
          SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ)) r.freeSlots
        (SKSharp.Long.Spine.place z.2 z.2) else 0)) := by
    intro r hr
    by_cases ho : SKSharp.Long.Spine.old r
    · simp only [ho, ite_true]
      exact tendsto_route d hd b z r (List.mem_filter.mp hr).1
    · simp only [ho]
      exact tendsto_const_nhds
  have hlimit := tendsto_list_sum SKSharp.Long.Spine.panels hterm
  have hzero : Tendsto (fun t : Level => SKSharp.Long.Spine.deletedSum d b z t) (𝓝[>] z.2) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
    exact (hStrict d hd b z hz t ht.1 ht.2).symm
  exact tendsto_nhds_unique hlimit hzero

public theorem SpineDeletion : SKSharp.Long.Spine.DeletionStatement := by
  intro hProd hStrict hNorm d hd _ b h hh z hz
  have hH : 0 ≤ d.H := (hd.pos.1).le
  have hmain : (SKSharp.Long.Spine.panels.map fun r =>
      if SKSharp.Long.Spine.old r then SKSharp.Long.Spine.piece d b h r .reduced z else 0).sum =
      SKSharp.Long.Spine.deletedSum d b z (SKSharp.Long.Spine.clockAt d b h z) := by
    simp only [SKSharp.Long.Spine.deletedSum]
    congr 1
    apply List.map_congr_left
    intro r hr
    have hr0 : r ∈ routes 0 SKSharp.Long.Spine.insertions SKSharp.Long.Spine.initial :=
      (List.mem_filter.mp hr).1
    by_cases hold : SKSharp.Long.Spine.old r
    · have hreg := regular_F d hH b z r hr0
      have key := (hProd d b h z r hr _ hreg).2.2
      dsimp only at key
      have hpiece : SKSharp.Long.Spine.piece d b h r .reduced z =
          ∫ u, (fun σ => SKSharp.Long.Spine.scalar d b r σ *
              SKSharp.Long.Spine.prefixPayoff d b z True (r.tree.retimeClocks σ))
            (SKSharp.Long.Spine.assign d b h r u z z.2) ∂SKSharp.Long.Spine.auxLaw d r := by
        unfold SKSharp.Long.Spine.piece
        congr 1
        funext u
        simp only [SKSharp.Long.Spine.slice, SKSharp.Long.Spine.integrand, SKSharp.Long.Spine.payoff,
          hold, ite_true]
      simp only [hold, ite_true]
      rw [hpiece, key]
      simp only [hold, ite_true]
    · simp [hold]
  rw [hmain]
  obtain ⟨hlo, hhi⟩ := clock_bounds d z hz b h hh
  rcases eq_or_lt_of_le hlo with heq | hlt
  · rw [← heq]
    exact tie_zero d hd (hStrict hNorm) b z hz
  · exact hStrict hNorm d hd b z hz _ hlt (lt_of_le_of_lt hhi (good_lt_one d z hz))

end

end SKSharp.Long.Proofs
