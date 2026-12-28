module
public import SX.Long.Statements.SpineRoutes
import HeatCubicTrialFamily
import PlacementCount
import QuantitativeFollowup.AnisotropicRestartLevelContinuity

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper ProbabilityTheory
open scoped Classical ENNReal Topology

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Thermal SKSharp.Path TopologicalSpace
open SKSharp.Heat.CompactShape SKSharp.Heat.MarkedNames SKSharp.Cavity SKSharp.Heat.Placement

private theorem restart_joint {n : ℕ} (A : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) :
    Measurable (fun w : (Paper.Overlap × Field n) × (AnisotropicDisorder n × VectorWienerPath n) =>
      anisotropicRestartNoiseStatePath A μ w.1.1 ((w.2.1, w.1.2), w.2.2) (1 - (w.1.1 : ℝ))) := by
  let u : Paper.Overlap × Field n → AnisotropicDisorder n × VectorWienerPath n → Field n :=
    fun i a => anisotropicRestartNoiseStatePath A μ i.1 ((a.1, i.2), a.2) (1 - (i.1 : ℝ))
  have hc : ∀ a, Continuous fun i => u i a := by
    intro a
    apply continuous_iff_continuousAt.mpr
    intro i
    have hq : Tendsto (fun j : Paper.Overlap × Field n => j.1) (𝓝 i) (𝓝 i.1) :=
      continuous_fst.continuousAt.tendsto
    have hx : Tendsto (fun j : Paper.Overlap × Field n => j.2) (𝓝 i) (𝓝 i.2) :=
      continuous_snd.continuousAt.tendsto
    have hr : Tendsto (fun j : Paper.Overlap × Field n => 1 - (j.1 : ℝ)) (𝓝 i) (𝓝 (1 - (i.1 : ℝ))) :=
      tendsto_const_nhds.sub (continuous_subtype_val.continuousAt.tendsto.comp hq)
    have h := tendsto_anisotropicRestartNoiseStatePath_level A μ a.1 hq hx a.2 hr
      (fun j => ⟨by linarith [j.1.2.2], by linarith [j.1.2.2]⟩)
      ⟨by linarith [i.1.2.2], by linarith [i.1.2.2]⟩
    exact h
  have hm : ∀ i, Measurable (u i) := by
    intro i
    have h := measurable_uncurry_anisotropicRestartNoiseStatePath A μ i.1
    have hg : Measurable (fun a : AnisotropicDisorder n × VectorWienerPath n =>
        ((1 - (i.1 : ℝ), (((a.1, i.2), a.2) : AnisotropicRestartNoiseData n)) :
          ℝ × AnisotropicRestartNoiseData n)) :=
      measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have h2 := h.comp hg
    exact h2
  have i1 : MetrizableSpace (Paper.Overlap × Field n) := inferInstance
  have i2 : SecondCountableTopology (Paper.Overlap × Field n) := inferInstance
  have i3 : OpensMeasurableSpace (Paper.Overlap × Field n) := inferInstance
  have i4 : BorelSpace (Field n) := inferInstance
  have key := measurable_uncurry_of_continuous_of_measurable (u := u) hc hm
  exact key

private theorem terminal_eq (D : Trial) (ht : 0 < D.ρ) (σ : Configuration D.N)
    (y : Level × AnisotropicObservationState D.N) :
    nativeTerminal D ht y.1 y.2 {σ} = ∫⁻ W, anisotropicTerminalSpinKernel (trialCompleted D ht)
      (anisotropicObservationParameter (trialCompleted D ht) (y.2.1,
        anisotropicRestartNoiseStatePath (trialCompleted D ht) D.profile.val y.1
          ((y.2.1, y.2.2), W) (1 - (y.1 : ℝ)))) {σ} ∂vectorWienerMeasure D.N := by
  unfold nativeTerminal anisotropicObservationTerminalSpinKernel
  have hm : Measurable (fun W : VectorWienerPath D.N => (y.2.1, anisotropicRestartNoiseStatePath
      (trialCompleted D ht) D.profile.val y.1 (y.2, W) (((1 : Level) : ℝ) - (y.1 : ℝ)))) :=
    (measurable_anisotropicObservationNoiseAdvance (trialCompleted D ht) D.profile.val y.1 1).comp
    ((measurable_const (a := y.2)).prodMk (measurable_id (α := VectorWienerPath D.N)))
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton σ), anisotropicObservationTransition_apply,
    lintegral_map (Kernel.measurable_coe _ (measurableSet_singleton σ)) hm]
  simp only [Kernel.comap_apply, Set.Icc.coe_one]

private theorem terminal_joint (D : Trial) (ht : 0 < D.ρ) (σ : Configuration D.N) :
    Measurable (fun y : Level × AnisotropicObservationState D.N => nativeTerminal D ht y.1 y.2 {σ}) := by
  simp_rw [terminal_eq]
  have hg : Measurable (fun p : (Level × AnisotropicObservationState D.N) × VectorWienerPath D.N =>
      (((p.1.1, p.1.2.2), (p.1.2.1, p.2)) :
        (Paper.Overlap × Field D.N) × (AnisotropicDisorder D.N × VectorWienerPath D.N))) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
  have hR := (restart_joint (trialCompleted D ht) D.profile.val).comp hg
  have hP := (measurable_anisotropicObservationParameter (trialCompleted D ht)).comp
    (measurable_fst.snd.fst.prodMk hR)
  have hK := (Kernel.measurable_coe (anisotropicTerminalSpinKernel (trialCompleted D ht))
    (measurableSet_singleton σ)).comp hP
  exact hK.lintegral_prod_right'

private theorem npr_eq (D : Trial) (ht : 0 < D.ρ) (q : Level) (F : PairSpin D → ℝ)
    (x : AnisotropicObservationState D.N) :
    nativePairRead D ht q F x = ∑ a : Configuration D.N, ∑ b : Configuration D.N,
      (nativeTerminal D ht q x).real {a} * ((nativeTerminal D ht q x).real {b} * F (a, b)) := by
  unfold nativePairRead
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
  rfl

private theorem obs_joint (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2) := by
  unfold anisotropicNativeObservation
  have hs := (measurable_uncurry_anisotropicMeasureState (trialCompleted D ht) D.profile.val).comp
    (((measurable_subtype_coe (p := fun r : ℝ => r ∈ Set.Icc (0:ℝ) 1)).comp
      (measurable_fst (α := Level) (β := AnisotropicDisorderBrownianSample D.N))).prodMk measurable_snd)
  exact measurable_snd.fst.prodMk
    ((anisotropicInverseNoiseMap (trialCompleted D ht)).measurable.comp hs)

private theorem npr_joint (D : Trial) (ht : 0 < D.ρ) (F : Level → PairSpin D → ℝ)
    (hF : ∀ s, Measurable fun p => F p s) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      nativePairRead D ht x.1 (F x.1)
        (anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2)) := by
  simp_rw [npr_eq]
  have hO : Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      (x.1, anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2)) :=
    measurable_fst.prodMk (obs_joint D ht)
  have hK (a : Configuration D.N) : Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      (nativeTerminal D ht x.1
        (anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2)).real {a}) :=
    ((terminal_joint D ht a).comp hO).ennreal_toReal
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  exact (hK a).mul ((hK b).mul ((hF (a, b)).comp measurable_fst))

private theorem npr_bound (D : Trial) (ht : 0 < D.ρ) (q : Level) (F : PairSpin D → ℝ) {C : ℝ}
    (hF : ∀ s, ‖F s‖ ≤ C) (x : AnisotropicObservationState D.N) : ‖nativePairRead D ht q F x‖ ≤ C := by
  unfold nativePairRead
  have := norm_integral_le_of_norm_le_const
    (μ := (nativeTerminal D ht q ×ₖ nativeTerminal D ht q) x) (.of_forall hF)
  simpa only [probReal_univ, mul_one] using this

private theorem hE_cont (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem ap_joint (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N => anchorPredictor D ht x.1 x.2) := by
  have h := npr_joint D ht (centeredDrawOverlap D) (fun s =>
    measurable_const.sub (hE_cont D).measurable)
  exact h

mutual
  private theorem clockMetrizable {X : Type} (t : CompactShape X) : MetrizableSpace (clocks t) := by
    cases t with
    | leaf => exact inferInstanceAs (MetrizableSpace Unit)
    | fork ts =>
      let _ : MetrizableSpace (forestClocks ts) := forestClockMetrizable ts
      exact inferInstanceAs (MetrizableSpace (ClockLevel × forestClocks ts))

  private theorem forestClockMetrizable {X : Type} (ts : CompactForestShape X) :
      MetrizableSpace (forestClocks ts) := by
    cases ts with
    | nil => exact inferInstanceAs (MetrizableSpace Unit)
    | cons t ts =>
      let _ : MetrizableSpace (clocks t) := clockMetrizable t
      let _ : MetrizableSpace (forestClocks ts) := forestClockMetrizable ts
      exact inferInstanceAs (MetrizableSpace (clocks t × forestClocks ts))
end

private theorem can_family {X Z : Type} [MeasurableSpace Z] {n : ℕ} (A : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (x : X) (M : Finset X)
    (G : Z → CompactTree X → Assignment (Configuration n) M → ℝ)
    (hGc : ∀ z a (t : CompactShape X), Continuous (fun q : clocks t => G z (CompactShape.realize t q) a))
    (hGm : ∀ T a, Measurable (fun z => G z T a))
    (W : Z → AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable (fun p : Z × _ => W p.1 p.2))
    {B : ℝ} (hB : ∀ z ω, ‖W z ω‖ ≤ B) :
    TreeTestMeasurable (fun z T => clippedAnchorNamed A μ s x T M (G z T) (W z)) := by
  intro t
  let _ := clockSecondCountable t
  let _ := clockBorel t
  let _ := clockMetrizable t
  let u : clocks t → Z → ℝ := fun q z =>
    clippedAnchorNamed A μ s x (CompactShape.realize t q) M (G z (CompactShape.realize t q)) (W z)
  have hc : ∀ z, Continuous fun q => u q z := fun z =>
    clippedAnchorNamed_cont A μ s x t M (fun q a => G z (CompactShape.realize t q) a)
      (fun a => hGc z a t) (W z) (hW.comp (measurable_const.prodMk measurable_id)) (hB z)
  have hm : ∀ q, Measurable (u q) := by
    intro q
    simp only [u, clippedAnchorNamed]
    split_ifs
    · refine Finset.measurable_sum _ fun a _ => (hGm _ a).mul ?_
      have hf : Measurable (fun p : Z × (AnisotropicDisorderBrownianSample n × Configuration n) =>
          W p.1 p.2.1 * anchorTensorAt A μ (indicatorObs (fun _ _ => 1) M a) p.2 x
            (Rearranged.restore id 0 (CompactShape.realize t q))) :=
        (hW.comp (measurable_fst.prodMk measurable_snd.fst)).mul
          ((anchorTensorAt_meas A μ _ x _).comp measurable_snd)
      exact hf.stronglyMeasurable.integral_prod_right'.measurable
    · exact measurable_const
  have h := measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp (measurable_snd.prodMk measurable_fst)

private theorem raw_key {O : Type} (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    (A : Labels) (t : CompactShape (Name O)) (q : clocks t) :
    productMoment D ht G A (Rearranged.restore id 0 (CompactShape.realize t q)) =
      endpointProductMoment D ht id G A (CompactShape.realize t (CompactShape.clip 0 t q)) := by
  rw [Rearranged.restore_realize, CompactShape.mapClocks_id, endpointProductMoment,
    endpointValue_ordered _ _ _ _ _ _ _ (CompactShape.clip_ordered 0 t q), productMoment,
    CompactTree.namedEval_realize, CompactShape.mapClocks_id]
  rfl

private theorem raw_family {O Z : Type} [MeasurableSpace Z] (D : Trial) (ht : 0 < D.ρ)
    (G : Z → (O → Configuration D.N) → ℝ) (hG : ∀ w, Measurable fun z => G z w) (A : Labels) :
    TreeTestMeasurable (fun z T => productMoment D ht (G z) A (Rearranged.restore id 0 T)) := by
  intro t
  let _ := clockSecondCountable t
  let _ := clockBorel t
  simp_rw [raw_key]
  have hc : Measurable (fun q : clocks t => CompactShape.clip 0 t q) :=
    ((CompactShape.continuous_clip t).comp (continuous_const.prodMk continuous_id)).measurable
  exact (endpointProductMoment_measurable D ht id measurable_id G hG A t).comp
    (measurable_fst.prodMk (hc.comp measurable_snd))

private theorem raw_bound {O : Type} (D : Trial) (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, |G w| ≤ C) (A : Labels) (T : CompactTree (Name O)) :
    ‖productMoment D ht G A (Rearranged.restore id 0 T)‖ ≤ C * 2 ^ A.card := by
  rw [← realize_shapeOf T, raw_key]
  exact endpointProductMoment_bound D ht id (B := 2) (by norm_num) hC (fun x hx => hx) G hG A _

private theorem clip_cont2 : Continuous (fun p : ℝ × ℝ => SKUpper.clip p.1 p.2) :=
  continuous_fst.neg.max (continuous_fst.min continuous_snd)

private theorem clip_le_bound {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |SKUpper.clip b x| ≤ b := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_le_abs {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : |SKUpper.clip b y| ≤ |y| := by
  unfold SKUpper.clip
  have h := abs_le.mp (le_refl |y|)
  have h0 := abs_nonneg y
  rw [abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith) h.1), max_le (by linarith) (min_le_of_right_le h.2)⟩

private instance finiteFree (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s

private instance physicalProb (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem clipMean_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    |UpperFlank.clipMeanAt D H q| ≤ H := by
  unfold UpperFlank.clipMeanAt
  have := norm_integral_le_of_norm_le_const (μ := physicalLaw D)
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (UpperFlank.pairClipAt_abs_le D hH q z))
  simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using this

private theorem cpc_meas (D : Trial) (ht : 0 < D.ρ) (H : ℝ) (s : Configuration D.N × Configuration D.N) :
    Measurable (fun q : Level => UpperFlank.centeredPairClipAt D H q s.1 s.2) := by
  unfold UpperFlank.centeredPairClipAt
  exact ((clip_cont2.comp (continuous_const.prodMk
    (continuous_const.sub (hE_cont D)))).measurable).sub (UpperFlank.clipMeanAt_measurable D ht H)

private theorem cpc_bound (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (σ τ : Configuration D.N) :
    |UpperFlank.centeredPairClipAt D H q σ τ| ≤ 2 * H := by
  unfold UpperFlank.centeredPairClipAt
  have h1 := clip_le_bound hH (overlap D.N σ τ - expectedSelfOverlap D q)
  have h2 := clipMean_bound D hH q
  have := abs_sub _ _ |>.trans (add_le_add h1 h2)
  linarith

private theorem args_meas (d : Row) (w : Spine.O → Configuration d.D.N) :
    Measurable (fun z : LongList => (args d.D d.H z).2 w) :=
  (cpc_meas d.D d.ht.1 d.H (w (some 0, false), w (some 0, true))).comp measurable_snd

private theorem args_bound (d : Row) (hd : Spine.Data d) (z : LongList) (w : Spine.O → Configuration d.D.N) :
    |(args d.D d.H z).2 w| ≤ 2 * d.H :=
  cpc_bound d.D hd.pos.1.le _ _ _

private theorem raw_fam (d : Row) (b : Bool) :
    TreeTestMeasurable (fun z T => Spine.raw d b z T) :=
  raw_family d.D d.ht.1 (fun z => (args d.D d.H z).2) (args_meas d) _

private theorem raw_bnd (d : Row) (hd : Spine.Data d) (b : Bool) :
    ∃ C, ∀ z T, ‖Spine.raw d b z T‖ ≤ C :=
  ⟨_, fun z T => raw_bound d.D d.ht.1 _ (by linarith [hd.pos.1]) (args_bound d hd z) _ _⟩

private theorem predict_true_eq (d : Row) (z : LongList) (T : Spine.Tree) :
    Spine.predict d true z T = clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (Sum.inl Spine.left) T Spine.kept
      (fun a => mixedProjectedTest d.D (args d.D d.H z).2 0 Spine.kept T a)
      (fun ω => anchorPredictor d.D d.ht.1 z.1 ω) := rfl

private theorem ap_z1 (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun p : LongList × AnisotropicDisorderBrownianSample D.N => anchorPredictor D ht p.1.1 p.2) := by
  have h1 : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample D.N => (p.1.1, p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h := (ap_joint D ht).comp h1
  exact h

private theorem ap_z2 (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun p : LongList × AnisotropicDisorderBrownianSample D.N => anchorPredictor D ht p.1.2 p.2) := by
  have h1 : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample D.N => (p.1.2, p.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have h := (ap_joint D ht).comp h1
  exact h

private theorem mixed_fam (d : Row) :
    TreeTestMeasurable (fun z T => Spine.predict d true z T) := by
  have h := can_family (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s (Sum.inl Spine.left) Spine.kept
    (fun z T a => mixedProjectedTest d.D (args d.D d.H z).2 0 Spine.kept T a)
    (fun z a t => mixedProjectedTest_cont d.D _ 0 Spine.kept t a)
    (fun T a => (args_meas d _).mul measurable_const)
    (fun z ω => anchorPredictor d.D d.ht.1 z.1 ω)
    (ap_z1 d.D d.ht.1)
    (fun z ω => anchorPredictor_bound d.D d.ht.1 z.1 ω)
  simp_rw [predict_true_eq]
  exact h

private theorem mixed_bnd (d : Row) (hd : Spine.Data d) :
    ∃ C, ∀ z T, ‖Spine.predict d true z T‖ ≤ C := by
  have hH := hd.pos.1.le
  exact ⟨_, fun z T => by
    have hG : ∀ a, ‖mixedProjectedTest d.D (args d.D d.H z).2 0 Spine.kept T a‖ ≤ 2 * (2 * d.H) :=
      mixedProjectedTest_bound d.D _ 0 Spine.kept (by positivity)
        (fun w => (Real.norm_eq_abs _).trans_le (args_bound d hd z w)) T
    have h := clippedAnchorNamed_bound (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s (Sum.inl Spine.left)
      T Spine.kept (fun a => mixedProjectedTest d.D (args d.D d.H z).2 0 Spine.kept T a)
      (fun ω => anchorPredictor d.D d.ht.1 z.1 ω) (by positivity) (by norm_num) hG
      (anchorPredictor_bound d.D d.ht.1 z.1)
    rw [predict_true_eq]
    exact h⟩

private theorem predict_fam (d : Row) (b : Bool) :
    TreeTestMeasurable (fun z T => Spine.predict d b z T) := by
  cases b
  · exact raw_fam d false
  · exact mixed_fam d

private theorem predict_bnd (d : Row) (hd : Spine.Data d) (b : Bool) :
    ∃ C, ∀ z T, ‖Spine.predict d b z T‖ ≤ C := by
  cases b
  · exact raw_bnd d hd false
  · exact mixed_bnd d hd

private noncomputable def prefF (d : Row) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) : ℝ :=
  nativePairRead d.D d.ht.1 z.2
    (fun s => UpperFlank.centeredPairClipAt d.D d.H z.2 s.1 s.2)
    (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω)

private noncomputable def prefW (d : Row) (b : Bool) (P : Prop) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) : ℝ :=
  if P then prefF d z ω * (if b then anchorPredictor d.D d.ht.1 z.1 ω else 1)
  else Spine.test d b z (anchorPredictor d.D d.ht.1 z.2 ω) (anchorPredictor d.D d.ht.1 z.1 ω) -
    (if b then 0 else UpperFlank.clipMeanAt d.D d.H z.2)

private theorem prefix_eq (d : Row) (b : Bool) (z : LongList) (P : Prop) (T : Spine.Tree) :
    Spine.prefixPayoff d b z P T = clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      (Sum.inl Spine.left) T Spine.pairOnly
      (fun a => markedFluctuation d.D 0 T (readAssignment a)) (prefW d b P z) := rfl

private theorem prefW_meas (d : Row) (b : Bool) (P : Prop) :
    Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N => prefW d b P p.1 p.2) := by
  have hX := ap_z2 d.D d.ht.1
  have hY := ap_z1 d.D d.ht.1
  have hF : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      prefF d p.1 p.2) := by
    have h1 : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N => (p.1.2, p.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have h := (npr_joint d.D d.ht.1 (fun q s => UpperFlank.centeredPairClipAt d.D d.H q s.1 s.2)
      (cpc_meas d.D d.ht.1 d.H)).comp h1
    exact h
  have hM : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      UpperFlank.clipMeanAt d.D d.H p.1.2) := by
    have h1 : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N => p.1.2) :=
      measurable_fst.snd
    have h := (UpperFlank.clipMeanAt_measurable d.D d.ht.1 d.H).comp h1
    exact h
  have hc := clip_cont2.measurable
  have hA : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      SKUpper.clip d.H (anchorPredictor d.D d.ht.1 p.1.2 p.2)) := by
    have hb : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
        (d.H, anchorPredictor d.D d.ht.1 p.1.2 p.2)) := measurable_const.prodMk hX
    have h := hc.comp hb
    exact h
  have hB : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      SKUpper.clip (2 * |anchorPredictor d.D d.ht.1 p.1.2 p.2| + d.B)
        (anchorPredictor d.D d.ht.1 p.1.1 p.2)) := by
    have hb : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
        (2 * |anchorPredictor d.D d.ht.1 p.1.2 p.2| + d.B, anchorPredictor d.D d.ht.1 p.1.1 p.2)) :=
      ((measurable_const.mul hX.abs).add measurable_const).prodMk hY
    have h := hc.comp hb
    exact h
  have hT : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      Spine.test d b p.1 (anchorPredictor d.D d.ht.1 p.1.2 p.2) (anchorPredictor d.D d.ht.1 p.1.1 p.2)) := by
    unfold Spine.test
    exact Measurable.ite (MeasurableSet.const _) ((hA.mul hB).sub (hM.mul hY)) hA
  have h1 : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      prefF d p.1 p.2 * (if b then anchorPredictor d.D d.ht.1 p.1.1 p.2 else 1)) :=
    hF.mul (Measurable.ite (MeasurableSet.const _) hY measurable_const)
  have h2 : Measurable (fun p : LongList × AnisotropicDisorderBrownianSample d.D.N =>
      Spine.test d b p.1 (anchorPredictor d.D d.ht.1 p.1.2 p.2) (anchorPredictor d.D d.ht.1 p.1.1 p.2) -
        (if b then 0 else UpperFlank.clipMeanAt d.D d.H p.1.2)) :=
    hT.sub (Measurable.ite (MeasurableSet.const _) measurable_const hM)
  exact Measurable.ite (MeasurableSet.const P) h1 h2

private theorem prefW_bound (d : Row) (hd : Spine.Data d) (b : Bool) (P : Prop) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) : ‖prefW d b P z ω‖ ≤ 4 * d.H := by
  have hH := hd.pos.1
  have hHB := hd.pos.2.1
  have hx := (Real.norm_eq_abs _).symm.trans_le (anchorPredictor_bound d.D d.ht.1 z.2 ω)
  have hy := (Real.norm_eq_abs _).symm.trans_le (anchorPredictor_bound d.D d.ht.1 z.1 ω)
  have hf : |prefF d z ω| ≤ 2 * d.H := (Real.norm_eq_abs _).symm.trans_le (npr_bound d.D d.ht.1 z.2
    (fun s => UpperFlank.centeredPairClipAt d.D d.H z.2 s.1 s.2)
    (fun s => (Real.norm_eq_abs _).trans_le (cpc_bound d.D hH.le z.2 s.1 s.2))
    (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω))
  have hm := clipMean_bound d.D hH.le z.2
  have hc1 := clip_le_bound hH.le (anchorPredictor d.D d.ht.1 z.2 ω)
  have hc2 := clip_le_abs (b := 2 * |anchorPredictor d.D d.ht.1 z.2 ω| + d.B)
    (by linarith [abs_nonneg (anchorPredictor d.D d.ht.1 z.2 ω)]) (anchorPredictor d.D d.ht.1 z.1 ω)
  rw [Real.norm_eq_abs]
  unfold prefW Spine.test
  split_ifs
  · rw [abs_mul]
    nlinarith [abs_nonneg (anchorPredictor d.D d.ht.1 z.1 ω)]
  · rw [mul_one]; linarith
  · rw [sub_zero]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (anchorPredictor d.D d.ht.1 z.1 ω),
      abs_nonneg (UpperFlank.clipMeanAt d.D d.H z.2),
      abs_nonneg (SKUpper.clip d.H (anchorPredictor d.D d.ht.1 z.2 ω))]
  · refine (abs_sub _ _).trans ?_
    linarith

private theorem prefix_fam (d : Row) (hd : Spine.Data d) (b : Bool) (P : Prop) :
    TreeTestMeasurable (fun z T => Spine.prefixPayoff d b z P T) := by
  simp_rw [prefix_eq]
  exact can_family (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s (Sum.inl Spine.left) Spine.pairOnly
    (fun _ T a => markedFluctuation d.D 0 T (readAssignment a))
    (fun z a t => by
      have h := mixedProjectedTest_cont d.D (fun _ => 1) 0 Spine.pairOnly t a
      simpa only [mixedProjectedTest, one_mul] using h)
    (fun T a => measurable_const) (prefW d b P) (prefW_meas d b P) (prefW_bound d hd b P)

private theorem prefix_bnd (d : Row) (hd : Spine.Data d) (b : Bool) (P : Prop) :
    ∃ C, ∀ z T, ‖Spine.prefixPayoff d b z P T‖ ≤ C := by
  exact ⟨_, fun z T => by
    have h := clippedAnchorNamed_bound (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s (Sum.inl Spine.left)
      T Spine.pairOnly (fun a => markedFluctuation d.D 0 T (readAssignment a)) (prefW d b P z)
      (C := 2) (by norm_num) (by linarith [hd.pos.1])
      (fun a => (Real.norm_eq_abs _).trans_le (markedFluctuation_abs_le_two d.D T 0 _))
      (prefW_bound d hd b P z)
    rw [prefix_eq]
    exact h⟩

private theorem payoff_fam (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    TreeTestMeasurable (fun z T => Spine.payoff d b r z T j) := by
  cases j
  · exact raw_fam d b
  · intro t
    have h := ((raw_fam d b) t).sub ((predict_fam d b) t)
    exact h
  · intro t
    have h := ((predict_fam d b) t).sub ((prefix_fam d hd b (Spine.old r)) t)
    exact h
  · exact prefix_fam d hd b (Spine.old r)

private theorem payoff_bnd (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    ∃ C, ∀ z T, ‖Spine.payoff d b r z T j‖ ≤ C := by
  obtain ⟨C1, h1⟩ := raw_bnd d hd b
  obtain ⟨C2, h2⟩ := predict_bnd d hd b
  obtain ⟨C3, h3⟩ := prefix_bnd d hd b (Spine.old r)
  cases j
  · exact ⟨C1, h1⟩
  · exact ⟨C1 + C2, fun z T => (norm_sub_le _ _).trans (add_le_add (h1 z T) (h2 z T))⟩
  · exact ⟨C2 + C3, fun z T => (norm_sub_le _ _).trans (add_le_add (h2 z T) (h3 z T))⟩
  · exact ⟨C3, h3⟩

private theorem scalar_meas (d : Row) (b : Bool) (r : Spine.Rte) : Measurable (Spine.scalar d b r) := by
  have hL := CompactWeights.ofFree_left_measurable d.D.s (freeMeasure d.D)
  have hR := CompactWeights.ofFree_right_measurable d.D.s (freeMeasure d.D)
  have hf := Route.factor_measurable hL hR r
  have hP : TreeTestMeasurable (fun _ : Unit => projectedScalarFactor d.D Spine.left Spine.right 0 1) := by
    intro t
    let _ := clockBorel t
    have h1 := (projectedScalarFactor_cont d.D d.hc Spine.left Spine.right 0 1 t).measurable
    have hs : Measurable (fun p : Unit × clocks t => p.2) := measurable_snd
    have h := h1.comp hs
    exact h
  have hp := times_eval _ hP r.tree
  have h := ((measurable_const (a := Spine.coef d b)).mul hf).mul hp
  exact h

private theorem gates_bound (w : CompactWeights) {A M : ℝ} (hw : w.Bounded A M) (l : List Draw) :
    ∃ C, ∀ σ, ‖(l.map (Draw.gate w σ)).prod‖ ≤ C := by
  have hA := hw.b_nonneg
  induction l with
  | nil => exact ⟨1, fun σ => by simp⟩
  | cons d l ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(1 + (1 + (d.degree : ℝ)) * A) * C, fun σ => ?_⟩
    rw [List.map_cons, List.prod_cons, norm_mul]
    have hg : ‖Draw.gate w σ d‖ ≤ 1 + (1 + (d.degree : ℝ)) * A := by
      unfold Draw.gate
      split_ifs
      · exact d.coeff_norm hw σ
      · rw [norm_zero]; positivity
    exact mul_le_mul hg (hC σ) (norm_nonneg _) (by positivity)

private theorem scalar_bnd (d : Row) (b : Bool) (r : Spine.Rte) :
    ∃ C, ∀ σ, ‖Spine.scalar d b r σ‖ ≤ C := by
  obtain ⟨C, hC⟩ := gates_bound _ (CompactWeights.ofFree_bounded d.D.s (freeMeasure d.D)) r.draws
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC id)
  refine ⟨‖Spine.coef d b‖ * C * 6, fun σ => ?_⟩
  unfold Spine.scalar
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC σ) (norm_nonneg _))
    (projectedScalarFactor_bound _ _ _ _ _ _) (norm_nonneg _) (by positivity)

private theorem phi_meas (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    Measurable (fun p : LongList × Times =>
      Spine.scalar d b r p.2 * Spine.payoff d b r p.1 (r.tree.retimeClocks p.2) j) := by
  have hs : Measurable (fun p : LongList × Times => p.2) := measurable_snd
  have h1 := (scalar_meas d b r).comp hs
  have h2 := times_family_eval _ (payoff_fam d hd b r j) r.tree
  have h := h1.mul h2
  exact h

private theorem phi_bnd (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    ∃ C, 0 ≤ C ∧ ∀ z σ, ‖Spine.scalar d b r σ * Spine.payoff d b r z (r.tree.retimeClocks σ) j‖ ≤ C := by
  obtain ⟨C1, h1⟩ := scalar_bnd d b r
  obtain ⟨C2, h2⟩ := payoff_bnd d hd b r j
  have hC1 : 0 ≤ C1 := (norm_nonneg _).trans (h1 id)
  have hC2 : 0 ≤ C2 := (norm_nonneg _).trans (h2 (0, 0) (r.tree))
  exact ⟨C1 * C2, by positivity, fun z σ => by
    rw [norm_mul]; exact mul_le_mul (h1 σ) (h2 _ _) (norm_nonneg _) hC1⟩

private theorem clockAt_meas (d : Row) (b : Bool) :
    Measurable (fun p : ℝ × LongList => Spine.clockAt d b p.1 p.2) := by
  cases b
  · have hv : Continuous (varianceMap d.D) := by
      rw [← trialClockEquiv_eq d.D d.hc]
      exact (trialClockEquiv d.D d.hc).continuous
    have a1 : Continuous (fun p : ℝ × LongList => ((varianceMap d.D p.2.2 : Level) : ℝ)) :=
      continuous_subtype_val.comp (hv.comp (continuous_snd.comp continuous_snd))
    have a2 : Continuous (fun p : ℝ × LongList => ((varianceMap d.D p.2.1 : Level) : ℝ)) :=
      continuous_subtype_val.comp (hv.comp (continuous_fst.comp continuous_snd))
    have a3 : Continuous (fun p : ℝ × LongList =>
        (1 - p.1) * ((varianceMap d.D p.2.2 : Level) : ℝ) + p.1 * ((varianceMap d.D p.2.1 : Level) : ℝ)) :=
      ((continuous_const.sub continuous_fst).mul a1).add (continuous_fst.mul a2)
    have a4 := (continuous_projIcc (a := (0:ℝ)) (b := 1) (h := zero_le_one)).comp a3
    have a5 := (trialClockEquiv d.D d.hc).symm.continuous.comp a4
    exact a5.measurable
  · exact measurable_snd.fst

private theorem assign_meas (d : Row) (b : Bool) (r : Spine.Rte) :
    Measurable (fun p : ℝ × (Spine.Slots r × (LongList × Level)) =>
      Spine.assign d b p.1 r p.2.1 p.2.2.1 p.2.2.2) := by
  refine measurable_pi_iff.mpr (fun x => ?_)
  unfold Spine.assign
  by_cases h0 : x = Spine.stamp 0
  · simp only [h0, ↓reduceIte]
    exact measurable_snd.snd.fst.snd
  simp only [h0, ↓reduceIte]
  by_cases h1 : x = Spine.stamp 1
  · simp only [h1, ↓reduceIte]
    have hm : Measurable (fun p : ℝ × (Spine.Slots r × (LongList × Level)) => (p.1, p.2.2.1)) :=
      measurable_fst.prodMk measurable_snd.snd.fst
    have h := (clockAt_meas d b).comp hm
    exact h
  simp only [h1, ↓reduceIte]
  by_cases h2 : x = Spine.split r
  · simp only [h2, ↓reduceIte]
    exact measurable_snd.snd.snd
  simp only [h2, ↓reduceIte]
  by_cases h3 : x ∈ Spine.outerSlots r
  · simp only [h3, ↓reduceDIte]
    have hs : Measurable (fun p : ℝ × (Spine.Slots r × (LongList × Level)) => p.2.1) :=
      measurable_snd.fst
    have h := (measurable_pi_apply (⟨x, h3⟩ : ↥(Spine.outerSlots r))).comp hs
    exact h
  simp only [h3, ↓reduceDIte]
  exact measurable_const

private theorem integrand_meas (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    Measurable (fun p : ℝ × (Spine.Slots r × (LongList × Level)) =>
      Spine.integrand d b p.1 r p.2.1 j p.2.2.1 p.2.2.2) := by
  have hm : Measurable (fun p : ℝ × (Spine.Slots r × (LongList × Level)) =>
      (p.2.2.1, Spine.assign d b p.1 r p.2.1 p.2.2.1 p.2.2.2)) :=
    measurable_snd.snd.fst.prodMk (assign_meas d b r)
  have h := (phi_meas d hd b r j).comp hm
  exact h

private theorem slice_meas (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    Measurable (fun p : ℝ × (Spine.Slots r × LongList) => Spine.slice d b p.1 r p.2.1 j p.2.2) := by
  have hI := integrand_meas d hd b r j
  unfold Spine.slice
  by_cases ho : Spine.old r
  · simp only [ho, ↓reduceIte]
    have hm : Measurable (fun p : ℝ × (Spine.Slots r × LongList) => (p.1, (p.2.1, (p.2.2, p.2.2.2)))) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_snd.snd.snd))
    have h := hI.comp hm
    exact h
  · simp only [ho, ↓reduceIte]
    have hm : Measurable (fun q : (ℝ × (Spine.Slots r × LongList)) × Level =>
        (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
    have h := hI.comp hm
    have h2 := h.stronglyMeasurable.integral_prod_right' (ν := freeMeasure d.D)
    exact h2.measurable

private theorem slice_bnd (d : Row) (hd : Spine.Data d) (b : Bool) (r : Spine.Rte) (j : Spine.Stage) :
    ∃ C, 0 ≤ C ∧ ∀ h u z, ‖Spine.slice d b h r u j z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := phi_bnd d hd b r j
  have hm : 0 ≤ (freeMeasure d.D).real univ := measureReal_nonneg
  refine ⟨C * (1 + (freeMeasure d.D).real univ), by positivity, fun h u z => ?_⟩
  unfold Spine.slice
  split_ifs
  · exact (hC _ _).trans (le_mul_of_one_le_right hC0 (by linarith))
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun y => hC _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hC0

private theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hC)

private theorem regular_part (d : Row) (hd : Spine.Data d) (b : Bool) (h : ℝ) (r : Spine.Rte)
    (j : Spine.Stage) :
    (∀ u z, Integrable (Spine.integrand d b h r u j z) (freeMeasure d.D)) ∧
    (∀ z, Integrable (fun u => Spine.slice d b h r u j z) (Spine.auxLaw d r)) ∧
    (∀ u s, Integrable (Spine.slice d b h r u j) (Spine.law d s)) ∧
    ∀ s, Integrable (fun w : Spine.Slots r × LongList => Spine.slice d b h r w.1 j w.2)
      ((Spine.auxLaw d r).prod (Spine.law d s)) := by
  have hI := integrand_meas d hd b r j
  have hS := slice_meas d hd b r j
  obtain ⟨C, _, hC⟩ := phi_bnd d hd b r j
  obtain ⟨C', _, hC'⟩ := slice_bnd d hd b r j
  have hA : IsFiniteMeasure (Spine.auxLaw d r) := by
    unfold Spine.auxLaw
    infer_instance
  refine ⟨fun u z => ?_, fun z => ?_, fun u s => ?_, fun s => ?_⟩
  · have hm : Measurable (fun y : Level => (h, (u, (z, y)))) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hf := hI.comp hm
    exact bounded_integrable hf (fun y => hC _ _)
  · have hm : Measurable (fun u : Spine.Slots r => (h, (u, z))) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hf := hS.comp hm
    exact bounded_integrable hf (fun u => hC' _ _ _)
  · have _ := (hd.bounds s).1
    have hm : Measurable (fun z : LongList => (h, (u, z))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hf := hS.comp hm
    exact bounded_integrable hf (fun z => hC' _ _ _)
  · have _ := (hd.bounds s).1
    have hm : Measurable (fun w : Spine.Slots r × LongList => (h, w)) :=
      measurable_const.prodMk measurable_id
    have hf := hS.comp hm
    exact bounded_integrable hf (fun w => hC' _ _ _)

private theorem list_sum_integrable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (l : List ι)
    (f : ι → α → ℝ) (h : ∀ i ∈ l, Integrable (f i) μ) :
    Integrable (fun x => (l.map fun i => f i x).sum) μ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

private theorem unitLaw_finite : IsFiniteMeasure Spine.unitLaw := by
  unfold Spine.unitLaw
  exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])

private theorem piece_integrable (d : Row) (hd : Spine.Data d) (r : Spine.Rte) :
    Integrable (fun w : ℝ × LongList => Spine.piece d false w.1 r .actual w.2)
      (Spine.unitLaw.prod d.π) := by
  have hU := unitLaw_finite
  have hP : IsFiniteMeasure d.π := (hd.bounds false).1
  have hS := slice_meas d hd false r .actual
  obtain ⟨C', hC'0, hC'⟩ := slice_bnd d hd false r .actual
  have hA : IsFiniteMeasure (Spine.auxLaw d r) := by
    unfold Spine.auxLaw
    infer_instance
  have hA' : SFinite (Spine.auxLaw d r) := by
    unfold Spine.auxLaw
    infer_instance
  have hm : Measurable (fun q : (ℝ × LongList) × Spine.Slots r => (q.1.1, (q.2, q.1.2))) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have h := hS.comp hm
  have h2 := h.stronglyMeasurable.integral_prod_right' (ν := Spine.auxLaw d r)
  refine bounded_integrable (C := C' * (Spine.auxLaw d r).real univ) h2.measurable (fun w => ?_)
  exact norm_integral_le_of_norm_le_const (.of_forall fun u => hC' _ _ _)

private theorem total_integrable (d : Row) (hd : Spine.Data d) :
    Integrable (fun w : ℝ × LongList => Spine.total d false w.1 .actual w.2)
      (Spine.unitLaw.prod d.π) := by
  have key := list_sum_integrable (μ := Spine.unitLaw.prod d.π) Spine.panels
    (fun r (w : ℝ × LongList) => Spine.piece d false w.1 r Spine.Stage.actual w.2)
    (fun r _ => piece_integrable d hd r)
  exact key

public theorem SpineRegular : SKSharp.Long.Spine.RegularStatement := by
  intro d hd
  exact ⟨fun b h _ r _ j => regular_part d hd b h r j, total_integrable d hd⟩

end SKSharp.Long.Proofs
