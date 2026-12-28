module
public import SX.Lower.Statements.Off
import ShortMixedStampedRun
import HeatTwoStampedRun
import PlacementWeight
import ShortMixedSlotLimit
import ShortMixedSlotStamp
import HeatCubicSlotFubini
import HeatCubicRunTransfer
import HeatTwoMovementMeas
import HeatTwoPanelResidualPoint
import PlacementStrictMeasure
import PlacementMultiplicity
import KClockKnot
import KCompactClockGate
import HeatCubicEndpointFamily
import ShortMixedGates
import SitesRestore
import HeatCubicAssignment
import QuantitativeFollowup.AnisotropicRestartLevelContinuity
import HeatCubicTrialFamily
import PlacementCount

namespace SKSharp.Lower.Proofs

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

private theorem hE_cont (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem ap_joint (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N => anchorPredictor D ht x.1 x.2) :=
  npr_joint D ht (centeredDrawOverlap D) (fun _ => measurable_const.sub (hE_cont D).measurable)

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

private theorem clipped_smul {X : Type} {n : ℕ} (A : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (x : X) (T : CompactTree X) (M : Finset X)
    (G : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ) (c : ℝ) :
    c * clippedAnchorNamed A μ s x T M G W = clippedAnchorNamed A μ s x T M (fun a => c * G a) W := by
  unfold clippedAnchorNamed
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · ring

noncomputable section
open SKSharp.Low SKSharp.LowerFork

section Linear
variable {Y : Type}

private theorem adm_zero : Admissible (fun _ : CompactTree Y => (0:ℝ)) :=
  ⟨fun _ => measurable_const, 0, le_rfl, fun _ => by simp⟩

private theorem adm_add {f g : CompactTree Y → ℝ} (hf : Admissible f) (hg : Admissible g) :
    Admissible (fun t => f t + g t) := by
  obtain ⟨C, hC, hfb⟩ := hf.bdd
  obtain ⟨E, hE, hgb⟩ := hg.bdd
  exact ⟨fun t => (hf.meas t).add (hg.meas t), C + E, add_nonneg hC hE,
    fun t => (norm_add_le _ _).trans (add_le_add (hfb t) (hgb t))⟩

private theorem adm_cmul (c : ℝ) {f : CompactTree Y → ℝ} (hf : Admissible f) :
    Admissible (fun t => c * f t) := by
  obtain ⟨C, hC, hfb⟩ := hf.bdd
  exact ⟨fun t => measurable_const.mul (hf.meas t), ‖c‖ * C, mul_nonneg (norm_nonneg _) hC,
    fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hfb t) (norm_nonneg _)⟩

private theorem adm_sum {ι : Type} (S : Finset ι) (F : ι → CompactTree Y → ℝ)
    (hF : ∀ k ∈ S, Admissible (F k)) : Admissible (fun t => ∑ k ∈ S, F k t) := by
  induction S using Finset.induction_on with
  | empty => simpa using (adm_zero (Y := Y))
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact adm_add (hF a (Finset.mem_insert_self _ _))
      (ih (fun k hk => hF k (Finset.mem_insert_of_mem hk)))

end Linear

section Terms
variable {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ) (x : ℝ)

private def flu (V : OffTree s) (w : OffName s → Configuration X.D.N) : ℝ :=
  ∏ m ∈ ({i,j} : Cavity.Labels), markedFluctuation X.D m V w

private def tst (g : (OffName s → Configuration X.D.N) → ℝ) (M : Finset (OffName s))
    (V : OffTree s) (z : Assignment (Configuration X.D.N) M) : ℝ :=
  g (readAssignment z) * flu X s i j V (readAssignment z)

private def clip (M : Finset (OffName s)) (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (V : OffTree s) : ℝ :=
  clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s)) V M
    (tst X s i j g M V) W

private def hit (A : Finset (OffIndex s)) (V : OffTree s) : ℝ :=
  if X.offHits s x i j V = A then 1 else 0

private def gB (A B : Finset (OffIndex s)) (w : OffName s → Configuration X.D.N) : ℝ :=
  X.offCoeff s x A (old w) * ∏ a ∈ A \ B, X.charge (row s) a x (old w)

private def WB (B : Finset (OffIndex s)) (ω : AnisotropicDisorderBrownianSample X.D.N) : ℝ :=
  ∏ a ∈ B, anchorPredictor X.D X.ht.1 (X.offOld s x a) ω / X.widths (row s) a

private theorem mf_bound (m : ℕ) (V : OffTree s) (w : OffName s → Configuration X.D.N) :
    ‖markedFluctuation X.D m V w‖ ≤ 2 := by
  unfold markedFluctuation
  split_ifs
  · simp
  · exact centeredDrawOverlap_bound X.D _ (w (mark m false), w (mark m true))

private theorem flu_bound (V : OffTree s) (w : OffName s → Configuration X.D.N) :
    ‖flu X s i j V w‖ ≤ 2 ^ ({i,j} : Cavity.Labels).card := by
  unfold flu
  rw [norm_prod]
  calc ∏ m ∈ ({i,j} : Cavity.Labels), ‖markedFluctuation X.D m V w‖
      ≤ ∏ _m ∈ ({i,j} : Cavity.Labels), (2:ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun m _ => mf_bound X s m V w)
    _ = _ := Finset.prod_const _

private theorem mf_cont (m : ℕ) (T : CompactShape (OffName s)) (w : OffName s → Configuration X.D.N) :
    Continuous (fun q : clocks T => markedFluctuation X.D m (CompactShape.realize T q) w) := by
  simp only [markedFluctuation, shareLeaf_realize]
  by_cases hs : coincide (mark m false) (mark m true) T
  · simp only [hs, ↓reduceIte]
    exact continuous_const
  · simp only [hs, ↓reduceIte]
    exact continuous_const.sub ((hE_cont X.D).comp (continuous_sharedLevel (mark m false) (mark m true) T))

private theorem flu_cont (T : CompactShape (OffName s)) (w : OffName s → Configuration X.D.N) :
    Continuous (fun q : clocks T => flu X s i j (CompactShape.realize T q) w) :=
  continuous_finsetProd _ (fun m _ => mf_cont X s m T w)

private theorem tst_bound (g : (OffName s → Configuration X.D.N) → ℝ) (M : Finset (OffName s))
    (V : OffTree s) (z : Assignment (Configuration X.D.N) M) :
    ‖tst X s i j g M V z‖ ≤
      (∑ z' : Assignment (Configuration X.D.N) M, ‖g (readAssignment z')‖) *
        2 ^ ({i,j} : Cavity.Labels).card := by
  unfold tst
  rw [norm_mul]
  exact mul_le_mul
    (Finset.single_le_sum (f := fun z' => ‖g (readAssignment z')‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ z))
    (flu_bound X s i j V _) (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

private theorem clip_adm (M : Finset (OffName s)) (g : (OffName s → Configuration X.D.N) → ℝ)
    (W : AnisotropicDisorderBrownianSample X.D.N → ℝ) (hW : Measurable W) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ω, ‖W ω‖ ≤ K) : Admissible (clip X s i j M g W) := by
  constructor
  · intro t
    let _ := clockBorel t
    have hc : Continuous (fun q : clocks t =>
        clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s))
          (CompactShape.realize t q) M (tst X s i j g M (CompactShape.realize t q)) W) :=
      clippedAnchorNamed_cont (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
        (.inl (offL s)) t M (fun q z => tst X s i j g M (CompactShape.realize t q) z)
        (fun z => continuous_const.mul (flu_cont X s i j t _)) W hW hK
    exact hc.measurable
  · have hC : 0 ≤ (∑ z' : Assignment (Configuration X.D.N) M, ‖g (readAssignment z')‖) *
        2 ^ ({i,j} : Cavity.Labels).card :=
      mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg zero_le_two _)
    have hb (V : OffTree s) := clippedAnchorNamed_bound (trialCompleted X.D X.ht.1)
      X.D.profile.val X.D.s (.inl (offL s)) V M (tst X s i j g M V) W hC hK0
      (tst_bound X s i j g M V) hK
    exact ⟨_, mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC hK0), hb⟩

private theorem split_meas (m : ℕ) (T : CompactShape (OffName s)) (c : ClockLevel) :
    MeasurableSet {q : clocks T | c = offSplit (CompactShape.realize T q) m} := by
  let _ := clockBorel T
  have h := (continuous_sharedLevel (markLeft (O := JointName (row s).length) m)
    (markRight m) T).measurable (measurableSet_singleton c)
  convert h using 1
  ext q
  simp [offSplit, eq_comm]

private theorem hit_prod (A : Finset (OffIndex s)) (V : OffTree s) :
    hit X s i j x A V = ∏ a : OffIndex s,
      (if (a ∈ A ↔ (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j))
        then (1:ℝ) else 0) := by
  have hmem (a : OffIndex s) : a ∈ X.offHits s x i j V ↔
      (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j) := by
    simp [Sample.offHits]
  unfold hit
  by_cases h : X.offHits s x i j V = A
  · rw [ite_eq_left h]
    symm
    apply Finset.prod_eq_one
    intro a _
    have hc : (a ∈ A ↔ (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j)) := by
      rw [← hmem, h]
    simp only [hc, ite_true]
  · rw [ite_eq_right h]
    symm
    obtain ⟨a, ha⟩ : ∃ a, ¬ (a ∈ A ↔ a ∈ X.offHits s x i j V) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h (Finset.ext fun a => (hc a).symm)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    have hc : ¬ (a ∈ A ↔ (X.offOld s x a = offSplit V i ∨ X.offOld s x a = offSplit V j)) := by
      rwa [← hmem]
    simp only [hc, ite_false]

private theorem hit_adm (A : Finset (OffIndex s)) : Admissible (hit X s i j x A) := by
  constructor
  · intro t
    simp only [hit_prod]
    apply Finset.measurable_prod
    intro a _
    apply Measurable.ite _ measurable_const measurable_const
    by_cases ha : a ∈ A
    · simp only [ha, true_iff]
      exact (split_meas s i t _).union (split_meas s j t _)
    · simp only [ha, false_iff, not_or]
      exact (split_meas s i t _).compl.inter (split_meas s j t _).compl
  · refine ⟨1, zero_le_one, fun V => ?_⟩
    unfold hit
    split_ifs <;> simp

private theorem WB_meas (B : Finset (OffIndex s)) : Measurable (WB X s x B) :=
  Finset.measurable_prod _ (fun _ _ => (anchorPredictor_measurable X.D X.ht.1 _).div_const _)

private theorem WB_bound (B : Finset (OffIndex s)) (ω : AnisotropicDisorderBrownianSample X.D.N) :
    ‖WB X s x B ω‖ ≤ ∏ a ∈ B, 2 / |X.widths (row s) a| := by
  unfold WB
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro a _
  rw [norm_div, Real.norm_eq_abs (X.widths (row s) a)]
  exact div_le_div_of_nonneg_right (anchorPredictor_bound X.D X.ht.1 _ ω) (abs_nonneg _)

private theorem WB_nonneg (B : Finset (OffIndex s)) : 0 ≤ ∏ a ∈ B, 2 / |X.widths (row s) a| :=
  Finset.prod_nonneg (fun _ _ => div_nonneg zero_le_two (abs_nonneg _))

private def runF (V : OffTree s) : ℝ :=
  scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
    X.offMoment s x i j (X.offHits s x i j V) V

private theorem offMoment_eq (A : Finset (OffIndex s)) (V : OffTree s) :
    X.offMoment s x i j A V = ∑ B ∈ A.powerset,
      (-1:ℝ)^B.card * clip X s i j (active {i,j}) (gB X s x A B) (WB X s x B) V := rfl

private theorem runF_eq (V : OffTree s) :
    runF X s i j x V = scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
      ∑ A : Finset (OffIndex s), hit X s i j x A V * X.offMoment s x i j A V := by
  unfold runF
  congr 1
  unfold hit
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

private theorem runF_adm : Admissible (runF X s i j x) := by
  have h : Admissible (fun V => scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
      ∑ A : Finset (OffIndex s), hit X s i j x A V * ∑ B ∈ A.powerset,
        (-1:ℝ)^B.card * clip X s i j (active {i,j}) (gB X s x A B) (WB X s x B) V) :=
    (scalar_admissible X.Q X.D.profile.val (pair (offL s) (offR s))
      (fun z => (pair_abs _ _ z).le) {i,j}).mul
      (adm_sum _ _ fun A _ => (hit_adm X s i j x A).mul
        (adm_sum _ _ fun B _ => adm_cmul _ (clip_adm X s i j _ _ _ (WB_meas X s x B)
          (WB_nonneg X s B) (WB_bound X s x B))))
  have e : runF X s i j x = fun V => scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} V *
      ∑ A : Finset (OffIndex s), hit X s i j x A V * ∑ B ∈ A.powerset,
        (-1:ℝ)^B.card * clip X s i j (active {i,j}) (gB X s x A B) (WB X s x B) V := by
    funext V
    rw [runF_eq]
    rfl
  rw [e]
  exact h

end Terms

private theorem retime_comb' {X : Type} (g : ClockLevel → ClockLevel) (x y : X)
    (p : ClockLevel) (b : Observations X) :
    (combTree x y p b).retimeClocks g =
      combTree x y (g p) (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.retimeTwig, ih]

private theorem joint_retime {j : ℕ} (y x : JointTimes j) (σ : Times)
    (h₂ : σ y.2 = x.2) (h₁ : ∀ i, σ (y.1 i) = x.1 i) :
    (jointTree y).retimeClocks σ = jointTree x := by
  unfold jointTree
  rw [retime_comb', h₂]
  congr 1
  unfold jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [Function.comp, h₁ i]

private theorem jointPast_fst {k : ℕ} (u : Fin k → Level) :
    (jointPast u).map Prod.fst = List.ofFn u := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

mutual
private theorem shared_tree {α : Type} (x y : α) (T : CompactTree α)
    (h : ¬ T.shareLeaf x y) (hx : x ∈ T.labels) (hy : y ∈ T.labels) :
    T.sharedLevel x y ∈ T.forkNodes := by
  cases T with
  | leaf A => exact absurd (show (CompactTree.leaf A).shareLeaf x y from ⟨hx, hy⟩) h
  | fork q cs =>
    exact shared_forest x y q cs h
termination_by structural T

private theorem shared_forest {α : Type} (x y : α) (q : ClockLevel) (cs : CompactForest α)
    (h : ¬ CompactTree.shareLeafForest x y cs) :
    CompactTree.sharedLevelForest x y q cs ∈ insert q (CompactTree.forestForkNodes cs) := by
  cases cs with
  | nil => exact Finset.mem_insert_self _ _
  | cons t ts =>
    have h' : ¬ t.shareLeaf x y ∧ ¬ CompactTree.shareLeafForest x y ts := by
      simpa only [CompactTree.shareLeafForest, not_or] using h
    unfold CompactTree.sharedLevelForest
    split_ifs with hl
    · have := shared_tree x y t h'.1 hl.1 hl.2
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ this)
    · have := shared_forest x y q ts h'.2
      rcases Finset.mem_insert.mp this with e | e
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ e)
termination_by structural cs
end

private theorem map_if_filter {α : Type} (l : List α) (q : α → Prop)
    [DecidablePred q] (f : α → ℝ) :
    (l.map fun x => if q x then f x else 0).sum =
      ((l.filter fun x => decide (q x)).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : q x <;> simp [h, ih]

section Panel
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}

private structure Base (X : Sample P) (s : History.Word) (x : ℝ) (e : Bool) : Prop where
  pw : (List.ofFn (X.past (row s) x) ++ [X.mark (row s) e x]).Pairwise (· < ·)
  mem : ∀ t ∈ List.ofFn (X.past (row s) x) ++ [X.mark (row s) e x], t ∈ Ioo (0:Level) 1

private theorem base_of {x : ℝ} {e : Bool} (hC : X.Charts) (hs : s.length < X.d)
    (hx : x ∈ X.region) : Base X s x e := by
  have hd : depth (row s) ≤ X.d := by
    unfold depth row
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h := hC.strict (row s) hd e x hx
  exact ⟨h.1, fun t ht => (h.2 t ht).1⟩

private theorem Base.inj {x : ℝ} {e : Bool} (hB : Base X s x e) {a b : OffIndex s}
    (h : X.past (row s) x a = X.past (row s) x b) : a = b := by
  have hmono : ∀ {a b : OffIndex s}, a < b → X.past (row s) x a < X.past (row s) x b :=
    fun h => (List.pairwise_ofFn.mp (List.pairwise_append.mp hB.pw).1) h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (hmono hab).ne
  · exact hab
  · exact absurd h (hmono hab).ne'

private theorem atomless (X : Sample P) : ∀ q, freeMeasure X.D {q} = 0 :=
  trialFree_atomless X.D (SKSharp.Heat.CompactRow.trialVarianceClock_properties X.D X.hc).2.1 X.mass

private instance finFree (X : Sample P) : IsFiniteMeasure (freeMeasure X.D) :=
  parisiFreeMeasure_finite X.D.profile.val X.D.s

variable (B : OffPanel X s i j)

private theorem base_hist : B.base = historyTree (offL s) (offR s) B.p (jointPast B.oldTime) := rfl

private theorem old_ne_pivot (a : OffIndex s) : B.oldTime a ≠ B.p := by
  intro h
  have hu := B.comb.unique
  rw [jointPast_fst] at hu
  exact (List.nodup_cons.mp hu).1 (h ▸ List.mem_ofFn.mpr ⟨a, rfl⟩)

private theorem base_forks (u : ClockLevel) :
    u ∈ B.base.forkNodes ↔ (∃ a, B.oldTime a = u) ∨ u = B.p := by
  rw [base_hist, comb_forks, jointPast_fst, List.mem_ofFn]

private theorem old_fork (a : OffIndex s) : B.oldTime a ∈ B.base.forkNodes :=
  (base_forks B _).mpr (Or.inl ⟨a, rfl⟩)

private theorem pivot_fork : B.p ∈ B.base.forkNodes := (base_forks B _).mpr (Or.inr rfl)

private theorem atEnd_old (e : Bool) (x : ℝ) (σ : Times) (a : OffIndex s) :
    B.atEnd e x σ (B.oldTime a) = σ (B.oldTime a) :=
  Function.update_of_ne (old_ne_pivot B a) _ _

private theorem atEnd_pivot (e : Bool) (x : ℝ) (σ : Times) :
    B.atEnd e x σ B.p = X.offEnd s e x := Function.update_self _ _ _

private theorem base_retime {e : Bool} {x : ℝ} (hx : x ∈ X.region) :
    B.base.retimeClocks (B.atEnd e x (B.γ x)) = jointTree (X.times (row s) e x) := by
  apply joint_retime (B.oldTime, B.p) (X.times (row s) e x)
  · exact atEnd_pivot B e x _
  · intro a
    rw [atEnd_old]
    exact B.past x hx a

private theorem slot_props {R : OffRoute s} (hR : R ∈ routes B.q B.names B.base)
    {u : ClockLevel} (hu : u ∈ R.freeSlots) : u ∉ insert B.q B.base.forkNodes ∧ u ≠ 1 := by
  refine ⟨freeSlots_disjoint B.comb.fresh hR hu, ?_⟩
  intro h1
  obtain ⟨z, hz, hz1⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hu)
  exact B.comb.slots_top z hz (hz1.trans h1)

private theorem runF_share (x : ℝ) {m : ℕ} (hm : m ∈ ({i,j} : Cavity.Labels)) (V : OffTree s)
    (h : V.shareLeaf (markLeft m) (markRight m)) : runF X s i j x V = 0 := by
  have hz (A : Finset (OffIndex s)) : X.offMoment s x i j A V = 0 := by
    unfold Sample.offMoment
    apply Finset.sum_eq_zero
    intro C _
    have hG : (fun z : Assignment (Configuration X.D.N) (active (O := JointName (row s).length) {i,j}) =>
        let w := readAssignment z
        X.offCoeff s x A (old w) * (∏ a ∈ A \ C, X.charge (row s) a x (old w)) *
          ∏ m ∈ ({i,j} : Cavity.Labels), markedFluctuation X.D m V w) = fun _ => 0 := by
      funext z
      have : ∏ m ∈ ({i,j} : Cavity.Labels), markedFluctuation X.D m V (readAssignment z) = 0 :=
        Finset.prod_eq_zero hm (by
          unfold markedFluctuation
          simp only [markLeft, markRight] at h
          simp [h])
      simp only [this, mul_zero]
    rw [hG]
    unfold clippedAnchorNamed
    split_ifs <;> simp
  unfold runF
  rw [hz, mul_zero]

private theorem panel_share (x : ℝ) (w : CompactWeights) (R : OffRoute s) {m : ℕ}
    (hm : m ∈ ({i,j} : Cavity.Labels)) (h : R.tree.shareLeaf (markLeft m) (markRight m)) (σ : Times) :
    integrateSlots w.free (R.panel w (runF X s i j x)) R.freeSlots σ = 0 := by
  have hP (τ : Times) : R.panel w (runF X s i j x) τ = 0 := by
    rw [Route.panel, runF_share x hm _ ((CompactTree.retime_shareLeaf τ _ _ _).mpr h), mul_zero]
  rw [funext hP]
  generalize R.freeSlots = L
  induction L generalizing σ with
  | nil => rfl
  | cons u L ih => simp only [integrateSlots, ih, integral_zero]

private theorem gate_stamp (x : ℝ) (w : CompactWeights) (R : OffRoute s) (p : Level) (σ : Times) :
    let v := integrateSlots w.free (R.panel w (runF X s i j x)) R.freeSlots σ
    clockGateProduct (hardClockGate p) (offGates _ i j) R.tree * v =
      if OffPair R.tree p {i,j} then v else 0 := by
  intro v
  by_cases hs : ∀ m ∈ ({i,j} : Cavity.Labels), ¬R.tree.shareLeaf (markLeft m) (markRight m)
  · have hi := hs i (Finset.mem_insert_self ..)
    have hj := hs j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have e : OffPair R.tree p {i,j} ↔ R.tree.sharedLevel (markLeft i) (markRight i) ≠ p ∧
        R.tree.sharedLevel (markLeft j) (markRight j) ≠ p := by
      simp [OffPair, hi, hj]
    simp only [offGates, clockGateProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      off_gate_single hi, off_gate_single hj, e]
    by_cases h₁ : R.tree.sharedLevel (markLeft i) (markRight i) = p <;>
      by_cases h₂ : R.tree.sharedLevel (markLeft j) (markRight j) = p <;> simp [h₁, h₂]
  push Not at hs
  obtain ⟨m, hm, h⟩ := hs
  have hv : v = 0 := panel_share x w R hm h σ
  rw [hv, mul_zero, ite_self]

private theorem mark_labels {R : OffRoute s} (hR : R ∈ routes B.q B.names B.base) {m : ℕ}
    (hm : m ∈ ({i,j} : Cavity.Labels)) (b : Bool) : mark m b ∈ R.tree.labels := by
  rw [B.comb.route_labels hR]
  exact Finset.mem_val.mpr ((active_mark _ _ b).mpr hm)

private theorem route_value (hC : X.Charts) (hs : s.length < X.d) {x : ℝ} (hx : x ∈ X.region)
    (e : Bool) {R : OffRoute s} (hR : R ∈ routes B.q B.names B.base)
    (hoff : OffPair R.tree B.p {i,j}) :
    integrateSlots (freeMeasure X.D) (R.panel (CompactWeights.ofFree X.D.s (freeMeasure X.D))
      (runF X s i j x)) R.freeSlots (B.atEnd e x (B.γ x)) = B.read R (B.term R e) x := by
  let ν := freeMeasure X.D
  let w := CompactWeights.ofFree X.D.s ν
  let σ0 := B.atEnd e x (B.γ x)
  have hA : Assigned (offL s) (offR s) B.p B.q (jointPast B.oldTime) σ0 := B.assigned x hx e
  have hBase : Base X s x e := base_of hC hs hx
  let H : Times → ℝ := fun τ => if StrictAt 0 (R.tree.retimeClocks τ) then
    panelCoefficient X.D X.Q (offL s) (offR s) {i,j} R τ *
      X.offMoment s x i j (B.hits R) (R.tree.retimeClocks τ) else 0
  have hpl : B.p ∉ R.freeSlots := fun h => (slot_props B hR h).1
    (Finset.mem_insert_of_mem (pivot_fork B))
  have hT : B.read R (B.term R e) x = integrateSlots ν H R.freeSlots σ0 :=
    integrateSlots_update ν H R.freeSlots hpl (X.offEnd s e x) (B.γ x)
  rw [hT]
  apply SlotsAE.integrateSlots_congr
  let Inv : Times → Prop := fun τ => ∀ u ∈ insert 1 (insert B.q B.base.forkNodes), τ u = σ0 u
  have hInv : SlotsAE ν Inv R.freeSlots σ0 := by
    refine SlotsAE.if_invariant R.freeSlots σ0 Inv (fun _ _ => rfl) ?_
    intro u hu τ r hτ v hv
    have hne : v ≠ u := by
      intro hvu
      subst hvu
      rcases Finset.mem_insert.mp hv with h1 | h1
      · exact (slot_props B hR hu).2 h1
      · exact (slot_props B hR hu).1 h1
    rw [Function.update_of_ne hne]
    exact hτ v hv
  have hAv : SlotsAE ν (fun τ => ∀ a ∈ (Finset.univ : Finset (OffIndex s)).toList, ∀ m ∈ [i, j],
      offSplit R.tree m ∈ R.freeSlots → τ (offSplit R.tree m) ≠ X.offOld s x a) R.freeSlots σ0 := by
    refine SlotsAE.forall_list _ R.freeSlots σ0 _ (fun a _ => ?_)
    refine SlotsAE.forall_list _ R.freeSlots σ0 _ (fun m _ => ?_)
    by_cases hm : offSplit R.tree m ∈ R.freeSlots
    · exact SlotsAE.mono R.freeSlots σ0 (SlotsAE.avoid_fixed (atomless X) R.freeSlots σ0 _
        (X.offOld s x a) hm) (fun τ h _ => h)
    · exact SlotsAE.if_invariant R.freeSlots σ0 _ (fun h => absurd h hm)
        (fun _ _ _ _ _ h => absurd h hm)
  refine SlotsAE.mono R.freeSlots σ0 (SlotsAE.and R.freeSlots σ0 hInv hAv) ?_
  rintro τ ⟨hI, hV⟩
  have hq : τ B.q = 0 := (hI B.q (by simp)).trans hA.start
  have h1 : τ 1 = 1 := (hI 1 (by simp)).trans hA.top
  have hbase : B.base.retimeClocks τ = B.base.retimeClocks σ0 :=
    CompactTree.retime_congr_forkNodes _ _ _ (fun r hr => hI r (by simp [hr]))
  have ho : StrictAt (τ B.q) (B.base.retimeClocks τ) := by
    rw [hq, hbase]
    exact hA.strict
  have hold (a : OffIndex s) : τ (B.oldTime a) = X.offOld s x a := by
    rw [hI _ (by simp [old_fork B a])]
    exact (atEnd_old B e x _ a).trans (B.past x hx a)
  have key (a : OffIndex s) {m : ℕ} (hm : m ∈ ({i,j} : Cavity.Labels)) :
      X.offOld s x a = τ (offSplit R.tree m) ↔ B.oldTime a = offSplit R.tree m := by
    constructor
    · intro heq
      by_contra hne
      have hfork : offSplit R.tree m ∈ R.tree.forkNodes :=
        shared_tree _ _ R.tree (hoff m hm).1 (mark_labels B hR hm false) (mark_labels B hR hm true)
      rcases (route_has_slot hR _).mp hfork with hsl | hbf
      · have hm' : m ∈ [i, j] := by
          rcases Finset.mem_insert.mp hm with h | h
          · simp [h]
          · simp [Finset.mem_singleton.mp h]
        exact hV a (Finset.mem_toList.mpr (Finset.mem_univ a)) m hm' hsl heq.symm
      · rcases (base_forks B _).mp hbf with ⟨b, hb⟩ | hp
        · have hτb : τ (offSplit R.tree m) = X.offOld s x b := by rw [← hb]; exact hold b
          have hab : a = b := hBase.inj (heq.trans hτb)
          exact hne (hab ▸ hb)
        · exact (hoff m hm).2 hp
    · intro heq
      rw [← heq]
      exact (hold a).symm
  have hsplit (m : ℕ) : offSplit (R.tree.retimeClocks τ) m = τ (offSplit R.tree m) :=
    CompactTree.retime_sharedLevel τ h1 _ _ _
  have hhits : X.offHits s x i j (R.tree.retimeClocks τ) = B.hits R := by
    ext a
    simp only [Sample.offHits, OffPanel.hits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hsplit]
    rw [key a (Finset.mem_insert_self _ _), key a (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  rw [panel_eq w (runF X s i j x) hR τ ho, hq]
  simp only [H]
  split_ifs
  · rw [runF, hhits]
    unfold panelCoefficient
    ring
  · rfl

private theorem decomp (hC : X.Charts) (hs : s.length < X.d) (e : Bool) {x : ℝ}
    (hx : x ∈ X.region) :
    X.offRun s i j e x = (B.list.map fun R => B.read R (B.term R e) x).sum := by
  let ν := freeMeasure X.D
  let w := CompactWeights.ofFree X.D.s ν
  let σ0 := B.atEnd e x (B.γ x)
  have hA : Assigned (offL s) (offR s) B.p B.q (jointPast B.oldTime) σ0 := B.assigned x hx e
  have h0 : σ0 B.q = 0 := hA.start
  have hp : σ0 B.p = X.offEnd s e x := atEnd_pivot B e x _
  have hrun : X.offRun s i j e x = (B.base.retimeClocks σ0).run w (σ0 B.q) (B.names.map Prod.fst)
      (fun U => clockGateProduct (hardClockGate (σ0 B.p)) (offGates _ i j) U * runF X s i j x U) := by
    rw [base_retime B hx, h0, B.comb.tags_eq, hp]
    rfl
  have hF : TreeTestMeasurable (fun _ : Unit => runF X s i j x) :=
    fun t => ((runF_adm X s i j x).meas t).comp measurable_snd
  obtain ⟨C, hC0, hCb⟩ := (runF_adm X s i j x).bdd
  have : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure X.D))
  rw [hrun, run_eq_stamped w (atomless X) (CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D))
    (CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D))
    (CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D))
    B.q B.names B.base B.comb.fresh σ0 hA.top B.p history_pivot B.comb.fresh_top hA.unique
    (offGates _ i j) (runF X s i j x) hF C hC0 hCb]
  unfold stampedRun
  have hg := fun R : OffRoute s => gate_stamp (X := X) (i := i) (j := j) x w R B.p σ0
  simp only at hg
  simp_rw [hg]
  rw [map_if_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  obtain ⟨hr, hoff⟩ := List.mem_filter.mp hR
  exact route_value B hC hs hx e hr (of_decide_eq_true hoff)

end Panel

section Region
variable {P : Parameters} (X : Sample P)

private def ind (x : ℝ) : ℝ := X.region.indicator (fun _ => (1:ℝ)) x

private theorem region_meas : MeasurableSet X.region :=
  LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η

private theorem indicator_eq {α : Type} (f : ℝ → α → ℝ) (x : ℝ) (σ : α) :
    X.region.indicator f x σ = ind X x * f x σ := by
  unfold ind
  by_cases hx : x ∈ X.region
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private theorem indicator_eq' (f : ℝ → ℝ) (x : ℝ) :
    X.region.indicator f x = ind X x * f x := by
  unfold ind
  by_cases hx : x ∈ X.region
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private def IM (f : ℝ → ℝ) : Prop := Measurable (fun x => ind X x * f x)

private theorem IM_of_meas {f : ℝ → ℝ} (hf : Measurable f) : IM X f := by
  have h : (fun x => ind X x * f x) = X.region.indicator f := by
    funext x; rw [indicator_eq']
  unfold IM
  rw [h]
  exact hf.indicator (region_meas X)

private theorem IM_mul_meas {f g : ℝ → ℝ} (hf : IM X f) (hg : Measurable g) :
    IM X (fun x => f x * g x) := by
  have h : (fun x => ind X x * (f x * g x)) = fun x => (ind X x * f x) * g x := by
    funext x; ring
  unfold IM
  rw [h]
  exact hf.mul hg

private theorem IM_sub {f g : ℝ → ℝ} (hf : IM X f) (hg : IM X g) : IM X (fun x => f x - g x) := by
  have h : (fun x => ind X x * (f x - g x)) = fun x => ind X x * f x - ind X x * g x := by
    funext x; ring
  unfold IM
  rw [h]
  exact hf.sub hg

private theorem ind_sq (x : ℝ) : ind X x * ind X x = ind X x := by
  unfold ind
  by_cases hx : x ∈ X.region
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private theorem IM_mul {f g : ℝ → ℝ} (hf : IM X f) (hg : IM X g) : IM X (fun x => f x * g x) := by
  have h : (fun x => ind X x * (f x * g x)) = fun x => (ind X x * f x) * (ind X x * g x) := by
    funext x
    calc ind X x * (f x * g x) = (ind X x * ind X x) * (f x * g x) := by rw [ind_sq]
      _ = _ := by ring
  unfold IM
  rw [h]
  exact hf.mul hg

private theorem IM_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ k ∈ S, IM X (f k)) :
    IM X (fun x => ∑ k ∈ S, f k x) := by
  have h : (fun x => ind X x * ∑ k ∈ S, f k x) = fun x => ∑ k ∈ S, ind X x * f k x := by
    funext x; rw [Finset.mul_sum]
  unfold IM
  rw [h]
  exact Finset.measurable_sum _ hf

private theorem IM_test (hC : X.Charts) (t : History.Word) (ht : depth t ≤ X.d)
    (w : JointName t.length → Configuration X.D.N) : IM X (fun x => X.test t x w) := by
  have h : (fun x => ind X x * X.test t x w) = X.region.piecewise (fun x => X.test t x w) (fun _ => 0) := by
    funext x
    unfold ind
    by_cases hx : x ∈ X.region
    · simp [Set.indicator_of_mem hx, Set.piecewise_eq_of_mem _ _ _ hx]
    · simp [Set.indicator_of_notMem hx, Set.piecewise_eq_of_notMem _ _ _ hx]
  unfold IM
  rw [h]
  exact ContinuousOn.measurable_piecewise (hC.continuous t ht w) continuousOn_const (region_meas X)

private theorem eso_meas (u : ℝ) : Measurable (fun x => expectedSelfOverlap X.D (translatedMark u x)) :=
  (hE_cont X.D).measurable.comp (translatedMark_measurable u)

private theorem avg_eq (t : History.Word) (e : Bool) (x : ℝ)
    (w0 : JointName (e :: t).length → Configuration X.D.N) :
    X.average t e x (X.extend t e x (X.test t x)) =
      X.test t x (Sample.prev w0) * ((overlap X.D.N (w0 (some (Fin.last t.length),false))
        (w0 (some (Fin.last t.length),true)) - expectedSelfOverlap X.D (X.mark t e x)) / X.width t) -
        X.test (e :: t) x w0 := by
  have h : X.test (e :: t) x w0 = X.extend t e x (X.test t x) w0 -
      X.average t e x (X.extend t e x (X.test t x)) := rfl
  rw [h]
  unfold Sample.extend
  ring

private theorem IM_avg (hC : X.Charts) (t : History.Word) (e : Bool) (ht : depth (e :: t) ≤ X.d) :
    IM X (fun x => X.average t e x (X.extend t e x (X.test t x))) := by
  let w0 : JointName (e :: t).length → Configuration X.D.N := fun _ _ => false
  have ht' : depth t ≤ X.d := by
    unfold depth at ht ⊢
    simp only [List.length_cons] at ht
    omega
  have hk : Measurable (fun x => (overlap X.D.N (w0 (some (Fin.last t.length),false))
        (w0 (some (Fin.last t.length),true)) - expectedSelfOverlap X.D (translatedMark (X.offset t e) x)) /
          X.width t) :=
    (measurable_const.sub (eso_meas X (X.offset t e))).div_const _
  have h := IM_sub X (IM_mul_meas X (IM_test X hC t ht' (Sample.prev w0)) hk)
    (IM_test X hC (e :: t) ht w0)
  have e1 : (fun x => X.average t e x (X.extend t e x (X.test t x))) = fun x =>
      X.test t x (Sample.prev w0) * ((overlap X.D.N (w0 (some (Fin.last t.length),false))
        (w0 (some (Fin.last t.length),true)) - expectedSelfOverlap X.D (translatedMark (X.offset t e) x)) /
          X.width t) - X.test (e :: t) x w0 := by
    funext x
    exact avg_eq X t e x w0
  rw [e1]
  exact h

private theorem IM_offPoly (hC : X.Charts) : ∀ (t : History.Word), depth t ≤ X.d →
    ∀ v : ℝ → Fin t.length → ℝ, (∀ a, Measurable (fun x => v x a)) →
      IM X (fun x => X.offPoly t x (v x))
  | [], _, _, _ => by
    simp only [Sample.offPoly]
    exact IM_of_meas X measurable_const
  | e :: t, ht, v, hv => by
    have ht' : depth t ≤ X.d := by
      unfold depth at ht ⊢
      simp only [List.length_cons] at ht
      omega
    simp only [Sample.offPoly]
    exact IM_sub X (IM_mul_meas X (IM_offPoly hC t ht' (fun x a => v x a.castSucc)
      (fun a => hv a.castSucc)) (hv _)) (IM_avg X hC t e ht)

private theorem charge_meas (t : History.Word) (a : Fin t.length)
    (w : JointName t.length → Configuration X.D.N) : Measurable (fun x => X.charge t a x w) :=
  (measurable_const.sub (eso_meas X (X.offsets t a))).div_const _

private theorem charge_bound (t : History.Word) (a : Fin t.length) (x : ℝ)
    (w : JointName t.length → Configuration X.D.N) :
    |X.charge t a x w| ≤ 2 / |X.widths t a| := by
  unfold Sample.charge
  rw [abs_div]
  exact div_le_div_of_nonneg_right
    (by simpa [Real.norm_eq_abs, centeredDrawOverlap] using
      centeredDrawOverlap_bound X.D (X.past t x a) (w (some a,false), w (some a,true)))
    (abs_nonneg _)

private theorem offPoly_bound (hC : X.Charts) (V : ℝ) (hV : 0 ≤ V) : ∀ (t : History.Word),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (v : Fin t.length → ℝ), (∀ a, |v a| ≤ V) → |X.offPoly t x v| ≤ C
  | [] => ⟨1, zero_le_one, fun x v _ => by simp [Sample.offPoly]⟩
  | e :: t => by
    obtain ⟨C, hC0, hCb⟩ := offPoly_bound hC V hV t
    obtain ⟨M, hM⟩ := hC.bounded t
    obtain ⟨M', hM'⟩ := hC.bounded (e :: t)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (fun _ _ => false))
    have hM0' : 0 ≤ M' := (abs_nonneg _).trans (hM' 0 (fun _ _ => false))
    refine ⟨C * V + (M * (2 / |X.width t|) + M'), by positivity, fun x v hv => ?_⟩
    let w0 : JointName (e :: t).length → Configuration X.D.N := fun _ _ => false
    have havg : |X.average t e x (X.extend t e x (X.test t x))| ≤ M * (2 / |X.width t|) + M' := by
      rw [avg_eq X t e x w0]
      refine (abs_sub _ _).trans (add_le_add ?_ (hM' x w0))
      rw [abs_mul]
      refine mul_le_mul (hM x _) ?_ (abs_nonneg _) hM0
      rw [abs_div]
      exact div_le_div_of_nonneg_right
        (by simpa [Real.norm_eq_abs, centeredDrawOverlap] using
          centeredDrawOverlap_bound X.D (X.mark t e x) (w0 (some (Fin.last t.length),false),
            w0 (some (Fin.last t.length),true)))
        (abs_nonneg _)
    simp only [Sample.offPoly]
    refine (abs_sub _ _).trans (add_le_add ?_ havg)
    rw [abs_mul]
    exact mul_le_mul (hCb x _ (fun a => hv _)) (hv _) (abs_nonneg _) hC0

end Region

section Value
variable {P : Parameters} (X : Sample P) (s : History.Word) (i j : ℕ)

private theorem depth_row (hs : s.length < X.d) : depth (row s) ≤ X.d := by
  unfold depth row
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem IM_cmul (c : ℝ) {f : ℝ → ℝ} (hf : IM X f) : IM X (fun x => c * f x) := by
  have h : (fun x => ind X x * (c * f x)) = fun x => c * (ind X x * f x) := by
    funext x; ring
  unfold IM
  rw [h]
  exact measurable_const.mul hf

private theorem IM_gB (hC : X.Charts) (hs : s.length < X.d) (A B : Finset (OffIndex s))
    (w : OffName s → Configuration X.D.N) : IM X (fun x => gB X s x A B w) := by
  unfold gB Sample.offCoeff
  refine IM_mul_meas X (IM_sum X _ _ fun C _ => IM_cmul X _ (IM_offPoly X hC (row s) (depth_row X s hs)
    _ fun a => ?_)) (Finset.measurable_prod _ fun a _ => charge_meas X _ a _)
  by_cases ha : a ∈ A
  · simp only [ha, ↓reduceIte]
    exact measurable_const
  · simp only [ha, ↓reduceIte]
    exact charge_meas X _ a _

private theorem gB_bound (hC : X.Charts) (A B : Finset (OffIndex s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x w, |gB X s x A B w| ≤ K := by
  let V : ℝ := 1 + ∑ a : OffIndex s, 2 / |X.widths (row s) a|
  have hS : 0 ≤ ∑ a : OffIndex s, 2 / |X.widths (row s) a| :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_two (abs_nonneg _)
  have hV : 0 ≤ V := by positivity
  obtain ⟨C, hC0, hCb⟩ := offPoly_bound X hC V hV (row s)
  refine ⟨((A.powerset.card : ℝ) * C) * ∏ a ∈ A \ B, 2 / |X.widths (row s) a|,
    by positivity, fun x w => ?_⟩
  unfold gB Sample.offCoeff
  rw [abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun D _ => ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine hCb x _ fun a => ?_
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      by_cases hd : a ∈ D <;> simp only [hd, ↓reduceIte] <;> simp [V] <;> linarith
    · simp only [ha, ↓reduceIte]
      refine (charge_bound X _ a x _).trans ?_
      have := Finset.single_le_sum (f := fun a : OffIndex s => 2 / |X.widths (row s) a|)
        (fun _ _ => div_nonneg zero_le_two (abs_nonneg _)) (Finset.mem_univ a)
      simp only [V]
      linarith
  · rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => charge_bound X _ a x _

private def vfam (A : Finset (OffIndex s)) (x : ℝ) (T : OffTree s) : ℝ :=
  ∑ B ∈ A.powerset, (-1:ℝ)^B.card *
    clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s)) T
      (active {i,j}) (fun z => ind X x * tst X s i j (gB X s x A B) (active {i,j}) T z) (WB X s x B)

private theorem vfam_eq (A : Finset (OffIndex s)) (x : ℝ) (T : OffTree s) :
    ind X x * X.offMoment s x i j A T = vfam X s i j A x T := by
  rw [offMoment_eq, Finset.mul_sum]
  unfold vfam
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold clip
  rw [← clipped_smul]
  ring

private theorem vfam_meas (hC : X.Charts) (hs : s.length < X.d) (A : Finset (OffIndex s)) :
    TreeTestMeasurable (vfam X s i j A) := by
  intro t
  simp only [vfam]
  refine Finset.measurable_sum _ fun B _ => measurable_const.mul ?_
  have hW : Measurable (fun p : ℝ × AnisotropicDisorderBrownianSample X.D.N => WB X s p.1 B p.2) := by
    have : Measurable (fun p : ℝ × AnisotropicDisorderBrownianSample X.D.N =>
        ∏ a ∈ B, anchorPredictor X.D X.ht.1 (translatedMark (X.offsets (row s) a) p.1) p.2 /
          X.widths (row s) a) :=
      Finset.measurable_prod _ fun a _ => ((ap_joint X.D X.ht.1).comp
        (((translatedMark_measurable _).comp measurable_fst).prodMk measurable_snd)).div_const _
    exact this
  have hfam := can_family (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s))
    (active {i,j}) (fun z T a => ind X z * tst X s i j (gB X s z A B) (active {i,j}) T a)
    (fun z a t => continuous_const.mul (continuous_const.mul (flu_cont X s i j t _)))
    (fun T a => by
      have h := IM_gB X s hC hs A B (readAssignment a)
      have h2 : (fun z => ind X z * tst X s i j (gB X s z A B) (active {i,j}) T a) =
          fun z => (ind X z * gB X s z A B (readAssignment a)) * flu X s i j T (readAssignment a) := by
        funext z; unfold tst; ring
      rw [h2]
      exact h.mul_const _)
    (fun z => WB X s z B) hW (fun z ω => WB_bound X s z B ω)
  exact hfam t

private theorem ind_bound (x : ℝ) : |ind X x| ≤ 1 := by
  unfold ind
  by_cases hx : x ∈ X.region
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

set_option maxHeartbeats 1000000 in
private theorem vfam_bound (hC : X.Charts) (A : Finset (OffIndex s)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x T, |vfam X s i j A x T| ≤ L := by
  choose K hK0 hK using gB_bound X s hC A
  have key : ∀ B : Finset (OffIndex s), ∃ L : ℝ, 0 ≤ L ∧ ∀ x T,
      |clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s)) T
        (active {i,j}) (fun z => ind X x * tst X s i j (gB X s x A B) (active {i,j}) T z)
        (WB X s x B)| ≤ L := by
    intro B
    have hb := fun (x : ℝ) (T : OffTree s) => clippedAnchorNamed_bound (trialCompleted X.D X.ht.1)
      X.D.profile.val X.D.s (.inl (offL s)) T (active {i,j})
      (fun z => ind X x * tst X s i j (gB X s x A B) (active {i,j}) T z) (WB X s x B)
      (C := K B * 2 ^ ({i,j} : Cavity.Labels).card) (by have := hK0 B; positivity) (WB_nonneg X s B)
      (fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (ind_bound X x)).trans ?_
        unfold tst
        rw [abs_mul]
        exact mul_le_mul (hK B x _) (by simpa [Real.norm_eq_abs] using flu_bound X s i j T _)
          (abs_nonneg _) (hK0 B))
      (fun ω => WB_bound X s x B ω)
    exact ⟨_, (abs_nonneg _).trans (le_of_eq_of_le (Real.norm_eq_abs _).symm (hb 0 (.leaf 0))),
      fun x T => le_of_eq_of_le (Real.norm_eq_abs _).symm (hb x T)⟩
  choose L hL0 hL using key
  refine ⟨∑ B ∈ A.powerset, L B, Finset.sum_nonneg fun B _ => hL0 B, fun x T => ?_⟩
  unfold vfam
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hL B x T

end Value

section Reg
variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ} (B : OffPanel X s i j)

private theorem atEnd_meas (e : Bool) : Measurable (fun p : ℝ × Times => B.atEnd e p.1 p.2) := by
  refine Measurable.of_eval fun u => ?_
  by_cases hu : u = B.p
  · subst hu
    simp only [OffPanel.atEnd, Function.update_self]
    exact (translatedMark_measurable _).comp measurable_fst
  · simp only [OffPanel.atEnd, Function.update_of_ne hu]
    exact (measurable_pi_apply u).comp measurable_snd

private theorem ordered_meas (R : OffRoute s) (e : Bool) :
    MeasurableSet {p : ℝ × Times | B.ordered R e p.1 p.2} :=
  atEnd_meas B e (measurableSet_strict_zero R.tree)

private theorem factor_meas (R : OffRoute s) (e : Bool) :
    Measurable (fun p : ℝ × Times => B.factor R e p.1 p.2) :=
  (panelCoefficient_measurable X.D X.Q (offL s) (offR s) {i,j} R).comp (atEnd_meas B e)

private theorem ivalue_meas (hC : X.Charts) (hs : s.length < X.d) (R : OffRoute s) (e : Bool) :
    Measurable (fun p : ℝ × Times => ind X p.1 * B.value R e p.1 p.2) := by
  have h := (times_family_eval (vfam X s i j (B.hits R)) (vfam_meas X s i j hC hs (B.hits R))
    R.tree).comp (measurable_fst.prodMk (atEnd_meas B e))
  have e1 : (fun p : ℝ × Times => ind X p.1 * B.value R e p.1 p.2) =
      fun p => vfam X s i j (B.hits R) p.1 (R.tree.retimeClocks (B.atEnd e p.1 p.2)) := by
    funext p
    exact vfam_eq X s i j _ _ _
  rw [e1]
  exact h

private theorem value_bound (hC : X.Charts) (R : OffRoute s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e, ∀ x ∈ X.region, ∀ σ, |B.value R e x σ| ≤ L := by
  obtain ⟨L, hL0, hL⟩ := vfam_bound X s i j hC (B.hits R)
  refine ⟨L, hL0, fun e x hx σ => ?_⟩
  have h1 : ind X x = 1 := by simp [ind, Set.indicator_of_mem hx]
  have := hL x (R.tree.retimeClocks (B.atEnd e x σ))
  rw [← vfam_eq, h1, one_mul] at this
  exact this

private theorem factor_bound {R : OffRoute s} (hR : R ∈ routes B.q B.names B.base) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e x σ, |B.factor R e x σ| ≤ L := by
  have h := fun γ => panelCoefficient_cap X.D X.Q (offL s) (offR s) {i,j} hR γ
  refine ⟨_, (abs_nonneg _).trans (h (fun u => u)), fun e x σ => h _⟩

private theorem term_reg (hC : X.Charts) (hs : s.length < X.d) {R : OffRoute s}
    (hR : R ∈ routes B.q B.names B.base) (e : Bool) :
    Measurable (Function.uncurry (fun x => X.region.indicator (B.term R e) x)) ∧
      ∃ L : ℝ, ∀ x ∈ X.region, ∀ σ, |B.term R e x σ| ≤ L := by
  obtain ⟨Lv, hLv0, hLv⟩ := value_bound B hC R
  obtain ⟨Lf, hLf0, hLf⟩ := factor_bound B hR
  refine ⟨?_, Lf * Lv, fun x hx σ => ?_⟩
  · have e1 : Function.uncurry (fun x => X.region.indicator (B.term R e) x) = fun p =>
        if B.ordered R e p.1 p.2 then B.factor R e p.1 p.2 * (ind X p.1 * B.value R e p.1 p.2)
        else 0 := by
      funext p
      show X.region.indicator (B.term R e) p.1 p.2 = _
      rw [indicator_eq]
      unfold OffPanel.term
      split_ifs <;> ring
    rw [e1]
    exact Measurable.ite (ordered_meas B R e) ((factor_meas B R e).mul (ivalue_meas B hC hs R e))
      measurable_const
  · unfold OffPanel.term
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hLf e x σ) (hLv e x hx σ) (abs_nonneg _) hLf0
    · simp only [abs_zero]
      positivity

private theorem move_reg (hC : X.Charts) (hs : s.length < X.d) {R : OffRoute s}
    (hR : R ∈ routes B.q B.names B.base) :
    Measurable (Function.uncurry (fun x => X.region.indicator (B.move R) x)) ∧
      ∃ L : ℝ, ∀ x ∈ X.region, ∀ σ, |B.move R x σ| ≤ L := by
  obtain ⟨Lv, hLv0, hLv⟩ := value_bound B hC R
  obtain ⟨Lf, hLf0, hLf⟩ := factor_bound B hR
  refine ⟨?_, Lf * (Lv + Lv), fun x hx σ => ?_⟩
  · have e1 : Function.uncurry (fun x => X.region.indicator (B.move R) x) = fun p =>
        if B.ordered R false p.1 p.2 ∧ B.ordered R true p.1 p.2 then
          B.factor R true p.1 p.2 * (ind X p.1 * B.value R true p.1 p.2 -
            ind X p.1 * B.value R false p.1 p.2)
        else 0 := by
      funext p
      show X.region.indicator (B.move R) p.1 p.2 = _
      rw [indicator_eq]
      unfold OffPanel.move
      split_ifs <;> ring
    rw [e1]
    exact Measurable.ite ((ordered_meas B R false).inter (ordered_meas B R true))
      ((factor_meas B R true).mul ((ivalue_meas B hC hs R true).sub (ivalue_meas B hC hs R false)))
      measurable_const
  · unfold OffPanel.move
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hLf true x σ) ((abs_sub _ _).trans (add_le_add (hLv true x hx σ)
        (hLv false x hx σ))) (abs_nonneg _) hLf0
    · simp only [abs_zero]
      positivity

private theorem read_integrable (hG : IsFiniteMeasure X.χ) (R : OffRoute s) (f : ℝ → Times → ℝ)
    (hm : Measurable (Function.uncurry (fun x => X.region.indicator f x)))
    (L : ℝ) (hL : ∀ x ∈ X.region, ∀ σ, |f x σ| ≤ L) : Integrable (B.read R f) X.χ := by
  let ν := freeMeasure X.D
  let F := Function.uncurry (fun x => X.region.indicator f x)
  let g : ℝ → ℝ := fun x => integrateSlots ν (fun τ => F (x, τ)) R.freeSlots (B.γ x)
  have hg : Measurable g :=
    (measurable_integrateSlots_family ν R.freeSlots F hm).comp (measurable_id.prodMk B.meas)
  have hFb : ∀ x σ, ‖F (x, σ)‖ ≤ max L 0 := by
    intro x σ
    show ‖X.region.indicator f x σ‖ ≤ _
    by_cases hx : x ∈ X.region
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact (hL x hx σ).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]
      simp
  have hgb : ∀ x, ‖g x‖ ≤ ν.real univ ^ R.freeSlots.length * max L 0 := fun x =>
    integrateSlots_norm_le ν R.freeSlots (fun τ => F (x, τ)) (le_max_right _ _) (hFb x) (B.γ x)
  refine (Integrable.of_bound hg.aestronglyMeasurable _ (.of_forall hgb)).congr ?_
  filter_upwards [ae_restrict_mem (region_meas X)] with x hx
  show integrateSlots ν (fun τ => X.region.indicator f x τ) R.freeSlots (B.γ x) =
    integrateSlots ν (f x) R.freeSlots (B.γ x)
  rw [Set.indicator_of_mem hx]

end Reg

end

public theorem OffStamp : SKSharp.Low.OffStampStatement := by
  intro _hShared P g X hGeo hC s hs i j hij B
  have hfin : IsFiniteMeasure X.χ := hGeo.finite
  refine ⟨fun e x hx => decomp B hC hs e hx, fun R hR => ?_⟩
  have hr : R ∈ routes B.q B.names B.base := (List.mem_filter.mp hR).1
  obtain ⟨hmT, LT, hLT⟩ := term_reg B hC hs hr true
  obtain ⟨hmF, LF, hLF⟩ := term_reg B hC hs hr false
  obtain ⟨hmM, LM, hLM⟩ := move_reg B hC hs hr
  have iT := read_integrable B hfin R _ hmT LT hLT
  have iF := read_integrable B hfin R _ hmF LF hLF
  have iM : Integrable (B.moving R) X.χ := read_integrable B hfin R _ hmM LM hLM
  refine ⟨(iT.sub iF).sub iM, iM, fun f hf => ?_⟩
  rcases hf with rfl | ⟨e, rfl⟩
  · exact move_reg B hC hs hr
  · exact term_reg B hC hs hr e

end SKSharp.Lower.Proofs
