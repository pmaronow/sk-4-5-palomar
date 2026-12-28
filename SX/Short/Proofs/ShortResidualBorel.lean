module
public import SX.Short.Statements.Mixed
public import ShortMixedRightRow
public import ShortMixedProjectedRun
public import HeatCubicEndpointFamily
public import KCompactRunIntegrate
import QuantitativeFollowup.AnisotropicRestartLevelContinuity

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open SKSharp.Heat SKSharp.Heat.Sites Heat.MarkedNames Heat.Placement CompactShape SKSharp.Thermal

mutual
private theorem clockMetrizable {X : Type} (t : CompactShape X) :
    TopologicalSpace.MetrizableSpace (clocks t) := by
  cases t with
  | leaf => exact inferInstanceAs (TopologicalSpace.MetrizableSpace Unit)
  | fork ts =>
    let _ := forestClockMetrizable ts
    exact inferInstanceAs (TopologicalSpace.MetrizableSpace (ClockLevel × forestClocks ts))

private theorem forestClockMetrizable {X : Type} (ts : CompactForestShape X) :
    TopologicalSpace.MetrizableSpace (forestClocks ts) := by
  cases ts with
  | nil => exact inferInstanceAs (TopologicalSpace.MetrizableSpace Unit)
  | cons t ts =>
    let _ := clockMetrizable t
    let _ := forestClockMetrizable ts
    exact inferInstanceAs (TopologicalSpace.MetrizableSpace (clocks t × forestClocks ts))
end

private def cShape {X : Type} (x y : X) : (n : ℕ) → (Fin n → X × X) → CompactShape X
  | 0, _ => .fork (.cons (.leaf (x ::ₘ 0)) (.cons (.leaf (y ::ₘ 0)) .nil))
  | n+1, L => .fork (.cons (.leaf ((L 0).1 ::ₘ 0)) (.cons (.leaf ((L 0).2 ::ₘ 0))
      (.cons (cShape x y n (fun k : Fin n => L k.succ)) .nil)))

private def cClk {X : Type} (x y : X) : (n : ℕ) → (L : Fin n → X × X) →
    (Fin n → ClockLevel) → ClockLevel → clocks (cShape x y n L)
  | 0, _, _, p => (p, ((), ((), ())))
  | n+1, L, v, p => (v 0, ((), ((), (cClk x y n (fun k : Fin n => L k.succ)
      (fun k : Fin n => v k.succ) p, ()))))

private theorem combTree_eq_realize {X : Type} (x y : X) : (n : ℕ) → (L : Fin n → X × X) →
    (v : Fin n → ClockLevel) → (p : ClockLevel) →
    combTree x y p (List.ofFn fun k => (v k, L k)) = CompactShape.realize (cShape x y n L) (cClk x y n L v p)
  | 0, L, v, p => rfl
  | n+1, L, v, p => by
    rw [List.ofFn_succ, comb_cons,
      combTree_eq_realize x y n (fun k : Fin n => L k.succ) (fun k : Fin n => v k.succ) p]
    rfl

private theorem measurable_cClk {X : Type} (x y : X) : (n : ℕ) → (L : Fin n → X × X) →
    Measurable (fun z : (Fin n → ClockLevel) × ClockLevel => cClk x y n L z.1 z.2)
  | 0, L => measurable_snd.prodMk measurable_const
  | n+1, L => by
    have ih := measurable_cClk x y n (fun k : Fin n => L k.succ)
    have hv : Measurable (fun z : (Fin (n+1) → ClockLevel) × ClockLevel =>
        ((fun k : Fin n => z.1 k.succ), z.2)) :=
      (measurable_pi_iff.mpr fun k : Fin n => (measurable_pi_apply k.succ).comp measurable_fst).prodMk
        measurable_snd
    exact ((measurable_pi_apply 0).comp measurable_fst).prodMk
      (measurable_const.prodMk (measurable_const.prodMk ((ih.comp hv).prodMk measurable_const)))

private theorem measurable_hardGates {X : Type} (gs : List (ClockGate X)) (S : CompactShape X) :
    Measurable (fun z : ClockLevel × clocks S =>
      clockGateProduct (hardClockGate z.1) gs (CompactShape.realize S z.2)) := by
  let _ := clockBorel S
  let _ := clockSecondCountable S
  have hH (x y : X) : Measurable (fun z : ClockLevel × clocks S =>
      hardClockGate z.1 (CompactTree.sharedLevel x y (CompactShape.realize S z.2))) := by
    unfold hardClockGate
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (isClosed_eq ((continuous_sharedLevel x y S).comp continuous_snd) continuous_fst).measurableSet
  induction gs with
  | nil => exact measurable_const
  | cons g gs ih =>
    unfold clockGateProduct
    simp only [List.map_cons, List.prod_cons]
    refine Measurable.mul ?_ ih
    unfold clockGateFactor
    simp_rw [shareLeaf_realize]
    split_ifs
    · exact measurable_const
    · exact hH g.1 g.2.1
    · exact measurable_const
    · exact measurable_const.sub (hH g.1 g.2.1)

private theorem measurableSet_shortClass {α : Type} [MeasurableSpace α] {h : ℕ}
    {τ : α → JointTimes h} (hτ : Measurable τ) {y : α → Level} (hy : Measurable y)
    (c : SKSharp.ShortLocation) :
    MeasurableSet {a | SKSharp.shortClass (τ a) (y a) = c} := by
  let _ : MeasurableSpace SKSharp.ShortLocation := ⊤
  have h2 : Measurable (fun a => (τ a).2) := measurable_snd.comp hτ
  have hm : Measurable (fun a => SKSharp.shortClass (τ a) (y a)) := by
    unfold SKSharp.shortClass
    refine Measurable.ite ?_ measurable_const
      (Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const))
    · exact (hy.prodMk h2) isClosed_diagonal.measurableSet
    · have he : {a | y a ∈ List.ofFn (τ a).1} = ⋃ k, {a | (τ a).1 k = y a} := by
        ext a
        simp [List.mem_ofFn, eq_comm]
      rw [he]
      refine MeasurableSet.iUnion fun k => ?_
      exact ((((measurable_pi_apply k).comp (measurable_fst.comp hτ))).prodMk hy)
        isClosed_diagonal.measurableSet
    · exact measurableSet_lt hy h2
  exact hm (MeasurableSpace.measurableSet_top : MeasurableSet ({c} : Set SKSharp.ShortLocation))

set_option maxHeartbeats 1000000 in
private theorem mixedRowCharge_family
    {O E : Type} [MeasurableSpace E] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : E → (O → Configuration D.N) → ℝ)
    (hG : ∀ w, Measurable (fun e => G e w))
    (a b : O) (i j : ℕ) (A : SKSharp.Cavity.Labels) :
    TreeTestMeasurable (fun e => mixedRowCharge D ht (G e) a b i j A) := by
  intro S
  let _ := clockBorel S
  have hobs : ∀ (T : CompactShape (Name O)) (σ : Outcome (Configuration D.N) T),
      Measurable (fun p : E × clocks T =>
        jointPhysicalTest D (G p.1) A T p.2 σ) := by
    intro T σ
    let _ := clockBorel T
    have he : Measurable (fun p : E × clocks T => G p.1 (old (readName T σ))) :=
      (hG (old (readName T σ))).comp measurable_fst
    have hf : Measurable (fun p : E × clocks T =>
        jointPhysicalTest D (fun _ : O → Configuration D.N => 1) A T p.2 σ) :=
      (jointPhysicalTest_continuous D (fun _ => 1) A T σ).measurable.comp measurable_snd
    have hEq : (fun p : E × clocks T => jointPhysicalTest D (G p.1) A T p.2 σ) =
        fun p => G p.1 (old (readName T σ)) *
          jointPhysicalTest D (fun _ : O → Configuration D.N => 1) A T p.2 σ := by
      funext p
      simp [jointPhysicalTest]
    rw [hEq]
    exact he.mul hf
  have he := endpointValue_family_measurable (trialCompleted D ht) D.profile.val D.s
      (fun e => jointPhysicalTest D (G e) A) hobs
  have hs : Measurable (fun p : E × clocks S =>
      projectedScalarFactor D a b i j (CompactShape.realize S p.2)) :=
    (projectedScalarFactor_cont D clock a b i j S).measurable.comp measurable_snd
  exact hs.mul (he S)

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
    have hr : Tendsto (fun j : Paper.Overlap × Field n => 1 - (j.1 : ℝ)) (𝓝 i)
        (𝓝 (1 - (i.1 : ℝ))) :=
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
  have i1 : TopologicalSpace.MetrizableSpace (Paper.Overlap × Field n) := inferInstance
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
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ (measurableSet_singleton σ),
    anisotropicObservationTransition_apply,
    lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ (measurableSet_singleton σ)) hm]
  simp only [ProbabilityTheory.Kernel.comap_apply, Set.Icc.coe_one]

private theorem terminal_joint (D : Trial) (ht : 0 < D.ρ) (σ : Configuration D.N) :
    Measurable (fun y : Level × AnisotropicObservationState D.N =>
      nativeTerminal D ht y.1 y.2 {σ}) := by
  simp_rw [terminal_eq]
  have hg : Measurable (fun p : (Level × AnisotropicObservationState D.N) × VectorWienerPath D.N =>
      (((p.1.1, p.1.2.2), (p.1.2.1, p.2)) :
        (Paper.Overlap × Field D.N) × (AnisotropicDisorder D.N × VectorWienerPath D.N))) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd)
  have hR := (restart_joint (trialCompleted D ht) D.profile.val).comp hg
  have hP := (measurable_anisotropicObservationParameter (trialCompleted D ht)).comp
    (measurable_fst.snd.fst.prodMk hR)
  have hK := (ProbabilityTheory.Kernel.measurable_coe
    (anisotropicTerminalSpinKernel (trialCompleted D ht)) (measurableSet_singleton σ)).comp hP
  exact hK.lintegral_prod_right'

private theorem npr_eq (D : Trial) (ht : 0 < D.ρ) (q : Level)
    (F : Configuration D.N × Configuration D.N → ℝ)
    (x : AnisotropicObservationState D.N) :
    nativePairRead D ht q F x = ∑ a : Configuration D.N, ∑ b : Configuration D.N,
      (nativeTerminal D ht q x).real {a} * ((nativeTerminal D ht q x).real {b} * F (a, b)) := by
  unfold nativePairRead
  rw [ProbabilityTheory.Kernel.prod_apply, integral_prod _ Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
  rfl

private theorem obs_joint (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2) := by
  unfold anisotropicNativeObservation
  have hs := (measurable_uncurry_anisotropicMeasureState (trialCompleted D ht) D.profile.val).comp
    (((measurable_subtype_coe (p := fun r : ℝ => r ∈ Set.Icc (0:ℝ) 1)).comp
      (measurable_fst (α := Level) (β := AnisotropicDisorderBrownianSample D.N))).prodMk
        measurable_snd)
  exact measurable_snd.fst.prodMk
    ((anisotropicInverseNoiseMap (trialCompleted D ht)).measurable.comp hs)

private theorem npr_joint (D : Trial) (ht : 0 < D.ρ)
    (F : Level → Configuration D.N × Configuration D.N → ℝ)
    (hF : ∀ s, Measurable fun p => F p s) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      nativePairRead D ht x.1 (F x.1)
        (anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2)) := by
  simp_rw [npr_eq]
  have hO : Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      (x.1, anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2)) :=
    measurable_fst.prodMk (obs_joint D ht)
  have hK (a : Configuration D.N) : Measurable
      (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
        (nativeTerminal D ht x.1
          (anisotropicNativeObservation (trialCompleted D ht) D.profile.val x.1 x.2)).real {a}) :=
    ((terminal_joint D ht a).comp hO).ennreal_toReal
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  exact (hK a).mul ((hK b).mul ((hF (a, b)).comp measurable_fst))

private theorem ap_joint (D : Trial) (ht : 0 < D.ρ) :
    Measurable (fun x : Level × AnisotropicDisorderBrownianSample D.N =>
      anchorPredictor D ht x.1 x.2) := by
  have h := npr_joint D ht (centeredDrawOverlap D) (fun s =>
    measurable_const.sub (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable)
  exact h

private theorem can_family {X Z : Type} [MeasurableSpace Z] {n : ℕ} (A : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (x : X) (M : Finset X)
    (G : Z → CompactTree X → Assignment (Configuration n) M → ℝ)
    (hGc : ∀ z a (t : CompactShape X),
      Continuous (fun q : clocks t => G z (CompactShape.realize t q) a))
    (hGm : ∀ T a, Measurable (fun z => G z T a))
    (W : Z → AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable (fun p : Z × _ => W p.1 p.2))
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

private theorem mixedProjectedCharge_family
    {O E : Type} [MeasurableSpace E] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : E → (O → Configuration D.N) → ℝ)
    (hG : ∀ w, Measurable (fun e => G e w)) (p : E → Level) (hp : Measurable p)
    (a b : O) (i j : ℕ) (M : Finset (Name O)) :
    TreeTestMeasurable (fun e => mixedProjectedCharge D ht (G e) (p e) a b i j M) := by
  have hW : Measurable (fun z : E × AnisotropicDisorderBrownianSample D.N =>
      anchorPredictor D ht (p z.1) z.2) := by
    have h1 : Measurable (fun z : E × AnisotropicDisorderBrownianSample D.N => (p z.1, z.2)) :=
      (hp.comp measurable_fst).prodMk measurable_snd
    have h := (ap_joint D ht).comp h1
    exact h
  have hA := can_family (trialCompleted D ht) D.profile.val D.s (Sum.inl a) M
    (fun e T z => mixedProjectedTest D (G e) i M T z)
    (fun e z t => mixedProjectedTest_cont D _ i M t z)
    (fun T z => (hG _).mul measurable_const)
    (fun e ω => anchorPredictor D ht (p e) ω) hW
    (fun e ω => anchorPredictor_bound D ht (p e) ω)
  intro S
  let _ := clockBorel S
  have hs : Measurable (fun z : E × clocks S =>
      projectedScalarFactor D a b i j (CompactShape.realize S z.2)) :=
    (projectedScalarFactor_cont D clock a b i j S).measurable.comp measurable_snd
  have h := hs.mul (hA S)
  exact h

private instance finiteFree (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s

private abbrev Par (h N : ℕ) := JointTimes h × JointTest h N × Level

private noncomputable def rH {h N : ℕ} (G : JointTest h N) :
    (JointName h ⊕ Bool → Configuration N) → ℝ :=
  fun y => G (y ∘ jointInclusion (JointName h))

private noncomputable def rV (D : Trial) {h : ℕ} (aug : Bool) (G : JointTest h D.N) (p : Level) :
    (JointName h ⊕ Bool → Configuration D.N) → ℝ :=
  if aug then augmentedMixedTest D (rH G) p (.inr false) (.inr true) else rH G

private noncomputable def rTest {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) {h : ℕ}
    (i j : ℕ) (aug : Bool) (c : SKSharp.ShortLocation) (z : Par h x.D.N)
    (U : CompactTree (Name (JointName h ⊕ Bool))) : ℝ :=
  if SKSharp.shortClass z.1 (U.sharedLevel (mark i false) (mark i true)) = c then
    clockGateProduct (hardClockGate z.2.2) (mixedSplitGates i j) U *
      (mixedRowCharge x.D f.ht.1 (rV x.D aug z.2.1 z.1.2)
          (jointInclusion (JointName h) (none,false)) (jointInclusion (JointName h) (none,true)) i j
          (if aug then {i} else {i,j}) U -
        mixedProjectedCharge x.D f.ht.1 (rH z.2.1) z.1.2
          (jointInclusion (JointName h) (none,false)) (jointInclusion (JointName h) (none,true)) i j
          (projectedNames (jointInclusion (JointName h))
            (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i) U)
  else 0

private noncomputable def rTree {h : ℕ} (aug : Bool) (t : JointTimes h) (r : Level) :
    CompactTree (Name (JointName h ⊕ Bool)) :=
  combTree (.inl (jointInclusion (JointName h) (none,false)))
    (.inl (jointInclusion (JointName h) (none,true))) r
    (if aug then SKSharp.jointAugment (jointPast t.1) t.2
     else renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast t.1))

private theorem rep_eq {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) {h : ℕ}
    (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ) (aug : Bool)
    (c : SKSharp.ShortLocation) (r : Level) :
    SKSharp.shortReplacement f t G i j aug c r =
      (rTree aug t r).run (.ofFree x.D.s (freeMeasure x.D)) 0 (marks i ++ marks j)
        (rTest f i j aug c (t,G,r)) := rfl

private theorem rTest_meas {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) {h : ℕ}
    (i j : ℕ) (aug : Bool) (c : SKSharp.ShortLocation) :
    TreeTestMeasurable (rTest f (h := h) i j aug c) := by
  intro S
  let _ := clockBorel S
  have hH : ∀ w, Measurable (fun z : Par h x.D.N => rH z.2.1 w) := fun w =>
    (measurable_pi_apply _).comp measurable_snd.fst
  have hV : ∀ w, Measurable (fun z : Par h x.D.N => rV x.D aug z.2.1 z.1.2 w) := by
    intro w
    cases aug
    · exact hH w
    · have hm : Measurable (fun z : Par h x.D.N =>
          centeredDrawOverlap x.D z.1.2 (w (.inr false), w (.inr true))) :=
        (measurable_const.sub (continuous_vectorMeanOverlap x.D.profile.val x.D.β (oldTime x.D)
          x.D.s (oldTimeBound x.D)).measurable).comp measurable_fst.snd
      exact (hH w).mul hm
  have hrow := mixedRowCharge_family x.D f.hc f.ht.1 (fun z : Par h x.D.N => rV x.D aug z.2.1 z.1.2)
    hV (jointInclusion (JointName h) (none,false)) (jointInclusion (JointName h) (none,true)) i j
    (if aug then {i} else {i,j}) S
  have hproj := mixedProjectedCharge_family x.D f.hc f.ht.1 (fun z : Par h x.D.N => rH z.2.1) hH
    (fun z => z.1.2) measurable_fst.snd
    (jointInclusion (JointName h) (none,false)) (jointInclusion (JointName h) (none,true)) i j
    (projectedNames (jointInclusion (JointName h))
      (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i) S
  have hz : Measurable (fun p : Par h x.D.N × clocks S => (p.1.2.2, p.2)) :=
    (measurable_snd.snd.comp measurable_fst).prodMk measurable_snd
  have hgate := (measurable_hardGates (mixedSplitGates (O := JointName h ⊕ Bool) i j) S).comp hz
  have hset := measurableSet_shortClass (τ := fun p : Par h x.D.N × clocks S => p.1.1)
    measurable_fst.fst (y := fun p => CompactTree.sharedLevel (mark i false) (mark i true)
      (CompactShape.realize S p.2))
    ((continuous_sharedLevel _ _ S).measurable.comp measurable_snd) c
  unfold rTest
  exact Measurable.ite hset (hgate.mul (hrow.sub hproj)) measurable_const

private abbrev rL0 (h : ℕ) (k : Fin h) :
    Name (JointName h ⊕ Bool) × Name (JointName h ⊕ Bool) :=
  (renameObserved (jointInclusion (JointName h)) (.inl (some k,false)),
    renameObserved (jointInclusion (JointName h)) (.inl (some k,true)))

private abbrev rL1 (h : ℕ) : Fin (h+1) → Name (JointName h ⊕ Bool) × Name (JointName h ⊕ Bool) :=
  Fin.snoc (α := fun _ => Name (JointName h ⊕ Bool) × Name (JointName h ⊕ Bool)) (rL0 h)
    (.inl (.inr false), .inl (.inr true))

private theorem renamed_past {h : ℕ} (v : Fin h → Level) :
    renameObservations (renameObserved (jointInclusion (JointName h))) (jointPast v) =
      List.ofFn fun k => (v k, rL0 h k) := by
  unfold renameObservations jointPast
  rw [List.map_ofFn]
  rfl

private theorem augmented_past {h : ℕ} (v : Fin h → Level) (p : Level) :
    SKSharp.jointAugment (jointPast v) p =
      List.ofFn fun k => (Fin.snoc (α := fun _ => ClockLevel) v p k, rL1 h k) := by
  unfold SKSharp.jointAugment
  rw [renamed_past, List.ofFn_succ', List.concat_eq_append]
  simp only [rL1, Fin.snoc_castSucc, Fin.snoc_last]

private theorem measurable_snoc {h : ℕ} :
    Measurable (fun t : JointTimes h => (Fin.snoc (α := fun _ => ClockLevel) t.1 t.2 :
      Fin (h+1) → ClockLevel)) := by
  refine measurable_pi_iff.mpr fun k => ?_
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply k).comp measurable_fst

private theorem rep_meas {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) (h : ℕ)
    (i j : ℕ) (aug : Bool) (c : SKSharp.ShortLocation) :
    Measurable (fun z : Par h x.D.N => SKSharp.shortReplacement f z.1 z.2.1 i j aug c z.2.2) := by
  let w := CompactWeights.ofFree x.D.s (freeMeasure x.D)
  have : SFinite w.free := by
    show SFinite (freeMeasure x.D)
    infer_instance
  have hRun := (rTest_meas f (h := h) i j aug c).run_each w
    (CompactWeights.ofFree_left_measurable x.D.s (freeMeasure x.D))
    (CompactWeights.ofFree_right_measurable x.D.s (freeMeasure x.D)) 0 (marks i ++ marks j)
  let a : Name (JointName h ⊕ Bool) := .inl (jointInclusion (JointName h) (none,false))
  let b : Name (JointName h ⊕ Bool) := .inl (jointInclusion (JointName h) (none,true))
  cases aug
  · have heq : (fun z : Par h x.D.N => SKSharp.shortReplacement f z.1 z.2.1 i j false c z.2.2) =
        fun z => (CompactShape.realize (cShape a b h (rL0 h)) (cClk a b h (rL0 h) z.1.1 z.2.2)).run
          w 0 (marks i ++ marks j) (rTest f i j false c z) := by
      funext z
      rw [rep_eq]
      unfold rTree
      simp only [Bool.false_eq_true, ite_false]
      rw [renamed_past, combTree_eq_realize]
    rw [heq]
    have hc : Measurable (fun z : Par h x.D.N => cClk a b h (rL0 h) z.1.1 z.2.2) :=
      (measurable_cClk a b h (rL0 h)).comp (measurable_fst.fst.prodMk measurable_snd.snd)
    have hh := (hRun (cShape a b h (rL0 h))).comp (measurable_id.prodMk hc)
    exact hh
  · have heq : (fun z : Par h x.D.N => SKSharp.shortReplacement f z.1 z.2.1 i j true c z.2.2) =
        fun z => (CompactShape.realize (cShape a b (h+1) (rL1 h))
          (cClk a b (h+1) (rL1 h) (Fin.snoc (α := fun _ => ClockLevel) z.1.1 z.1.2) z.2.2)).run
          w 0 (marks i ++ marks j) (rTest f i j true c z) := by
      funext z
      rw [rep_eq]
      unfold rTree
      simp only [ite_true]
      rw [augmented_past, combTree_eq_realize]
    rw [heq]
    have hc : Measurable (fun z : Par h x.D.N =>
        cClk a b (h+1) (rL1 h) (Fin.snoc (α := fun _ => ClockLevel) z.1.1 z.1.2) z.2.2) :=
      (measurable_cClk a b (h+1) (rL1 h)).comp
        ((measurable_snoc.comp measurable_fst).prodMk measurable_snd.snd)
    have hh := (hRun (cShape a b (h+1) (rL1 h))).comp (measurable_id.prodMk hc)
    exact hh

private noncomputable def rSeq (m : ℕ) (p : Level) : Level :=
  ⟨(p:ℝ) + (1 - p)/((m:ℝ)+2), by
    have h0 := p.2.1
    have h1 := p.2.2
    have hm : (0:ℝ) < (m:ℝ)+2 := by positivity
    constructor
    · have : 0 ≤ (1 - (p:ℝ))/((m:ℝ)+2) := div_nonneg (by linarith) hm.le
      linarith
    · have : (1 - (p:ℝ))/((m:ℝ)+2) ≤ 1 - p :=
        div_le_self (by linarith) (by have := (Nat.cast_nonneg m : (0:ℝ) ≤ m); linarith)
      linarith⟩

private theorem measurable_rSeq (m : ℕ) : Measurable (rSeq m) := by
  unfold rSeq
  refine Measurable.subtype_mk ?_
  exact measurable_subtype_coe.add ((measurable_const.sub measurable_subtype_coe).div_const _)

private theorem tendsto_rSeq (p : Level) (hp : p < 1) :
    Tendsto (fun m => rSeq m p) atTop (𝓝[>] p) := by
  have hp' : (p:ℝ) < 1 := hp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
  · refine tendsto_subtype_rng.mpr ?_
    have h2 : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h3 := (tendsto_const_nhds (x := 1 - (p:ℝ))).div_atTop h2
    have h4 := (tendsto_const_nhds (x := (p:ℝ))).add h3
    rw [add_zero] at h4
    exact h4
  · show (p:ℝ) < (p:ℝ) + (1 - p)/((m:ℝ)+2)
    have : 0 < (1 - (p:ℝ))/((m:ℝ)+2) := div_pos (by linarith) (by positivity)
    linarith

private def ψm {O : Type} (π : Equiv.Perm ℕ) : Equiv.Perm (Name O) :=
  Equiv.sumCongr (Equiv.refl O) (Equiv.prodCongr π (Equiv.refl Bool))

@[simp] private theorem ψm_old {O : Type} (π : Equiv.Perm ℕ) (o : O) :
    ψm π (.inl o : Name O) = .inl o := rfl

@[simp] private theorem ψm_mark {O : Type} (π : Equiv.Perm ℕ) (i : ℕ) (b : Bool) :
    ψm (O := O) π (mark i b) = mark (π i) b := rfl

private theorem perm_pair {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ π : Equiv.Perm ℕ, π i = k ∧ π j = l := by
  let σ := Equiv.swap i k
  have hi : σ i = k := Equiv.swap_apply_left i k
  have hj : σ j ≠ k := by
    rw [← hi]
    exact σ.injective.ne hij.symm
  let τ := Equiv.swap (σ j) l
  refine ⟨σ.trans τ, ?_, Equiv.swap_apply_left (σ j) l⟩
  change τ (σ i) = k
  rw [hi]
  exact Equiv.swap_apply_of_ne_of_ne hj.symm hkl

private theorem readName_rename' {X Y S : Type} [MeasurableSpace S] [Inhabited S] (f : X → Y)
    (hf : Function.Injective f) (x : X) (t : CompactShape X) (z : Outcome S t) :
    readName (rename f t) (renameOutcome (S := S) f t z) (f x) = readName t z x := by
  unfold readName
  simp only [occurs_rename f hf]

mutual
private theorem clip_rename {X Y : Type} (e : X → Y) (a : ClockLevel) (t : CompactShape X)
    (q : clocks t) : CompactShape.clip a (rename e t) (renameClocks e t q) =
      renameClocks e t (CompactShape.clip a t q) := by
  cases t with
  | leaf _ => rfl
  | fork ts =>
    change (max a q.1, CompactShape.clipForest (max a q.1) (renameForest e ts)
        (renameForestClocks e ts q.2)) =
      (max a q.1, renameForestClocks e ts (CompactShape.clipForest (max a q.1) ts q.2))
    rw [clipForest_rename]

private theorem clipForest_rename {X Y : Type} (e : X → Y) (a : ClockLevel)
    (ts : CompactForestShape X) (q : forestClocks ts) :
    CompactShape.clipForest a (renameForest e ts) (renameForestClocks e ts q) =
      renameForestClocks e ts (CompactShape.clipForest a ts q) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    change (CompactShape.clip a (rename e t) (renameClocks e t q.1),
        CompactShape.clipForest a (renameForest e ts) (renameForestClocks e ts q.2)) =
      (renameClocks e t (CompactShape.clip a t q.1),
        renameForestClocks e ts (CompactShape.clipForest a ts q.2))
    rw [clip_rename, clipForest_rename]
end

private theorem endpointValue_rename {X Y : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (a : ℝ) (e : X → Y) (F : EndpointObservable n Y)
    (G : EndpointObservable n X)
    (hFG : ∀ t q σ, F (rename e t) (renameClocks e t q) (renameOutcome (S := Configuration n) e t σ) =
      G t q σ) (T : CompactTree X) :
    endpointValue D μ a id F (T.rename e) = endpointValue D μ a id G T := by
  obtain ⟨t, q, rfl⟩ : ∃ t q, CompactShape.realize t q = T := ⟨_, _, realize_shapeOf T⟩
  rw [← CompactShape.realize_rename, endpointValue_realize, endpointValue_realize, mapClocks_id,
    mapClocks_id, clip_rename, ← spinLaw_rename, integral_map_equiv]
  simp only [hFG]

private theorem jointPhysicalTest_perm {O : Type} (D : Trial) (π : Equiv.Perm ℕ)
    (V : (O → Configuration D.N) → ℝ) (A : SKSharp.Cavity.Labels) (t : CompactShape (Name O))
    (q : clocks t) (σ : Outcome (Configuration D.N) t) :
    jointPhysicalTest D V (A.map π.toEmbedding) (rename (ψm π) t) (renameClocks (ψm π) t q)
      (renameOutcome (S := Configuration D.N) (ψm π) t σ) = jointPhysicalTest D V A t q σ := by
  have hr : ∀ y, readName (rename (ψm π) t) (renameOutcome (S := Configuration D.N) (ψm π) t σ)
      (ψm π y) = readName t σ y := fun y => readName_rename' _ (ψm π).injective y t σ
  have hc : ∀ i, coincide (mark (π i) false) (mark (π i) true) (rename (ψm π) t) ↔
      coincide (mark i false) (mark i true) t := by
    intro i
    rw [← shareLeaf_realize _ _ _ (renameClocks (ψm π) t q), ← shareLeaf_realize _ _ _ q,
      CompactShape.realize_rename, ← ψm_mark π i false, ← ψm_mark π i true,
      CompactTree.shareLeaf_rename _ (ψm π).injective]
  have hl : ∀ i, (CompactShape.realize (rename (ψm π) t) (renameClocks (ψm π) t q)).sharedLevel
      (mark (π i) false) (mark (π i) true) =
      (CompactShape.realize t q).sharedLevel (mark i false) (mark i true) := by
    intro i
    rw [CompactShape.realize_rename, ← ψm_mark π i false, ← ψm_mark π i true,
      CompactTree.sharedLevel_rename _ (ψm π).injective]
  unfold jointPhysicalTest
  rw [Finset.prod_map]
  congr 1
  · congr 1
    funext o
    exact hr (.inl o)
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Equiv.toEmbedding_apply]
    by_cases h : coincide (mark i false) (mark i true) t
    · rw [ite_eq_left ((hc i).mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt (hc i).mp h), ite_eq_right h, hl i]
      unfold atPair
      rw [← ψm_mark π i false, ← ψm_mark π i true, hr, hr]

private theorem clippedProductMoment_perm {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (π : Equiv.Perm ℕ) (V : (O → Configuration D.N) → ℝ) (A : SKSharp.Cavity.Labels)
    (T : CompactTree (Name O)) :
    clippedProductMoment D ht D.profile.val V (A.map π.toEmbedding) (T.rename (ψm π)) =
      clippedProductMoment D ht D.profile.val V A T := by
  unfold clippedProductMoment
  exact endpointValue_rename _ _ _ _ _ _ (fun t q σ => jointPhysicalTest_perm D π V A t q σ) T

private theorem projectedScalarFactor_perm {O : Type} (D : Trial) (π : Equiv.Perm ℕ) (a b : O)
    (i j : ℕ) (T : CompactTree (Name O)) :
    projectedScalarFactor D a b (π i) (π j) (T.rename (ψm π)) = projectedScalarFactor D a b i j T := by
  unfold projectedScalarFactor
  rw [CompactTree.restore_rename, Scalar.scalarThreeConnected_rename]
  have h1 := Scalar.keepPair_rename (ψm (O := O) π) (ψm π).injective (.inl a) (.inl b)
  have h2 := Scalar.keepPair_rename (ψm (O := O) π) (ψm π).injective (mark i false) (mark i true)
  have h3 := Scalar.keepPair_rename (ψm (O := O) π) (ψm π).injective (mark j false) (mark j true)
  simp only [ψm_mark, ψm_old] at h1 h2 h3
  rw [h1, h2, h3]

private theorem markedFluctuation_perm {O : Type} (D : Trial) (π : Equiv.Perm ℕ)
    (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration D.N) :
    markedFluctuation D (π i) (T.rename (ψm π)) z = markedFluctuation D i T (z ∘ ψm π) := by
  have hs := T.shareLeaf_rename (ψm π) (ψm π).injective (mark i false) (mark i true)
  have hl := T.sharedLevel_rename (ψm π) (ψm π).injective (mark i false) (mark i true)
  simp only [ψm_mark] at hs hl
  simp only [markedFluctuation, hs, hl, atPair, Function.comp_apply, ψm_mark]

mutual
private theorem condTensor_rename {X Y : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (F : Y → Configuration n → ℝ) (e : X → Y) (a : ClockLevel)
    (T : CompactTree X) :
    conditionalTensor D μ F a (T.rename e) = conditionalTensor D μ (fun x => F (e x)) a T := by
  cases T with
  | leaf A =>
    simp only [CompactTree.rename, conditionalTensor, Multiset.map_map, Function.comp_def]
  | fork q ts =>
    simp only [CompactTree.rename, conditionalTensor, condForest_rename D μ F e q ts]

private theorem condForest_rename {X Y : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (F : Y → Configuration n → ℝ) (e : X → Y) (a : ClockLevel)
    (ts : CompactForest X) :
    conditionalForestTensor D μ F a (ts.rename e) =
      conditionalForestTensor D μ (fun x => F (e x)) a ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [CompactForest.rename, conditionalForestTensor, condTensor_rename D μ F e a t,
      condForest_rename D μ F e a ts]
end

mutual
private theorem anchorTensor_rename {X Y : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (F : Y → Configuration n → ℝ)
    (ω : AnisotropicDisorderBrownianSample n × Configuration n) (e : X → Y)
    (he : Function.Injective e) (x : X) (T : CompactTree X) :
    anchorTensorAt D μ F ω (e x) (T.rename e) = anchorTensorAt D μ (fun y => F (e y)) ω x T := by
  cases T with
  | leaf A =>
    simp only [CompactTree.rename, anchorTensorAt, Multiset.map_map, Function.comp_def]
  | fork q P =>
    simp only [CompactTree.rename, anchorTensorAt]
    exact anchorForest_rename D μ F ω e he x q P

private theorem anchorForest_rename {X Y : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (F : Y → Configuration n → ℝ)
    (ω : AnisotropicDisorderBrownianSample n × Configuration n) (e : X → Y)
    (he : Function.Injective e) (x : X) (q : ClockLevel) (P : CompactForest X) :
    anchorForestAt D μ F ω (e x) q (P.rename e) =
      anchorForestAt D μ (fun y => F (e y)) ω x q P := by
  cases P with
  | nil => rfl
  | cons T P =>
    simp only [CompactForest.rename, anchorForestAt, CompactTree.rename_mem e he,
      anchorTensor_rename D μ F ω e he x T, anchorForest_rename D μ F ω e he x q P,
      condTensor_rename, condForest_rename]
end

private theorem readAssignment_rel {X S : Type} [Inhabited S] (e : Equiv.Perm X)
    {M M' : Finset X} (hM : ∀ y, e y ∈ M' ↔ y ∈ M) (a' : Assignment S M') (a : Assignment S M)
    (hrel : ∀ y (hy : y ∈ M), a' ⟨e y, (hM y).mpr hy⟩ = a ⟨y, hy⟩) (y : X) :
    readAssignment a' (e y) = readAssignment a y := by
  by_cases hy : y ∈ M
  · rw [read_mem a' ((hM y).mpr hy), read_mem a hy, hrel]
  · unfold readAssignment
    rw [dite_eq_right (fun h => hy ((hM y).mp h)), dite_eq_right hy]

private theorem indicatorObs_rel {X S : Type} (e : Equiv.Perm X) (obs : X → S → ℝ)
    (hobs : ∀ y, obs (e y) = obs y)
    {M M' : Finset X} (hM : ∀ y, e y ∈ M' ↔ y ∈ M) (a' : Assignment S M') (a : Assignment S M)
    (hrel : ∀ y (hy : y ∈ M), a' ⟨e y, (hM y).mpr hy⟩ = a ⟨y, hy⟩) (y : X) :
    indicatorObs obs M' a' (e y) = indicatorObs obs M a y := by
  unfold indicatorObs
  by_cases hy : y ∈ M
  · rw [dite_eq_left ((hM y).mpr hy), dite_eq_left hy, hrel]
  · rw [dite_eq_right (fun h => hy ((hM y).mp h)), dite_eq_right hy, hobs]

private theorem clippedAnchorNamed_perm {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (e : Equiv.Perm X) (x x' : X) (hx : e x = x')
    (T : CompactTree X) {M M' : Finset X} (hM : ∀ y, e y ∈ M' ↔ y ∈ M)
    (G : Assignment (Configuration n) M → ℝ) (G' : Assignment (Configuration n) M' → ℝ)
    (hG : ∀ a' a, (∀ y (hy : y ∈ M), a' ⟨e y, (hM y).mpr hy⟩ = a ⟨y, hy⟩) → G' a' = G a)
    (W : AnisotropicDisorderBrownianSample n → ℝ) :
    clippedAnchorNamed D μ s x' (T.rename e) M' G' W = clippedAnchorNamed D μ s x T M G W := by
  subst hx
  let eM : M ≃ M' := e.subtypeEquiv (fun y => (hM y).symm)
  let E : Assignment (Configuration n) M ≃ Assignment (Configuration n) M' :=
    eM.arrowCongr (Equiv.refl _)
  have hrel : ∀ a : Assignment (Configuration n) M, ∀ y (hy : y ∈ M),
      E a ⟨e y, (hM y).mpr hy⟩ = a ⟨y, hy⟩ := by
    intro a y hy
    change a (eM.symm ⟨e y, (hM y).mpr hy⟩) = a ⟨y, hy⟩
    congr 1
    apply Subtype.ext
    simp [eM]
  have hn : (T.rename e).labels.Nodup ↔ T.labels.Nodup := by
    rw [CompactTree.rename_labels]
    exact Multiset.nodup_map_iff_of_injective e.injective
  unfold clippedAnchorNamed
  by_cases h : T.labels.Nodup
  · rw [ite_eq_left (hn.mpr h), ite_eq_left h, ← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hG (E a) a (hrel a)]
    congr 1
    congr 1
    funext ω
    rw [CompactTree.restore_rename, anchorTensor_rename D μ _ ω e e.injective x]
    congr 2
    funext y
    exact indicatorObs_rel e (fun _ _ => 1) (fun _ => rfl) hM (E a) a (hrel a) y
  · rw [ite_eq_right (mt hn.mp h), ite_eq_right h]

private theorem gates_perm {O : Type} (π : Equiv.Perm ℕ) (i j : ℕ) (r : ClockLevel)
    (T : CompactTree (Name O)) :
    clockGateProduct (hardClockGate r) (mixedSplitGates (π i) (π j)) (T.rename (ψm π)) =
      clockGateProduct (hardClockGate r) (mixedSplitGates i j) T := by
  have hs (k : ℕ) := T.shareLeaf_rename (ψm π) (ψm π).injective (mark k false) (mark k true)
  have hl (k : ℕ) := T.sharedLevel_rename (ψm π) (ψm π).injective (mark k false) (mark k true)
  simp only [ψm_mark] at hs hl
  simp only [clockGateProduct, mixedSplitGates, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, clockGateFactor, hs, hl]

private theorem mixedRowCharge_perm {O : Type} (D : Trial) (ht : 0 < D.ρ) (π : Equiv.Perm ℕ)
    (V : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (A : SKSharp.Cavity.Labels)
    (T : CompactTree (Name O)) :
    mixedRowCharge D ht V a b (π i) (π j) (A.map π.toEmbedding) (T.rename (ψm π)) =
      mixedRowCharge D ht V a b i j A T := by
  unfold mixedRowCharge
  rw [projectedScalarFactor_perm, clippedProductMoment_perm]

private theorem mixedProjectedCharge_perm {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (π : Equiv.Perm ℕ) (H : (O → Configuration D.N) → ℝ) (p : Level) (a b : O) (i j : ℕ)
    {M M' : Finset (Name O)} (hM : ∀ y, ψm π y ∈ M' ↔ y ∈ M) (T : CompactTree (Name O)) :
    mixedProjectedCharge D ht H p a b (π i) (π j) M' (T.rename (ψm π)) =
      mixedProjectedCharge D ht H p a b i j M T := by
  unfold mixedProjectedCharge mixedProjectedMoment
  rw [projectedScalarFactor_perm]
  congr 1
  refine clippedAnchorNamed_perm _ _ _ (ψm π) (.inl a) (.inl a) rfl T hM _ _ ?_ _
  intro a' a0 hrel
  have hr := readAssignment_rel (ψm π) hM a' a0 hrel
  unfold mixedProjectedTest
  rw [markedFluctuation_perm]
  congr 1
  · congr 1
    funext o
    exact hr (.inl o)
  · congr 1
    funext y
    exact hr y

private theorem projectedNames_perm {h : ℕ} (π : Equiv.Perm ℕ) (i : ℕ)
    (y : Name (JointName h ⊕ Bool)) :
    ψm π y ∈ projectedNames (jointInclusion (JointName h))
        (Finset.univ.filter (fun o : JointName h => o.1.isSome)) (π i) ↔
      y ∈ projectedNames (jointInclusion (JointName h))
        (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i := by
  rcases y with o | ⟨k, b⟩
  · simp [projectedNames, mark]
  · simp [projectedNames, mark, ψm]

private theorem rTest_perm {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) {h : ℕ}
    (π : Equiv.Perm ℕ) (i j : ℕ) (aug : Bool) (c : SKSharp.ShortLocation) (z : Par h x.D.N)
    (U : CompactTree (Name (JointName h ⊕ Bool))) :
    rTest f (π i) (π j) aug c z (U.rename (ψm π)) = rTest f i j aug c z U := by
  have hl := U.sharedLevel_rename (ψm π) (ψm π).injective (mark i false) (mark i true)
  simp only [ψm_mark] at hl
  have hI : (if aug then {π i} else {π i, π j} : Finset ℕ) =
      (if aug then {i} else {i, j} : Finset ℕ).map π.toEmbedding := by
    cases aug <;> simp
  unfold rTest
  rw [hl, gates_perm, hI, mixedRowCharge_perm,
    mixedProjectedCharge_perm _ _ π _ _ _ _ _ _ (projectedNames_perm π i)]

private theorem renameObs_fix {X : Type} (e : X → X) {m : ℕ} (v : Fin m → ClockLevel)
    (L : Fin m → X × X) (hL : ∀ k, e (L k).1 = (L k).1 ∧ e (L k).2 = (L k).2) :
    renameObservations e (List.ofFn fun k => (v k, L k)) = List.ofFn fun k => (v k, L k) := by
  unfold renameObservations
  rw [List.map_ofFn]
  congr 1
  funext k
  simp only [Function.comp_apply, (hL k).1, (hL k).2]

private theorem rTree_perm {h : ℕ} (π : Equiv.Perm ℕ) (aug : Bool) (t : JointTimes h)
    (r : Level) : (rTree aug t r).rename (ψm π) = rTree aug t r := by
  unfold rTree
  rw [combTree_rename]
  cases aug
  · simp only [Bool.false_eq_true, ite_false]
    rw [renamed_past, renameObs_fix _ _ _ (fun k => ⟨rfl, rfl⟩)]
    rfl
  · simp only [ite_true]
    rw [augmented_past, renameObs_fix]
    · rfl
    · intro k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [rL1, Fin.snoc_last]
        exact ⟨rfl, rfl⟩
      · simp only [rL1, Fin.snoc_castSucc]
        exact ⟨rfl, rfl⟩

private theorem rep_perm {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) {h : ℕ}
    (t : JointTimes h) (G : JointTest h x.D.N) (π : Equiv.Perm ℕ) (i j : ℕ) (aug : Bool)
    (c : SKSharp.ShortLocation) (r : Level) :
    SKSharp.shortReplacement f t G (π i) (π j) aug c r =
      SKSharp.shortReplacement f t G i j aug c r := by
  rw [rep_eq, rep_eq]
  have hnames : (marks (O := JointName h ⊕ Bool) i ++ marks j).map (ψm π) =
      marks (π i) ++ marks (π j) := by
    simp [marks]
  conv_lhs => rw [← hnames, ← rTree_perm π aug t r, CompactTree.run_rename]
  congr 1
  funext U
  exact rTest_perm f π i j aug c (t, G, r) U

private theorem shortResidual_perm {s n} {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x)
    {h : ℕ} (t : JointTimes h) (G : JointTest h x.D.N) (π : Equiv.Perm ℕ) (i j : ℕ) (aug : Bool)
    (c : SKSharp.ShortLocation) :
    SKSharp.shortResidual f t G (π i) (π j) aug c = SKSharp.shortResidual f t G i j aug c := by
  have hf : SKSharp.shortReplacement f t G (π i) (π j) aug c =
      SKSharp.shortReplacement f t G i j aug c := funext (rep_perm f t G π i j aug c)
  simp only [SKSharp.shortResidual, hf]

private theorem augmented_pool (hlim : SKSharp.ShortReplacementLimitStatement) {s n}
    {x : SKSharp.ShortCase s n} (f : SKSharp.ShortFrame x) (h i j : ℕ)
    (hi : i ∈ SKSharp.shortTiePool) (hj : j ∈ SKSharp.shortTiePool) (hij : i ≠ j)
    (c : SKSharp.ShortLocation) :
    Measurable (fun y : ↥({t ∈ jointDomain x.D h (· ≤ ·) | ∀ l, t.1 l < t.2} ×ˢ
        {G : JointTest h x.D.N | SKSharp.shortTieIgnores x.D G}) =>
      SKSharp.shortResidual f y.val.1 y.val.2 i j true c) := by
  have hR := rep_meas f h i j true c
  refine measurable_of_tendsto_metrizable
    (f := fun m y => SKSharp.shortReplacement f y.val.1 y.val.2 i j true c (rSeq m y.val.1.2))
    (fun m => ?_) (tendsto_pi_nhds.mpr fun y => ?_)
  · have hz : Measurable (fun y : JointTimes h × JointTest h x.D.N => ((y.1, y.2, rSeq m y.1.2) :
        Par h x.D.N)) :=
      measurable_fst.prodMk (measurable_snd.prodMk ((measurable_rSeq m).comp measurable_fst.snd))
    exact (hR.comp hz).comp measurable_subtype_coe
  · obtain ⟨⟨t, G⟩, ⟨ht, hG⟩⟩ := y
    have hl := hlim f h t ht.1 ht.2 G hG i hi j hj hij c
    have h1 : t.2 < 1 := (ht.1.2 t.2 (by simp)).1.2
    exact hl.comp (tendsto_rSeq t.2 h1)

public theorem ShortResidualBorel : SKSharp.ShortResidualBorelStatement := by
  intro hlim s n x f h i j hij aug c
  dsimp only
  cases aug
  · have hR := rep_meas f h i j false c
    have hm : Measurable (fun y : JointTimes h × JointTest h x.D.N =>
        SKSharp.shortResidual f y.1 y.2 i j false c) := by
      have hz : Measurable (fun y : JointTimes h × JointTest h x.D.N => ((y.1, y.2, y.1.2) :
          Par h x.D.N)) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
      have hh := hR.comp hz
      exact hh
    exact hm.comp measurable_subtype_coe
  · obtain ⟨π, hπi, hπj⟩ := perm_pair hij (show (0:ℕ) ≠ 1 by decide)
    have hfun : (fun y : ↥({t ∈ jointDomain x.D h (· ≤ ·) | ∀ l, t.1 l < t.2} ×ˢ
        {G : JointTest h x.D.N | SKSharp.shortTieIgnores x.D G}) =>
          SKSharp.shortResidual f y.val.1 y.val.2 i j true c) =
        (fun y => SKSharp.shortResidual f y.val.1 y.val.2 0 1 true c) := by
      funext y
      have hp := shortResidual_perm f y.val.1 y.val.2 π i j true c
      rw [hπi, hπj] at hp
      exact hp.symm
    rw [hfun]
    exact augmented_pool hlim f h 0 1 (by decide) (by decide) (by decide) c

end SKSharp.Short.Proofs
