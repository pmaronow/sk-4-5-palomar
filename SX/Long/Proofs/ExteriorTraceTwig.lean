module
public import SX.Long.Statements.ExteriorTwig
import HeatCompactChoiceLimit
import HeatCompactBound
import SpineOrder
import SitesNative
import ShortMixedObservable
import HeatEndpointCumulants
import HeatPairTrialMarginal
import KPlacementRectangleWeight

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKSharp.Heat CompactShape
open scoped Topology Classical

section Generic

variable {X : Type}

private theorem choose_cont {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hν : ∀ p, ν {p} = 0) (s : ℝ)
    (F : Y → CompactTree X → ℝ)
    (hF : ∀ t : CompactShape X, Continuous (fun z : Y × clocks t => F z.1 (CompactShape.realize t z.2)))
    (hB : ∀ m, ∃ C ≥ 0, ∀ y T, CompactTree.size T ≤ m → ‖F y T‖ ≤ C)
    (a : Y → ClockLevel) (ha : Continuous a) (x : X) (t : CompactShape X) :
    Continuous (fun z : Y × clocks t =>
      CompactTree.choose (.ofFree s ν) x (a z.1) (CompactShape.realize t z.2) (F z.1)) := by
  let _ := clockSecondCountable t
  refine continuous_iff_continuousAt.mpr fun z0 => ?_
  let T : TreeTests (𝓝 z0) X :=
    { grid := fun k => F k.1
      limit := F z0.1
      measurable := fun k t' => by
        let _ := clockSecondCountable t'
        let _ := clockBorel t'
        exact ((hF t').comp (continuous_const.prodMk continuous_id)).measurable
      bounded := fun m => by
        obtain ⟨C, hC, h⟩ := hB m
        exact ⟨C, hC, fun k T hT => h k.1 T hT⟩
      converge := fun t' q Q hq => by
        have hq' := (clockTendsto_iff t' q Q).mp hq
        exact (hF t').continuousAt.tendsto.comp
          ((continuous_fst.continuousAt.tendsto.comp tendsto_id).prodMk_nhds hq') }
  have h := TreeTests.choose_converge T hν (fun _ => id) (fun _ => measurable_id)
    (fun _ => tendsto_const_nhds) s x (a := fun k => a k.1)
    ((ha.comp continuous_fst).continuousAt.tendsto) t (q := fun k => k.2) (Q := z0.2)
    ((clockTendsto_iff t _ _).mpr continuous_snd.continuousAt.tendsto)
  simp only [Measure.map_id] at h
  exact h

private theorem choose_bdd (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ) {Y : Type*}
    (F : Y → CompactTree X → ℝ)
    (hB : ∀ m, ∃ C ≥ 0, ∀ y T, CompactTree.size T ≤ m → ‖F y T‖ ≤ C)
    (a : Y → ClockLevel) (x : X) :
    ∀ m, ∃ C ≥ 0, ∀ y T, CompactTree.size T ≤ m →
      ‖CompactTree.choose (.ofFree s ν) x (a y) T (F y)‖ ≤ C := by
  intro m
  obtain ⟨C, hC, h⟩ := hB (m+2)
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := by dsimp [w, CompactWeights.ofFree]; infer_instance
  have hw := CompactWeights.ofFree_bounded s ν
  have hb : 0 ≤ ‖s‖+ν.real univ := add_nonneg (norm_nonneg _) measureReal_nonneg
  have hc : 0 ≤ ν.real univ := measureReal_nonneg
  refine ⟨(1+(‖s‖+ν.real univ)+ν.real univ)*(m:ℝ)^2*C, by positivity, fun y T hT => ?_⟩
  refine (CompactTree.choose_bound w hw hC x (a y) T (F y)
    (fun u hu => h y u (hu.trans (Nat.add_le_add_right hT 2)))).trans ?_
  have hT' : (T.size:ℝ) ≤ m := by exact_mod_cast hT
  have hT₂ : (T.size:ℝ)^2 ≤ (m:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT' _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₂ (by positivity)) hC

private theorem choose_twig_bound (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (f : CompactTree X → ℝ) (hf : ∀ T, ‖f T‖ ≤ B) (a : ClockLevel) (x z : X) :
    ‖CompactTree.choose (.ofFree s ν) x a (CompactTree.twig z) f‖ ≤
      (1+(‖s‖+ν.real univ)+ν.real univ)*B := by
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := by dsimp [w, CompactWeights.ofFree]; infer_instance
  have hw := CompactWeights.ofFree_bounded s ν
  have h := CompactTree.choose_bound w hw hB0 x a (CompactTree.twig z) f (fun u _ => hf u)
  simpa [CompactTree.twig, CompactTree.size] using h

private theorem run_order (w : CompactWeights) (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (hT : Deletion.Ordered a T) (f g : CompactTree X → ℝ)
    (e : ∀ U, Deletion.Ordered a U → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact e T hT
  | cons x xs ih =>
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x a T hT _ _ (fun U hU => ih U hU)

end Generic

section Chain

open SKSharp.LongTwig

private theorem pack_shape (u : Choice) (SU SV SW : CompactShape X) :
    ∃ (S : CompactShape X) (φ : ClockLevel × ClockLevel × clocks SU × clocks SV × clocks SW → clocks S),
      Continuous φ ∧ ∀ x, pack x.1 x.2.1 u (CompactShape.realize SU x.2.2.1)
        (CompactShape.realize SV x.2.2.2.1) (CompactShape.realize SW x.2.2.2.2) =
          CompactShape.realize S (φ x) := by
  obtain ⟨c, h, e, f⟩ := u
  cases c <;> cases h
  · exact ⟨.fork (.cons SU (.cons (.leaf (.inl (side true) ::ₘ 0))
        (.cons (.fork (.cons SV (.cons SW .nil))) .nil))),
      fun x => (x.2.1, (x.2.2.1, ((), ((x.1, (x.2.2.2.1, (x.2.2.2.2, ()))), ())))),
      by fun_prop, fun x => rfl⟩
  · exact ⟨.fork (.cons SU (.cons (.leaf (.inl (side true) ::ₘ 0))
        (.cons (.fork (.cons SW (.cons SV .nil))) .nil))),
      fun x => (x.2.1, (x.2.2.1, ((), ((x.1, (x.2.2.2.2, (x.2.2.2.1, ()))), ())))),
      by fun_prop, fun x => rfl⟩
  · exact ⟨.fork (.cons (.leaf (.inl (side false) ::ₘ 0)) (.cons SU
        (.cons (.fork (.cons SV (.cons SW .nil))) .nil))),
      fun x => (x.2.1, ((), (x.2.2.1, ((x.1, (x.2.2.2.1, (x.2.2.2.2, ()))), ())))),
      by fun_prop, fun x => rfl⟩
  · exact ⟨.fork (.cons (.leaf (.inl (side false) ::ₘ 0)) (.cons SU
        (.cons (.fork (.cons SW (.cons SV .nil))) .nil))),
      fun x => (x.2.1, ((), (x.2.2.1, ((x.1, (x.2.2.2.2, (x.2.2.2.1, ()))), ())))),
      by fun_prop, fun x => rfl⟩

variable (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hν : ∀ p, ν {p} = 0) (s : ℝ) (u : Choice)
  (P : ClockLevel → Tree → ℝ)
  (hP : ∀ t : CompactShape X, Continuous (fun z : ClockLevel × clocks t => P z.1 (CompactShape.realize t z.2)))
  {B : ℝ} (hB0 : 0 ≤ B) (hPB : ∀ q T, ‖P q T‖ ≤ B)

include hP in
private theorem inner_cont (SU SV SW : CompactShape X) :
    Continuous (fun z : (((ClockLevel × ClockLevel) × clocks SU) × clocks SV) × clocks SW =>
      P z.1.1.1.2 (pack z.1.1.1.1 z.1.1.1.2 u (CompactShape.realize SU z.1.1.2)
        (CompactShape.realize SV z.1.2) (CompactShape.realize SW z.2))) := by
  obtain ⟨S, φ, hφ, he⟩ := pack_shape u SU SV SW
  have hc : Continuous (fun z : (((ClockLevel × ClockLevel) × clocks SU) × clocks SV) × clocks SW =>
      P z.1.1.1.2 (CompactShape.realize S (φ (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2)))) :=
    (hP S).comp (f := fun z : (((ClockLevel × ClockLevel) × clocks SU) × clocks SV) × clocks SW =>
      ((z.1.1.1.2, φ (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2)) : ClockLevel × clocks S))
      (by fun_prop)
  refine hc.congr fun z => ?_
  exact (congrArg (P z.1.1.1.2) (he (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2))).symm

include hν hP hB0 hPB in
private theorem chain_cont (cN xN yN hN kN xM yM : X) :
    Continuous (fun z : ClockLevel × ClockLevel =>
      (CompactTree.twig cN).run (.ofFree s ν) z.2 [xN, yN] fun U =>
        (CompactTree.twig hN).run (.ofFree s ν) z.1 [xM] fun V =>
          (CompactTree.twig kN).run (.ofFree s ν) z.1 [yM] fun W =>
            P z.2 (pack z.1 z.2 u U V W)) := by
  let w := CompactWeights.ofFree s ν
  let K := 1+(‖s‖+ν.real univ)+ν.real univ
  have hK : 0 ≤ K := by positivity
  have h1 : ∀ SU SV : CompactShape X, Continuous
      (fun y : ((ClockLevel × ClockLevel) × clocks SU) × clocks SV =>
        CompactTree.choose w yM y.1.1.1 (CompactTree.twig kN) (fun W =>
          P y.1.1.2 (pack y.1.1.1 y.1.1.2 u (CompactShape.realize SU y.1.2)
            (CompactShape.realize SV y.2) W))) := by
    intro SU SV
    let _ := clockSecondCountable SU
    let _ := clockSecondCountable SV
    have h := choose_cont ν hν s (Y := ((ClockLevel × ClockLevel) × clocks SU) × clocks SV)
      (fun y W => P y.1.1.2 (pack y.1.1.1 y.1.1.2 u (CompactShape.realize SU y.1.2)
        (CompactShape.realize SV y.2) W))
      (fun SW => inner_cont u P hP SU SV SW)
      (fun _ => ⟨B, hB0, fun _ _ _ => hPB _ _⟩) (fun y => y.1.1.1) (by fun_prop) yM
      (.leaf (kN ::ₘ 0))
    exact h.comp (f := fun y => (y, ())) (continuous_id.prodMk continuous_const)
  have h2 : ∀ SU : CompactShape X, Continuous
      (fun y : (ClockLevel × ClockLevel) × clocks SU =>
        CompactTree.choose w xM y.1.1 (CompactTree.twig hN) (fun V =>
          CompactTree.choose w yM y.1.1 (CompactTree.twig kN) (fun W =>
            P y.1.2 (pack y.1.1 y.1.2 u (CompactShape.realize SU y.2) V W)))) := by
    intro SU
    let _ := clockSecondCountable SU
    have h := choose_cont ν hν s (Y := (ClockLevel × ClockLevel) × clocks SU)
      (fun y V => CompactTree.choose w yM y.1.1 (CompactTree.twig kN) (fun W =>
            P y.1.2 (pack y.1.1 y.1.2 u (CompactShape.realize SU y.2) V W)))
      (fun SV => h1 SU SV)
      (fun _ => ⟨K*B, by positivity, fun _ _ _ =>
        choose_twig_bound ν s hB0 _ (fun _ => hPB _ _) _ _ _⟩) (fun y => y.1.1) (by fun_prop) xM
      (.leaf (hN ::ₘ 0))
    exact h.comp (f := fun y => (y, ())) (continuous_id.prodMk continuous_const)
  let F3 : ClockLevel × ClockLevel → Tree → ℝ := fun y U =>
    CompactTree.choose w xM y.1 (CompactTree.twig hN) (fun V =>
      CompactTree.choose w yM y.1 (CompactTree.twig kN) (fun W => P y.2 (pack y.1 y.2 u U V W)))
  have hF3 : ∀ m, ∃ C ≥ 0, ∀ y T, CompactTree.size T ≤ m → ‖F3 y T‖ ≤ C := fun _ =>
    ⟨K*(K*B), by positivity, fun _ _ _ => choose_twig_bound ν s (by positivity) _
      (fun _ => choose_twig_bound ν s hB0 _ (fun _ => hPB _ _) _ _ _) _ _ _⟩
  have h4 := choose_cont ν hν s (Y := ClockLevel × ClockLevel) F3 h2 hF3 (fun y => y.2)
    continuous_snd yN
  have h5 := choose_cont ν hν s (Y := ClockLevel × ClockLevel)
    (fun y T => CompactTree.choose w yN y.2 T (F3 y)) h4
    (choose_bdd ν s F3 hF3 (fun y => y.2) yN) (fun y => y.2) continuous_snd xN (.leaf (cN ::ₘ 0))
  refine (h5.comp (f := fun y => (y, ())) (continuous_id.prodMk continuous_const)).congr fun z => ?_
  simp only [Function.comp, CompactTree.run]
  rfl

end Chain

section Payoff

open SKUpper SKSharp.Heat.Sites SKSharp.LongTwig SKSharp.UpperFlank QuantitativePaper
  QuantitativeFollowup ProbabilityTheory SKSharp.Thermal SKSharp.Heat.Spine

private theorem clipMean_eq (D : Trial) (H : ℝ) (q : Level) :
    clipMeanAt D H q =
      ∫ z : Configuration D.N × Configuration D.N,
        SKUpper.clip H (overlap D.N z.1 z.2 - expectedSelfOverlap D q)
        ∂(replicaLaw D q).map Prod.snd := by
  let μ := physicalLaw D
  let κ := terminalKernel D q
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let f := fun z : Configuration D.N × Configuration D.N =>
    SKUpper.clip H (overlap D.N z.1 z.2 - expectedSelfOverlap D q)
  have hf : Measurable f := measurable_of_finite f
  have hi : Integrable (f ∘ Prod.snd) (μ ⊗ₘ (κ ×ₖ κ)) :=
    (Integrable.of_finite : Integrable f ((μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd)).comp_measurable
      measurable_snd
  change (∫ p, pairClipAt D H q p ∂μ) = ∫ z, f z ∂(μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, pairClipAt D H q p ∂μ) = ∫ z, (f ∘ Prod.snd) z ∂(μ ⊗ₘ (κ ×ₖ κ))
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with p hp
  change pairClipAt D H q p = ∫ z, f z ∂(κ ×ₖ κ) p
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, pairClipAt]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
  rw [Kernel.prod_apply, ← singleton_prod_singleton, measureReal_prod_prod]
  change (jointSpinWeight D q p σ * jointSpinWeight D q p τ) * f (σ,τ) =
    (κ p).real {σ} * (κ p).real {τ} * f (σ,τ)
  rw [show κ p = _ from hp]
  rfl

private theorem expected_cont (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem clipMean_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) : Continuous (clipMeanAt D H) := by
  let f : Level → Configuration D.N × Configuration D.N → ℝ := fun q ω =>
    SKUpper.clip H (overlap D.N ω.1 ω.2 - expectedSelfOverlap D q)
  let M : Finset Bool := {false, true}
  have hfc : ∀ ω : Configuration D.N × Configuration D.N, Continuous (fun q => f q ω) := fun ω =>
    (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont H).comp
      (continuous_const.sub (expected_cont D))
  have he : ∀ q, clipMeanAt D H q = namedTrialEndpoint D hρ M
      (fun a => f q (readAssignment a false, readAssignment a true)) (Spine.pairSlot q false true) := by
    intro q
    rw [Spine.trialNamedEndpoint_pairFork D hρ q Bool.false_ne_true M (by simp [M]) (by simp [M]) (f q),
      clipMean_eq, integral_map measurable_snd.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
  let S : CompactShape Bool := .fork (.cons (.leaf (false ::ₘ 0)) (.cons (.leaf (true ::ₘ 0)) .nil))
  have hS : ∀ q : Level, Spine.pairSlot q false true =
      CompactShape.realize S ((q, ((), ((), ()))) : clocks S) := fun _ => rfl
  refine continuous_iff_continuousAt.mpr fun q0 => ?_
  rw [ContinuousAt, he q0, hS q0]
  refine Tendsto.congr (fun q => by rw [he q, hS q]) ?_
  exact endpointValue_tendsto (trialCompleted D hρ) D.s tendsto_const_nhds monotone_id rfl
    continuous_id (fun q => fun t _ z => f q (readAssignment (readNames M t z) false,
      readAssignment (readNames M t z) true))
    (fun t _ z => f q0 (readAssignment (readNames M t z) false,
      readAssignment (readNames M t z) true)) S
    (q := fun q => ((q, ((), ((), ()))) : clocks S)) (Q := ((q0, ((), ((), ()))) : clocks S))
    ((clockTendsto_iff S _ _).mpr ((continuous_id.prodMk continuous_const).continuousAt.tendsto))
    (fun σ => (hfc _).continuousAt.tendsto)

private theorem seed_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (w : O → Configuration D.N) :
    Continuous (fun q => LongTwig.seed D H q w) :=
  ((SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont H).comp
    (continuous_const.sub (expected_cont D))).sub (clipMean_cont D hρ H)

private theorem joint_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (A : Cavity.Labels)
    (t : CompactShape X) (σ : Outcome (Configuration D.N) t) :
    Continuous (fun z : Level × clocks t =>
      jointPhysicalTest D (LongTwig.seed D H z.1) A t z.2 σ) := by
  have h1 := jointPhysicalTest_continuous D (fun _ => (1:ℝ)) A t σ
  have h2 := seed_cont D hρ H (old (readName t σ))
  refine ((h2.comp continuous_fst).mul (h1.comp continuous_snd)).congr fun z => ?_
  simp only [jointPhysicalTest, one_mul]
  rfl

private theorem phys_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (A : Cavity.Labels)
    (t : CompactShape X) :
    Continuous (fun z : Level × clocks t =>
      clippedProductMoment D hρ D.profile.val (LongTwig.seed D H z.1) A (CompactShape.realize t z.2)) := by
  let _ := clockSecondCountable t
  have hJ := joint_cont D hρ H A t
  refine continuous_iff_continuousAt.mpr fun z0 => ?_
  have hq : clockTendsto (𝓝 z0) t (fun z => z.2) z0.2 :=
    (clockTendsto_iff t _ _).mpr continuous_snd.continuousAt.tendsto
  have hF : ∀ σ, Tendsto (fun z : Level × clocks t => jointPhysicalTest D (LongTwig.seed D H z.1) A t z.2 σ)
      (𝓝 z0) (𝓝 (jointPhysicalTest D (LongTwig.seed D H z0.1) A t z0.2 σ)) :=
    fun σ => (hJ σ).continuousAt.tendsto
  have h := endpointValue_tendsto (trialCompleted D hρ) D.s (μs := fun _ => D.profile.val)
    tendsto_const_nhds monotone_id rfl continuous_id
    (fun z : Level × clocks t => jointPhysicalTest D (LongTwig.seed D H z.1) A)
    (jointPhysicalTest D (LongTwig.seed D H z0.1) A) t hq hF
  exact h

private theorem scalar_cont {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (L : (O → Bool) → ℝ) (A : Cavity.Labels) (t : CompactShape X) :
    Continuous (fun c : clocks t => scalarFactor Q μ L A (CompactShape.realize t c)) := by
  let _ := clockSecondCountable t
  refine continuous_iff_continuousAt.mpr fun c0 => ?_
  unfold scalarFactor
  apply Cavity.cumulant_tendsto A
  intro b U _
  exact endpointValue_tendsto Q.scalarModel Q.floor tendsto_const_nhds Q.levelClock_mono
    Q.levelClock_zero Q.levelClock_continuous (fun _ => scalarObservable L b U)
    (scalarObservable L b U) t ((clockTendsto_iff t _ _).mpr tendsto_id)
    (fun σ => tendsto_const_nhds)

private noncomputable def payoffC (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (q : Level) (V : Tree) : ℝ :=
  scalarFactor Q D.profile.val (pair (current false) (current true)) {i,j} V *
    clippedProductMoment D ht D.profile.val (LongTwig.seed D H q) {i,j} V

private theorem payoffC_cont (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (t : CompactShape X) :
    Continuous (fun z : Level × clocks t => payoffC D ht Q H i j z.1 (CompactShape.realize t z.2)) :=
  ((scalar_cont Q D.profile.val _ _ t).comp continuous_snd).mul (phys_cont D ht H _ t)

private theorem payoffC_bound (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    {H : ℝ} (hH : 0 ≤ H) (i j : ℕ) (q : Level) (V : Tree) :
    ‖payoffC D ht Q H i j q V‖ ≤
      cumulantBound ({i,j} : Cavity.Labels) * ((2*H)*2^({i,j} : Cavity.Labels).card) := by
  unfold payoffC
  rw [norm_mul]
  refine mul_le_mul ?_ (clippedProductMoment_bound D ht D.profile.val (LongTwig.seed D H q)
    (by positivity) (fun w => by
      rw [Real.norm_eq_abs]
      exact centeredPairClipAt_bound D hH q _ _) _ V) (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs]
  exact abs_scalarFactor Q D.profile.val _ (fun w => (pair_abs _ _ w).le) _ V

private theorem pack_ordered (u : Choice) {p q : Level} (hqp : q ≤ p) {U V W : Tree}
    (hU : Deletion.Ordered q U) (hV : Deletion.Ordered p V) (hW : Deletion.Ordered p W) :
    Deletion.Ordered 0 (pack p q u U V W) := by
  obtain ⟨c, h, e, f⟩ := u
  cases c <;> cases h
  · exact ⟨bot_le, hU, trivial, ⟨hqp, hV, hW, trivial⟩, trivial⟩
  · exact ⟨bot_le, hU, trivial, ⟨hqp, hW, hV, trivial⟩, trivial⟩
  · exact ⟨bot_le, trivial, hU, ⟨hqp, hV, hW, trivial⟩, trivial⟩
  · exact ⟨bot_le, trivial, hU, ⟨hqp, hW, hV, trivial⟩, trivial⟩

end Payoff

open SKUpper SKSharp.Heat.Sites SKSharp.LongTwig SKSharp.Heat.MarkedNames QuantitativeFollowup in
public theorem ExteriorTraceTwig : SKSharp.Long.Exterior.TraceTwigStatement := by
  intro D m hm hN ht hc mass H hH i j hij u
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hν : ∀ p, ν {p} = 0 := Placement.trialFree_atomless D hc.2.2.2.2.1 mass
  let Q := CompactRow.ofTrial D hm ht hc
  have hcont := chain_cont ν hν D.s u (payoffC D ht.1 Q H i j) (payoffC_cont D ht.1 Q H i j)
    (by positivity) (payoffC_bound D ht.1 Q hH.le i j)
    (.inl (side u.1)) (mark i u.2.2.1) (mark j u.2.2.2) (.inl (current u.2.1))
    (.inl (current (!u.2.1))) (mark i (!u.2.2.1)) (mark j (!u.2.2.2))
  refine hcont.continuousOn.congr fun z hz => ?_
  simp only [grouped]
  refine run_order _ _ _ _ (by exact trivial) _ _ fun U hU => ?_
  refine run_order _ _ _ _ (by exact trivial) _ _ fun V hV => ?_
  refine run_order _ _ _ _ (by exact trivial) _ _ fun W hW => ?_
  unfold payoff payoffC
  congr 1
  exact (clippedProductMoment_eq D ht.1 (LongTwig.seed D H z.2) {i,j} _
    (Sites.forward 0 _ (pack_ordered u hz.2.1 hU hV hW))).symm

end SKSharp.Long.Proofs
