module
public import SKUpper.Assemblies.II.RestartProfileKernelConvergence
public import SKUpper.Assemblies.II.RestartTestedCovarianceConvergence
public import SKUpper.Assemblies.II.MarkedLimitMovingGridV2

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter QuantitativePaper Set
open scoped ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 700000

theorem restartedEventProbability_norm_le_one {D G : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (hN : G.N = D.N) (a q : Level)
    (E : Ω → Configuration D.N → Bool) (ω : Ω) :
    ‖X.restartedEventProbability G hN a q E ω‖ ≤ 1 := by
  unfold ElapsedExperiment.restartedEventProbability
  dsimp only
  generalize h : pinRestartSpin G _ _ _ = κ
  have : IsProbabilityMeasure κ := h ▸ by
    unfold pinRestartSpin
    infer_instance
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun σ _ => by split <;> positivity)]
  calc
    _ ≤ ∑ σ, κ.real {σ} := Finset.sum_le_sum fun σ _ => by
      split
      · exact le_rfl
      · exact measureReal_nonneg
    _ = 1 := by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

theorem measurable_restartedEventProbability_of_shifted {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (L : MarkedLimitShiftedStartingStateStatement)
    (X : ElapsedExperiment D Ω) (profile : Profile D.s)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a q : Level}
    (hX : X.IsCompatible a) {E : Ω → Configuration D.N → Bool} (hE : X.Event E) :
    Measurable (X.restartedEventProbability (atProfile D profile) rfl a q E) := by
  let G := atProfile D profile
  let g : Ω → Couplings D.N × ℝ := fun ω => (X.sample ω).1.1
  let w : Ω → VectorBrownianSample D.N := fun ω => (X.sample ω).1.2
  let x : Ω → Field D.N := fun ω => WithLp.toLp 2 (elapsedField D a (X.sample ω))
  have hg : Measurable g := hX.1.fst.fst
  have hx0 : Measurable (fun ω => elapsedField D a (X.sample ω)) :=
    (measurable_pi_apply (⟨a, le_rfl⟩ : {r : Level // a ≤ r})).comp hX.2.2.2.2.1.fst
  have hx : Measurable x := (WithLp.measurable_toLp 2 _).comp hx0
  have hw : Measurable w := hX.1.fst.snd
  have hField : Measurable (fun ω => pinRestartField G (g ω) a q (x ω) (w ω)) :=
    (L.2 G hN hρ).1.comp
      (hg.prodMk (measurable_const.prodMk (measurable_const.prodMk (hx.prodMk hw))))
  change Measurable (fun ω => ∑ σ : Configuration D.N,
    if E ω σ then (pinRestartSpin G (g ω) q
      (pinRestartField G (g ω) a q (x ω) (w ω))).real {σ} else 0)
  apply Finset.measurable_sum
  intro σ _
  let spinKernel (u : (Couplings D.N × ℝ) × Level × Field D.N) :=
    pinRestartSpin G u.1 u.2.1 u.2.2
  have hK : Measurable spinKernel := (L.2 G hN hρ).2.2.1
  have hLead : Measurable (fun ω => (g ω, q, pinRestartField G (g ω) a q (x ω) (w ω))) :=
    hg.prodMk (measurable_const.prodMk hField)
  exact (((Measure.measurable_coe (measurableSet_singleton σ)).comp (hK.comp hLead)).ennreal_toReal).ite
    ((hE σ).mono hX.2.2.2.1 le_rfl (measurableSet_singleton true)) measurable_const

theorem restartedEventProbability_tendsto_native
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    {fixed : Set Level} (M : RetainedMesh fixed) (hM : NestedRightRounding M)
    {a q : Level} (haq : a ≤ q) (E : Ω → Configuration D.N → Bool) (ω : Ω)
    {qj : ℕ → Level} (hq : Tendsto qj atTop (𝓝 q)) (hqa : ∀ j, a ≤ qj j) :
    Tendsto (fun n => X.restartedEventProbability (pinRoundedTrial D M n) rfl a (qj n) E ω)
      atTop (𝓝 (X.restartedEventProbability D rfl a q E ω)) := by
  unfold ElapsedExperiment.restartedEventProbability
  dsimp only
  apply tendsto_finsetSum
  intro σ _
  by_cases h : E ω σ
  · simp only [h, ite_true]
    exact pinRestartSpin_tendsto_same_entry D M hM (X.sample ω).1.1 a
      (WithLp.toLp 2 (elapsedField D a (X.sample ω))) (X.sample ω).1.2 haq σ hq hqa
  · simp only [h, Bool.false_eq_true, ite_false]
    exact tendsto_const_nhds

private theorem square_limit_of_ae_pointwise {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) (p : Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hp : Measurable p)
    (hB : ∀ n ω, ‖f n ω‖ ≤ 1) (hP : ∀ ω, ‖p ω‖ ≤ 1)
    (h : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (p ω))) :
    Tendsto (fun n => ∫ ω, (f n ω - p ω)^2 ∂P) atTop (𝓝 0) := by
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => (f n ω - p ω)^2) (f := fun _ => 0) (fun _ => 4)
      (fun n => (((hf n).sub hp).pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := (norm_sub_le (f n ω) (p ω)).trans (add_le_add (hB n ω) (hP ω))
        have ht : ‖f n ω - p ω‖ ≤ 2 := hb.trans_eq (by norm_num)
        have he := pow_le_pow_left₀ (norm_nonneg (f n ω - p ω)) ht 2
        simpa only [Real.norm_eq_abs, sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using he)
      (.of_forall fun ω => by
        simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using ((h ω).sub_const (p ω)).pow 2))

theorem restartedEventProbability_square_tendsto_native
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (L : MarkedLimitShiftedStartingStateStatement)
    (X : ElapsedExperiment D Ω) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {fixed : Set Level} (M : RetainedMesh fixed) (hM : NestedRightRounding M)
    {a q : Level} (haq : a ≤ q) (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    {qj : ℕ → Level} (hq : Tendsto qj atTop (𝓝 q)) (hqa : ∀ j, a ≤ qj j) :
    Tendsto (fun n => ∫ ω,
      (X.restartedEventProbability (pinRoundedTrial D M n) rfl a (qj n) E ω -
        X.restartedEventProbability D rfl a q E ω)^2 ∂(X.law : Measure Ω)) atTop (𝓝 0) := by
  let P := (X.law : Measure Ω)
  let p := X.restartedEventProbability D rfl a q E
  let f (n : ℕ) := X.restartedEventProbability (pinRoundedTrial D M n) rfl a (qj n) E
  have hp : Measurable p :=
    measurable_restartedEventProbability_of_shifted L X D.profile hN hρ (q := q) hX hE
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_restartedEventProbability_of_shifted L X (pinRoundedTrial D M n).profile
      hN hρ (q := qj n) hX hE
  refine square_limit_of_ae_pointwise P f p hf hp ?_ ?_ ?_
  · exact fun n => restartedEventProbability_norm_le_one (G := pinRoundedTrial D M n) X rfl a (qj n) E
  · exact restartedEventProbability_norm_le_one (G := D) X rfl a q E
  · exact fun ω => restartedEventProbability_tendsto_native X M hM haq E ω hq hqa

theorem ae_eq_of_two_square_limits {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (p g : Ω → ℝ)
    (hf : ∀ n, MemLp (f n) 2 P) (hp : MemLp p 2 P) (hg : MemLp g 2 P)
    (hP : Tendsto (fun n => ∫ ω, (f n ω - p ω)^2 ∂P) atTop (𝓝 0))
    (hG : Tendsto (fun n => ∫ ω, (f n ω - g ω)^2 ∂P) atTop (𝓝 0)) :
    p =ᵐ[P] g := by
  have hi : Integrable (fun ω => (p ω - g ω)^2) P := (hp.sub hg).integrable_sq
  have hle (n : ℕ) : (∫ ω, (p ω - g ω)^2 ∂P) ≤
      2 * ((∫ ω, (f n ω - p ω)^2 ∂P) + ∫ ω, (f n ω - g ω)^2 ∂P) := by
    have hp' : Integrable (fun ω => (f n ω - p ω)^2) P := ((hf n).sub hp).integrable_sq
    have hg' : Integrable (fun ω => (f n ω - g ω)^2) P := ((hf n).sub hg).integrable_sq
    have hSplit : (∫ ω, 2 * ((f n ω - p ω)^2 + (f n ω - g ω)^2) ∂P) =
        2 * ((∫ ω, (f n ω - p ω)^2 ∂P) + ∫ ω, (f n ω - g ω)^2 ∂P) := by
      rw [integral_const_mul, integral_add hp' hg']
    rw [← hSplit]
    apply integral_mono_ae hi (hp'.add hg' |>.const_mul 2)
    refine .of_forall fun ω => ?_
    change (p ω - g ω)^2 ≤ 2 * ((f n ω - p ω)^2 + (f n ω - g ω)^2)
    nlinarith [sq_nonneg (2 * f n ω - p ω - g ω)]
  have hlim : Tendsto (fun n => 2 * ((∫ ω, (f n ω - p ω)^2 ∂P) +
      ∫ ω, (f n ω - g ω)^2 ∂P)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul (hP.add hG)
  have hZ : (∫ ω, (p ω - g ω)^2 ∂P) = 0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall hle)) (integral_nonneg fun ω => sq_nonneg _)
  have hfun := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω => sq_nonneg (p ω - g ω)) hi).mp hZ
  filter_upwards [hfun] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

theorem eventProjection_memLp_probability {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level}
    {E : Ω → Configuration D.N → Bool}
    (hle : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))) :
    MemLp (X.project a q (X.eventIndicator E)) 2 (X.law : Measure Ω) := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let : IsFiniteMeasure Q := ⟨show P univ < ⊤ from measure_lt_top _ _⟩
  let f : Ωc → ℝ := X.eventIndicator E
  let p : Ωc → ℝ := Q[f | X.past a q]
  have hYbd : ∀ᵐ ω ∂Q, ‖f ω‖ ≤ 1 := .of_forall fun ω => by
    dsimp only [f, ElapsedExperiment.eventIndicator]
    split <;> norm_num
  have hcm : AEMeasurable (X.project a q (X.eventIndicator E)) P := by
    have hf := ((stronglyMeasurable_condExp (μ := Q) (m := X.past a q) (f := f)).mono hle).measurable
    exact (show NullMeasurable (X.project a q (X.eventIndicator E)) P from hf).aemeasurable
  have hcb : ∀ᵐ ω ∂P, ‖X.project a q (X.eventIndicator E) ω‖ ≤ 1 := by
    change ∀ᵐ ω ∂Q, ‖p ω‖ ≤ 1
    exact ae_bdd_norm_condExp_of_ae_bdd_norm hYbd
  exact MemLp.of_bound hcm.aestronglyMeasurable 1 hcb

theorem restartedEventProbability_square_tendsto_project
    (L : MarkedLimitShiftedStartingStateStatement) (R : RestartInnovationRestartLimitStatement)
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b q : Level} (hab : a < b) (haq : a ≤ q)
    (hX : X.IsCompatible a) {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    (hle : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))) :
    ∀ {fixed : Set Level} (M : RetainedMesh fixed), NestedRightRounding M →
    ∀ (qj : ℕ → Level), Tendsto qj atTop (𝓝 q) → (∀ j, a ≤ qj j) →
    Tendsto (fun n => ∫ ω,
      (X.restartedEventProbability (pinRoundedTrial D M n) rfl a (qj n) E ω -
        X.project a q (X.eventIndicator E) ω)^2 ∂(X.law : Measure Ω)) atTop (𝓝 0) := by
  let fixed₀ : Set Level := {a,b}
  obtain ⟨M₀, hM₀⟩ := exists_nestedRightRounding fixed₀
    (Set.Finite.insert a (Set.finite_singleton b))
  have ha₀ : a ∈ fixed₀ := by simp [fixed₀]
  have hb₀ : b ∈ fixed₀ := by simp [fixed₀]
  let P := (X.law : Measure Ω)
  let p := X.project a q (X.eventIndicator E)
  let g := X.restartedEventProbability D rfl a q E
  let f (n : ℕ) := X.restartedEventProbability (pinRoundedTrial D M₀ n) rfl a (M₀.round n q) E
  have hp : MemLp p 2 P := eventProjection_memLp_probability (E := E) X hle
  have hg : MemLp g 2 P := MemLp.of_bound
    (measurable_restartedEventProbability_of_shifted L X D.profile hN hρ (q := q) hX hE).aestronglyMeasurable
    1 (.of_forall (restartedEventProbability_norm_le_one (G := D) X rfl a q E))
  have hf (n : ℕ) : MemLp (f n) 2 P := MemLp.of_bound
    (measurable_restartedEventProbability_of_shifted L X
      (pinRoundedTrial D M₀ n).profile hN hρ (q := M₀.round n q) hX hE).aestronglyMeasurable
    1 (.of_forall (restartedEventProbability_norm_le_one (G := pinRoundedTrial D M₀ n) X rfl a (M₀.round n q) E))
  have hP : Tendsto (fun n => ∫ ω, (f n ω - p ω)^2 ∂P) atTop (𝓝 0) :=
    (R D hN hρ Ω X a b hab hX).2 fixed₀ M₀ hM₀ ha₀ hb₀ E hE q haq true
  have hround : Tendsto (fun n => M₀.round n q) atTop (𝓝 q) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [M₀.uniform (ε / 2) (by positivity)] with n hn
    exact (hn q).trans_lt (half_lt_self hε)
  have hG : Tendsto (fun n => ∫ ω, (f n ω - g ω)^2 ∂P) atTop (𝓝 0) :=
    restartedEventProbability_square_tendsto_native L X hN hρ M₀ hM₀ haq hX hE
      hround (fun n => haq.trans (hM₀.1 n q))
  have he : p =ᵐ[P] g := ae_eq_of_two_square_limits P f p g hf hp hg hP hG
  intro fixed M hM qj hq hqa
  refine (restartedEventProbability_square_tendsto_native L X hN hρ M hM haq hX hE hq hqa).congr
    (fun n => integral_congr_ae (he.mono fun ω hω => ?_))
  change (_ - g ω)^2 = (_ - p ω)^2
  rw [hω]

end SKUpper
