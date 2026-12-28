module
public import SKUpper.Assemblies.II.MarkedLimitMovingGridV2
public import QuantitativePaper.VectorMeasureHessianProcess
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace QuantitativePaper QuantitativeFollowup
open scoped Topology NNReal ENNReal

namespace SKUpper

private theorem measurable_pinObservables (D : Trial) (q : Level) :
    Measurable (pinObservables D q) := by
  have hjoint := measurable_vectorMeasureJointState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal
  have hmean := (adapted_vectorMeasureSpinMean (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) q).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hmean_coord (i : Fin D.N) : Measurable (fun w => spinMean D q w i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hmean
  have hhess := (adapted_vectorMeasureHessianProcess (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) q).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hhess_coord (i j : Fin D.N) : Measurable (fun w => spinHessian D q w i j) :=
    (EuclideanSpace.proj i).continuous.measurable.comp
      (((ContinuousLinearMap.apply ℝ (Field D.N)) (EuclideanSpace.single j 1)).continuous.measurable.comp hhess)
  have hweight (σ : Configuration D.N) : Measurable (fun w => restartSpinWeight D q w σ) :=
    (((cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q).measurable_coe
      (measurableSet_singleton σ)).comp hjoint).ennreal_toReal
  have hcov_coord (i j : Fin D.N) : Measurable (fun w => spinCovariance D q w i j) :=
    (Finset.measurable_sum _ (fun σ _ =>
      (hweight σ).const_mul (Paper.spinSign (σ i) * Paper.spinSign (σ j)))).sub
        ((hmean_coord i).mul (hmean_coord j))
  exact hjoint.snd.prodMk ((Measurable.of_eval hmean_coord).prodMk
    ((Measurable.of_eval (fun i => Measurable.of_eval (hhess_coord i))).prodMk
      (Measurable.of_eval (fun i => Measurable.of_eval (hcov_coord i)))))

def MarkedLimitMovingObservableStabilityStatementV2 : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (profiles : ℕ → Profile D.s), Tendsto (fun n => (profiles n).val) atTop (𝓝 D.profile.val) →
    ∀ (w : VectorDisorderBrownianSample D.N) (q : Level) (levels : ℕ → Level),
      Tendsto levels atTop (𝓝 q) →
      Tendsto (fun n => pinObservables (atProfile D (profiles n)) (levels n) w)
        atTop (𝓝 (pinObservables D q w))

private theorem continuous_pinObservables_of_stability
    (stable : MarkedLimitMovingObservableStabilityStatementV2)
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (w : VectorDisorderBrownianSample D.N) :
    Continuous (fun q => pinObservables D q w) := by
  apply SeqContinuous.continuous
  intro qs q hq
  exact stable D hN hρ (fun _ => D.profile) tendsto_const_nhds w q qs hq

private theorem measurableSet_exists_dist_pinObservables_gt
    (D : Trial) (profile : Profile D.s) (R : Level → Level) (δ : ℝ)
    (hD : ∀ w, Continuous (fun q => pinObservables D q w))
    (hE : ∀ w, Continuous (fun q => pinObservables (atProfile D profile) q w)) :
    MeasurableSet {w : PinReference D.N | ∃ q : Level,
      δ < dist (pinObservables (atProfile D profile) (R q) w.1) (pinObservables D q w.1)} := by
  let E := atProfile D profile
  let graph := Set.range fun q : Level => (R q, q)
  obtain ⟨dense, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense graph
  have hset : {w : PinReference D.N | ∃ q : Level,
      δ < dist (pinObservables E (R q) w.1) (pinObservables D q w.1)} =
      ⋃ z ∈ dense, {w | δ < dist (pinObservables E z.val.1 w.1) (pinObservables D z.val.2 w.1)} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      let V : Set graph := {z | δ < dist (pinObservables E z.val.1 w.1) (pinObservables D z.val.2 w.1)}
      have hV : IsOpen V := isOpen_lt continuous_const
        (((hE w.1).comp (continuous_fst.comp continuous_subtype_val)).dist
          ((hD w.1).comp (continuous_snd.comp continuous_subtype_val)))
      obtain ⟨z, hzV, hzd⟩ := hdense.inter_open_nonempty V hV ⟨⟨(R q,q), ⟨q,rfl⟩⟩, hq⟩
      exact ⟨z, hzd, hzV⟩
    · rintro ⟨z, _, hz⟩
      have hz' := z.property
      rcases hz' with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      change δ < dist (pinObservables E (R q, q).1 w.1) (pinObservables D (R q, q).2 w.1)
      rw [show (R q, q) = z.val from hq]
      exact hz
  change MeasurableSet {w : PinReference D.N | ∃ q : Level,
    δ < dist (pinObservables E (R q) w.1) (pinObservables D q w.1)}
  rw [hset]
  exact MeasurableSet.biUnion hcount (fun z _ => measurableSet_lt measurable_const
    (((measurable_pinObservables E z.val.1).comp measurable_fst).dist
      ((measurable_pinObservables D z.val.2).comp measurable_fst)))

private theorem tendsto_dist_pinObservables_event_of_stability
    (stable : MarkedLimitMovingObservableStabilityStatementV2)
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (profiles : ℕ → Profile D.s) (hprofiles : Tendsto (fun n => (profiles n).val) atTop (𝓝 D.profile.val))
    (R : ℕ → Level → Level) (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, dist (R n q) q < ε)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => pinReferenceLaw D.N {w | ∃ q : Level,
      δ < dist (pinObservables (atProfile D (profiles n)) (R n q) w.1) (pinObservables D q w.1)})
      atTop (𝓝 0) := by
  let U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have : IsFiniteMeasure (pinReferenceLaw D.N) := by
    change IsFiniteMeasure ((vectorDisorderBrownianMeasure D.N).prod U)
    infer_instance
  have hcont := continuous_pinObservables_of_stability stable D hN hρ
  have hcont_n (n : ℕ) := continuous_pinObservables_of_stability stable (atProfile D (profiles n)) hN hρ
  rw [← measure_empty (μ := pinReferenceLaw D.N)]
  refine tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (pinReferenceLaw D.N)
    (fun n => measurableSet_exists_dist_pinObservables_gt D (profiles n) (R n) δ hcont (hcont_n n)) ?_
  intro w
  simp only [mem_empty_iff_false, iff_false, mem_ofPred_eq]
  by_contra hbad
  have hfreq := not_eventually.mp hbad
  simp only [not_not] at hfreq
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hfreq
  choose levels hlevels using hψbad
  obtain ⟨q, φ, hφ, hq⟩ := SeqCompactSpace.tendsto_subseq levels
  have hindices := (hψ.comp hφ).tendsto_atTop
  have hRounded : Tendsto (fun k => R (ψ (φ k)) (levels (φ k))) atTop (𝓝 q) := by
    rw [Metric.tendsto_nhds] at hq ⊢
    intro ε hε
    filter_upwards [hindices.eventually (hR (ε / 2) (by positivity)),
      hq (ε / 2) (by positivity)] with k hk hqk
    have hpart := hk (levels (φ k))
    simp only [Function.comp_apply] at hpart hqk
    exact (dist_triangle _ (levels (φ k)) _).trans_lt (by linarith)
  have hl := stable D hN hρ (fun k => profiles (ψ (φ k))) (hprofiles.comp hindices)
    w.1 q _ hRounded
  have hr := ((hcont w.1).tendsto q).comp hq
  have hdist := hl.dist hr
  rw [dist_self] at hdist
  obtain ⟨k, hk⟩ := (hdist.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_gt (hlevels (φ k))) hk

theorem markedLimitMovingGridObservables_of_stability :
    MarkedLimitMovingObservableStabilityStatementV2 → MarkedLimitMovingGridObservablesStatementV2 := by
  intro stable D hN hρ fixed M _ δ hδ
  let profiles : ℕ → Profile D.s := fun n => (pinRoundedTrial D M n).profile
  have hprofiles := tendsto_pinRoundedTrial_profile D M
  constructor
  · exact tendsto_dist_pinObservables_event_of_stability stable D hN hρ profiles hprofiles
      (fun _ q => q) (fun ε hε => .of_forall fun _ _ => by simpa using hε) δ hδ
  · apply tendsto_dist_pinObservables_event_of_stability stable D hN hρ profiles hprofiles M.round _ δ hδ
    intro ε hε
    filter_upwards [M.uniform (ε/2) (by positivity)] with n hn
    intro q
    change |(M.round n q : ℝ) - (q : ℝ)| < ε
    exact (hn q).trans_lt (half_lt_self hε)

end SKUpper
