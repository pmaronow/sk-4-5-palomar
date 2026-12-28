module
public import SKUpper.Statements.II.RestartStrictFutureRawPhysicalPairingsV4
public import SKUpper.Assemblies.II.RestartActualFiniteMixedReduction
public import SKUpper.Assemblies.II.RestartActualScoreProjection
public import SKUpper.Assemblies.II.RestartEndpointFreeProbability
public import SKUpper.Assemblies.II.RestartEndpointFreeTerminalPairing
public import SKUpper.Assemblies.II.RestartRoundedTestedCovarianceLimit
public import SKUpper.Assemblies.II.RestartTestedScoreConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1700000

private theorem elapsed_clock_ae_ge (q b : Level) : ∀ᵐ t ∂elapsedMeasure q b, q ≤ t := by
  unfold elapsedMeasure
  apply (ae_map_iff continuous_projIcc.measurable.aemeasurable (measurableSet_Ici (a := q))).2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h01 : t ∈ Icc (0 : ℝ) 1 := ⟨q.property.1.trans ht.1, ht.2.trans b.property.2⟩
  rw [projIcc_of_mem _ h01]
  exact ht.1

private theorem pureDyadic_round_tendsto (r : Level) :
    Tendsto (fun j => restartPureDyadicMesh.round j r) atTop (𝓝 r) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [restartPureDyadicMesh.uniform (ε / 2) (by positivity)] with n hn
  change dist (restartPureDyadicMesh.round n r : ℝ) (r : ℝ) < ε
  rw [Real.dist_eq]
  exact (hn r).trans_lt (by linarith)

private theorem restart_raw_covariance_eq_scaled {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a q : Level)
    (E : Ω → Configuration D.N → Bool) (i : Fin D.N) (ω : Ω) :
    let G := pinRoundedTrial D restartPureDyadicMesh j
    restartedFiniteCurrentCov X j a (fun σ => Paper.spinSign (σ i)) E (q,ω) =
      Real.sqrt D.N * pinRestartSpinCoordinateCovariance G (X.restartEnteringState a ω).1 q
        (restartFiberField (D := D) X j a q (ω,X.stoppedWiener a ω)) (E ω) i := by
  intro G
  let s := Real.sqrt (D.N : ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.positiveSize)).ne'
  let K : Measure (Configuration D.N) := pinRestartSpin G (X.restartEnteringState a ω).1 q
    (restartFiberField (D := D) X j a q (ω, X.stoppedWiener a ω))
  let v (σ : Configuration D.N) := Paper.spinSign (σ i)
  let w := restartFiberEvent (D := D) E ω
  change (∫ σ, v σ*w σ ∂K) - (∫ σ, v σ ∂K)*(∫ σ, w σ ∂K) =
    s * ((∫ σ, (v σ/s)*w σ ∂K) - (∫ σ, v σ/s ∂K)*(∫ σ, w σ ∂K))
  have h1 : (∫ σ, v σ / s ∂K) = s⁻¹ * ∫ σ, v σ ∂K := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => div_eq_inv_mul _ _)
  have h2 : (∫ σ, (v σ / s) * w σ ∂K) = s⁻¹ * ∫ σ, v σ * w σ ∂K := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    change (v σ / s) * w σ = s⁻¹ * (v σ * w σ)
    rw [div_eq_inv_mul, mul_assoc]
  rw [h1, h2]
  field_simp

theorem restartStrictFutureRawPhysicalPairingsV4_exact :
    RestartStrictFutureRawPhysicalPairingsV4Statement := by
  intro L R D hN hρ Ω m X a b hab hX E hE p ζ hζ C J hCm hJm hCb hJb hC hJ Pc Tc i s A has hsb hA
  let P : Measure Ω := X.law
  let Q := P.completion
  let v := fun σ : Configuration D.N => Paper.spinSign (σ i)
  let c := Real.sqrt ((1-oldTime D)*D.β^2)
  let N := Real.sqrt (D.N : ℝ)
  let k := Real.sqrt (clockMass D.N D.β D.ρ)
  let c₀ (z : Level × Ω) := C z i
  let j₀ (z : Level × Level × Ω) := J z i
  let score (z : Level × Ω) := k * (cdf D z.1 * c₀ z +
    ∫ r in Ioi z.1, j₀ (z.1,r,z.2) ∂freeMeasure D)
  let Li : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
  have hc₀ : Measurable c₀ := Li.continuous.measurable.comp hCm
  have hj₀ : Measurable j₀ := Li.continuous.measurable.comp hJm
  have hcb (z : Level × Ω) : ‖c₀ z‖ ≤ 2 :=
    (PiLp.norm_apply_le (C z) i).trans (hCb z)
  have hjb (z : Level × Level × Ω) : ‖j₀ z‖ ≤ 2 :=
    (PiLp.norm_apply_le (J z) i).trans (hJb z)
  obtain ⟨hScore, hScoreI, hScoreIc⟩ := restart_scalarScore_data X a b c₀ j₀ hc₀ hj₀ hcb hjb
  have hζ₀ := hζ
  obtain ⟨_, _, F, hF, _, hLaw, _, _, _, _, _⟩ := hζ₀
  have hW q r hq hr := (hLaw q r hq hr).1
  have hInd := (R D hN hρ Ω X a b hab hX).1
  have hPast (q : Level) (haq : a ≤ q) :
      X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := P) := by
    have he := hF q
    rw [max_eq_right haq] at he
    exact he ▸ F.le q
  have hRaw : ∀ q, a ≤ q → q ≤ b → ∀ A₀, MeasurableSet[restartRawPast X a q] A₀ →
      (∫ ω in A₀, (X.innovation a b ω i - X.innovation a q ω i) * X.eventIndicator E ω ∂P) =
        ∫ u in Ioc q b ×ˢ A₀, score u ∂((elapsedMeasure a b).prod P) := by
    intro q haq hqb A₀ hA₀
    let M := restartPureDyadicMesh
    let ν := freeMeasure D
    let Gn n := pinRoundedTrial D M n
    let hM := restartPureDyadicMesh_nested
    let d₀ (t : Level) := cdf D t
    let dn (n : ℕ) (t : Level) := cdf (Gn n) t
    let B (t : Level) := ∫ ω in A₀, c₀ (t,ω) ∂P
    let T (n : ℕ) (t : Level) := ∫ ω in A₀, restartedFiniteCurrentCov X n a v E (t,ω) ∂P
    let B' (t : Level) := N * B t
    have hv (σ : Configuration D.N) : ‖v σ‖ ≤ 1 := by
      cases h : σ i <;> simp [v, Paper.spinSign, h]
    have hAm := restartRawPast_le_ambient X a q hX _ hA₀
    have hAp := restartRawPast_le_actualPast X a q _ hA₀
    have hν : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
    let : IsFiniteMeasure ν := hν
    have hM₀ : ∀ (X₀ : Ω → Configuration D.N → Bool), X.Event X₀ →
        ∀ n t, Measurable (X.restartedEventProbability (Gn n) rfl a t X₀) :=
      fun X₀ hX₀ n t => measurable_restartedEventProbability_of_shifted
        (q := t) L X (Gn n).profile hN hρ hX hX₀
    have hP₂ : ∀ (X₀ : Ω → Configuration D.N → Bool), X.Event X₀ →
        ∀ n t, MemLp (X.restartedEventProbability (Gn n) rfl a t X₀) 2 P :=
      fun X₀ hX₀ n t => MemLp.of_bound (hM₀ X₀ hX₀ n t).aestronglyMeasurable 1
        (.of_forall (restartedEventProbability_norm_le_one (G := Gn n) X rfl a t X₀))
    have hSq (U : Ω → Configuration D.N → Bool) (hU : X.Event U)
        {t : Level} (hat : a ≤ t) (tₙ : ℕ → Level) (htₙ : Tendsto tₙ atTop (𝓝 t))
        (hatₙ : ∀ n, a ≤ tₙ n) :=
      restartedEventProbability_square_tendsto_project L R X hN hρ hab hat hX hU (hPast t hat)
        M hM tₙ htₙ hatₙ
    have hTerminal := restartedEventProbability_tendsto_terminal_pairing_on_raw X haq hqb hX hE hζ M
      (hSq E hE (haq.trans hqb) (fun _ => b) tendsto_const_nhds (fun _ => haq.trans hqb))
      (fun n => hP₂ E hE n b) (fun n => hM₀ E hE n b) i A₀ hAm hAp
    have hB (t : Level) : ‖B t‖ ≤ 2 := by
      have h := norm_integral_le_of_norm_le_const (μ := P.restrict A₀) (.of_forall fun ω => hcb (t,ω))
      have hA' : (P.restrict A₀).real univ ≤ 1 := by
        simpa only [measureReal_restrict_apply_univ, probReal_univ] using
          (measureReal_mono (μ := P) (subset_univ A₀))
      exact h.trans (by linarith)
    have hT (n : ℕ) (t : Level) : ‖T n t‖ ≤ 2 := by
      have hN := (restartedFiniteCov_data X n a v E hX hE hv).2.2.1
      have h := norm_integral_le_of_norm_le_const (μ := P.restrict A₀) (.of_forall fun ω => hN (t,ω))
      have hA' : (P.restrict A₀).real univ ≤ 1 := by
        simpa only [measureReal_restrict_apply_univ, probReal_univ] using
          (measureReal_mono (μ := P) (subset_univ A₀))
      exact h.trans (by linarith)
    have hBm : Measurable B := (hc₀.stronglyMeasurable.integral_prod_right'
      (ν := P.restrict A₀)).measurable
    have hTm (n : ℕ) : Measurable (T n) :=
      ((restartedFiniteCov_data X n a v E hX hE hv).1.stronglyMeasurable.integral_prod_right'
        (ν := P.restrict A₀)).measurable
    have hCov {t : Level} (hat : a ≤ t) (tₙ : ℕ → Level) (htₙ : Tendsto tₙ atTop (𝓝 t))
        (hatₙ : ∀ n, a ≤ tₙ n) :
        Tendsto (fun n => T n (tₙ n)) atTop (𝓝 (B' t)) := by
      have hAl := tendsto_setIntegral_roundedRestartCoordinateCovariance L R X hN hρ
        hab hat hX hE (hPast t hat) M hM htₙ hatₙ i A₀ (fun ω => c₀ (t,ω)) (hC t hat i)
      have hFn (n : ℕ) : T n (tₙ n) = N *
          (∫ ω in A₀, roundedRestartCoordinateCovariance X M n a (tₙ n) E i ω ∂P) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine .of_forall fun ω => (restart_raw_covariance_eq_scaled X n a (tₙ n) E i ω).trans ?_
        apply congrArg (N * ·)
        unfold roundedRestartCoordinateCovariance
        dsimp only [M]
        congr 1
        exact (pinRestartField_eq_with_stoppedWiener (Gn n) (X.restartEnteringState a ω).1
          (X.restartEnteringState a ω).2 (X.sample ω).1.2 a (tₙ n) (hatₙ n)).symm
      simp_rw [hFn]
      exact (tendsto_const_nhds (x := N)).mul hAl
    have hLoc : ∀ᵐ t ∂elapsedMeasure q b, Tendsto (fun n => T n t) atTop (𝓝 (B' t)) := by
      filter_upwards [elapsed_clock_ae_ge q b] with t ht
      exact hCov (haq.trans ht) (fun _ => t) tendsto_const_nhds (fun _ => haq.trans ht)
    have hFut : ∀ᵐ u ∂(elapsedMeasure q b).prod ν, u.1 < u.2 →
        Tendsto (fun n => T n (M.round n u.2)) atTop (𝓝 (B' u.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (elapsed_clock_ae_ge q b)] with u hu hlt
      have ha : a ≤ u.2 := haq.trans (hu.trans hlt.le)
      exact hCov ha (fun n => M.round n u.2) (pureDyadic_round_tendsto u.2)
        (fun n => ha.trans (restartPureDyadicMesh_nested.1 n u.2))
    have hdm (G : Trial) : Measurable (fun t : Level => cdf G t) :=
      (Paper.parisiCDF_monotone G.profile.val).measurable.comp continuous_subtype_val.measurable
    have hdb (G : Trial) (t : Level) : ‖cdf G t‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (show 0 ≤ cdf G t from Paper.parisiCDF_nonneg _ _)]
      exact Paper.parisiCDF_le_one _ _
    have hbb (t : Level) : ‖B' t‖ ≤ 2 + 2 * N := by
      rw [show B' t = N * B t from rfl, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left (hB t) (Real.sqrt_nonneg (D.N:ℝ))]
    have hK : 0 ≤ 2 + 2 * N := by positivity
    have hSet (n : ℕ) (t : Level) : ‖T n t‖ ≤ 2 + 2*N :=
      (hT n t).trans (le_add_of_nonneg_right (by positivity))
    have hD := tendsto_tested_CDF_strictFuture q b ν M dn T
      (fun n r => T n (M.round n r)) d₀ B' B'
      (fun n => hdm (Gn n)) hTm (fun n => (hTm n).comp (M.measurable n))
      (hdm D) (measurable_const.mul hBm) (measurable_const.mul hBm)
      (2 + 2*N) hK (fun n => hdb (Gn n)) hSet
      (fun n r => hSet n (M.round n r)) (hdb D) hbb hbb
      (roundedTrial_cdf_tendsto_ae_elapsed D q b M) hLoc hFut
    have hFin := fun n => actual_finite_mixed_pairing_tested_covariance X hρ n a q b haq hqb
      hX E hE i hInd hW hA₀
    have hRight := (tendsto_const_nhds (x := c)).mul hD
    have hEq := tendsto_nhds_unique_of_eventuallyEq hTerminal hRight (.of_forall hFin)
    have htower : ∀ t ∈ Ioc q b, ∀ r, t < r →
        (∫ ω in A₀, j₀ (t,r,ω) ∂P) = ∫ ω in A₀, c₀ (r,ω) ∂P := by
      intro t ht r htr
      have hat := haq.trans ht.1.le
      exact restart_actual_covariance_tower X a t r E i c₀ j₀ hc₀ hj₀ 2 hcb
        (hC r (hat.trans htr.le) i) (hJ t r hat htr i) (hPast t hat) hAm
        (restartRawPast_le_actualPast X a t _
          (restartRawPast_mono X a ht.1.le _ hA₀))
    let : IsFiniteMeasure (elapsedMeasure a b) := by
      unfold elapsedMeasure
      let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
        isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
      exact Measure.isFiniteMeasure_map _ _
    have hPair := setIntegral_strictFuture_score_of_sections P (elapsedMeasure a b) ν (Ioc q b)
      A₀ measurableSet_Ioc c₀ j₀ d₀ hc₀ hj₀ (hdm D) 2 (by norm_num) hcb hjb (hdb D) htower
    have hsqrt : k = c*N := by
      have hc0 : 0 ≤ (1-oldTime D)*D.β^2 := mul_nonneg (sub_nonneg.mpr (oldTimeBound D)) (sq_nonneg _)
      have he : clockMass D.N D.β D.ρ = ((1-oldTime D)*D.β^2) * D.N := by
        unfold clockMass fieldSpeed oldTime
        ring
      rw [show k = Real.sqrt (clockMass D.N D.β D.ρ) from rfl, he, Real.sqrt_mul hc0]
    refine hEq.trans ?_
    change c * (∫ t, d₀ t * (N*B t) + (∫ r in Ioi t, N*B r ∂ν) ∂elapsedMeasure q b) = _
    simp_rw [integral_const_mul, ← mul_assoc, mul_comm (d₀ _) N, mul_assoc, ← mul_add]
    rw [integral_const_mul, ← mul_assoc, ← hsqrt]
    dsimp only [score]
    rw [integral_const_mul, hPair, elapsedMeasure_restrict_Ioc_of_le haq hqb]
  have hFinal := restart_physical_rectangle_of_raw X a b hX E hE i hW score hScore hScoreI
    hScoreIc hRaw has hsb hA
  refine hFinal.trans ?_
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  let η := (freeMeasure D).restrict (Ioi u.1)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hi : Integrable (fun r => J (u.1,r,u.2)) η :=
    (integrable_const (2 : ℝ)).mono'
      (hJm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (.of_forall fun r => hJb _)
  change _ = Li (k • (cdf D u.1 • C (u.1,u.2) + ∫ r, J (u.1,r,u.2) ∂η))
  rw [Li.map_smul, Li.map_add, Li.map_smul, ← Li.integral_comp_comm hi]
  rfl

end SKUpper
