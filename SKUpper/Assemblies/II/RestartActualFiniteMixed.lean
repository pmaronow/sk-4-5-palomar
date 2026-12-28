module
public import SKUpper.Assemblies.II.RestartActualGridProbability
public import SKUpper.Assemblies.II.RestartNativeGridScoreData
public import SKUpper.Assemblies.II.RestartFiberInnovation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1400000

def restartActualFiberMixedScore {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level)
    (E : Ω → Configuration D.N → Bool) (l : Fin D.N)
    (z : Level × (Ω × VectorWienerPath D.N)) : ℝ :=
  let G := pinRoundedTrial D restartPureDyadicMesh j
  restartJointMixedScore G.profile.val G.β (oldTime G) (oldTimeBound G) G.profile.val
    (fun σ => Paper.spinSign (σ l)) (restartFiberEvent (D := D) E)
    (z.2.1, (z.1, ((X.restartEnteringState a z.2.1).1, restartFiberField (D := D) X j a z.1 z.2)))

theorem restartActualFiberMixedScore_measurable {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level)
    (E : Ω → Configuration D.N → Bool) (l : Fin D.N)
    (hX : X.IsCompatible a) (hE : X.Event E) :
    @Measurable _ _ ((inferInstance : MeasurableSpace Level).prod (X.entry.prod inferInstance))
      inferInstance (restartActualFiberMixedScore X j a E l) := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let mW : MeasurableSpace (VectorWienerPath D.N) := inferInstance
  let mZ := (inferInstance : MeasurableSpace Level).prod (X.entry.prod mW)
  let Z := Level × (Ω × VectorWienerPath D.N)
  have hq : Measurable[mZ] (fun z : Z => z.1) :=
    @measurable_fst _ _ inferInstance (X.entry.prod mW)
  have hz : Measurable[mZ, X.entry] (fun z : Z => z.2.1) :=
    (@measurable_fst _ _ X.entry mW).comp (@measurable_snd _ _ inferInstance (X.entry.prod mW))
  have hV : Measurable[mZ] (fun z : Z => z.2.2) :=
    (@measurable_snd _ _ X.entry mW).comp (@measurable_snd _ _ inferInstance (X.entry.prod mW))
  have hg := (measurable_restartEnteringState X a hX).comp hz
  have hqR : Measurable[mZ] (fun z : Z => (z.1 : ℝ) - (a : ℝ)) :=
    (continuous_subtype_val.measurable.comp hq).sub measurable_const
  have hf : Measurable[mZ] (fun z : Z => restartFiberField (D := D) X j a z.1 z.2) :=
    (measurable_uncurry_vectorNoiseRestartStatePath
      (vectorMeasureDriftData (n := D.N) G.profile.val G.β (oldTime G) (oldTimeBound G))
      (Real.sqrt (fieldSpeed G.β G.ρ)) a).comp (hqR.prodMk (hg.prodMk hV))
  let v := fun σ : Configuration D.N => Paper.spinSign (σ l)
  have hv (σ : Configuration D.N) : ‖v σ‖ ≤ 1 := by cases h : σ l <;> simp [v, Paper.spinSign, h]
  have he (σ : Configuration D.N) : Measurable[X.entry] (fun ω => restartFiberEvent (D := D) E ω σ) :=
    Measurable.ite (hE σ (measurableSet_singleton true)) measurable_const measurable_const
  have hm := @restartJointMixedScore_measurable D.N Ω X.entry G.profile.val G.β
    (oldTime G) (oldTimeBound G) G.profile.val inferInstance v
    (restartFiberEvent (D := D) E) he hv (restartFiberEvent_bound (D := D) E)
  exact hm.comp (hz.prodMk (hq.prodMk (hg.fst.prodMk hf)))

theorem restartActualFiberMixedScore_bound {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level)
    (E : Ω → Configuration D.N → Bool) (l : Fin D.N)
    (z : Level × (Ω × VectorWienerPath D.N)) :
    ‖restartActualFiberMixedScore X j a E l z‖ ≤
      Real.sqrt ((1-oldTime D)*D.β^2) * 4 := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let v := fun σ : Configuration D.N => Paper.spinSign (σ l)
  have hv (σ : Configuration D.N) : ‖v σ‖ ≤ 1 := by cases h : σ l <;> simp [v, Paper.spinSign, h]
  have h := restartJointMixedScore_bound G.profile.val G.β (oldTime G) (oldTimeBound G)
    G.profile.val v (restartFiberEvent (D := D) E) hv (restartFiberEvent_bound (D := D) E)
    (z.2.1, (z.1, ((X.restartEnteringState a z.2.1).1, restartFiberField (D := D) X j a z.1 z.2)))
  change ‖restartJointMixedScore G.profile.val G.β (oldTime G) (oldTimeBound G)
      G.profile.val v (restartFiberEvent (D := D) E)
      (z.2.1, (z.1, ((X.restartEnteringState a z.2.1).1, restartFiberField (D := D) X j a z.1 z.2)))‖ ≤
    Real.sqrt ((1-oldTime G)*G.β^2) * 4
  simpa only [probReal_univ, mul_one, show (2 : ℝ) + 2 = 4 by norm_num] using h

theorem restartActualFiberMixedScore_eq_native {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a q : Level) (haq : a ≤ q)
    (E : Ω → Configuration D.N → Bool) (l : Fin D.N) (z : Ω)
    (w : VectorDisorderBrownianSample D.N) :
    restartActualFiberMixedScore X j a E l
      (q,(z, stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2))) =
    nativeGridPhysicalMixedScore D.profile.val j D.β (oldTime D) (oldTimeBound D) a
      (X.restartEnteringState a z).1 (X.restartEnteringState a z).2 (E z) l (q,w) := by
  let τ := ((q : ℝ) - (a : ℝ)).toNNReal
  have hτ : (τ : ℝ) = (q : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hτa : τ ≤ vectorRestartHorizon a := Real.toNNReal_le_toNNReal (sub_le_sub_right q.property.2 _)
  have hState := pureDyadicRestartState_agrees_with_native D j a (X.restartEnteringState a z).1
    (X.restartEnteringState a z).2 w τ hτa
  have hE' := nativeGridPhysicalMixedScore_eq_joint D.profile.val j D.β (oldTime D)
    (oldTimeBound D) a (X.restartEnteringState a z).1 (X.restartEnteringState a z).2
    (E z) l (restartFiberEvent (D := D) E) z rfl (q,w)
  dsimp only at hE'
  rw [FRSB.parisiSchemeMeasure_grid_eq] at hE'
  unfold restartActualFiberMixedScore
  rw [show restartFiberField (D := D) X j a q
      (z, stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2)) =
      vectorRestartState (Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex j))
        D.β (oldTime D) (oldTimeBound D) a (X.restartEnteringState a z).1
        (X.restartEnteringState a z).2 τ w from by unfold restartFiberField; rw [← hτ]; exact hState]
  exact hE'.symm

theorem actual_finite_mixed_pairing {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (hρ : 0 < D.ρ) (j : ℕ)
    (a q b : Level) (haq : a ≤ q) (hqb : q ≤ b) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) (l : Fin D.N)
    (hInd : Indep (MeasurableSpace.comap (fun ω r => X.innovation a r ω) inferInstance)
      X.entry (X.law : Measure Ω))
    (hW : ∀ t r : Level, a ≤ t → t ≤ r →
      HasLaw (fun ω => X.innovation a r ω - X.innovation a t ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (t : ℝ).toNNReal))
        (X.law : Measure Ω).completion)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    let G := pinRoundedTrial D restartPureDyadicMesh j
    (∫ ω in A, (X.innovation a b ω l - X.innovation a q ω l) *
      X.restartedEventProbability G rfl a b E ω ∂(X.law : Measure Ω)) =
      ∫ u in Ioc q b ×ˢ A,
        restartActualFiberMixedScore X j a E l (u.1,(u.2, X.stoppedWiener a u.2))
          ∂((elapsedMeasure a b).prod (X.law : Measure Ω)) := by
  intro G
  let P : Measure Ω := X.law
  let mW : MeasurableSpace (VectorWienerPath D.N) := inferInstance
  let mS := X.entry.prod mW
  let S := Ω × VectorWienerPath D.N
  let K := Real.sqrt ((1-oldTime D)*D.β^2) * 4
  let V := X.stoppedWiener a
  let W (t : Level) (w : VectorWienerPath D.N) := vectorContinuousNoise w ((t : ℝ) - (a : ℝ)) l
  let f (u : S) := (W b u.2 - W q u.2) * restartFiberProbability X j E a b u
  let g (u : S) := ∫ r in Ioc q b, restartActualFiberMixedScore X j a E l (r,u) ∂elapsedMeasure a b
  have hab := haq.trans hqb
  let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ l
  have hWm (t : Level) : Measurable (W t) := L.continuous.measurable.comp
    (continuous_vectorContinuousNoise.measurable.comp (measurable_const.prodMk measurable_id))
  have hmV : Measurable V := (measurable_stopRestartWienerPath (elapsedWienerHorizon a)).comp
    ((measurable_vectorFutureBrownianPath _).comp (measurable_fst.comp hX.1))
  have hid : Measurable[m, X.entry] (id : Ω → Ω) :=
    (@measurable_id Ω X.entry).mono hX.2.2.2.1 le_rfl
  have hp : Measurable[m, mS] (fun ω => (ω,V ω)) := hid.prodMk hmV
  have hprob := restartFiberProbability_measurable X j E a b hX hE
  have hf : Measurable[mS] f :=
    (((hWm b).sub (hWm q)).comp (@measurable_snd Ω _ X.entry mW)).mul hprob
  have hscore := restartActualFiberMixedScore_measurable X j a E l hX hE
  have hclock : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (elapsedMeasure a b) := hclock
  have hg : Measurable[mS] g := by
    let : MeasurableSpace S := mS
    have h := hscore.comp (measurable_swap : Measurable (Prod.swap : S × Level → Level × S))
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := (elapsedMeasure a b).restrict (Ioc q b))).measurable
  have hfI : Integrable (fun ω => f (ω,V ω)) P := by
    have hprobl2 : MemLp (fun ω => restartFiberProbability X j E a b (ω,V ω)) 2 P :=
      (memLp_const (1 : ℝ)).mono' (hprob.comp hp).aestronglyMeasurable
        (.of_forall fun ω => restartFiberProbability_bound X j E a b _)
    have hmW (t : Level) : Measurable (fun ω => X.innovation a t ω l) :=
      L.continuous.measurable.comp
        (((measurable_disorderVectorBrownian _).comp hX.1.fst).sub
          ((measurable_disorderVectorBrownian _).comp hX.1.fst))
    have hL₂ (t : Level) : MemLp (fun ω => X.innovation a t ω l) 2 P :=
      memLp_raw_of_completion P _ (hmW t) (innovation_coord_memLp_two X a hW t l)
    have h := ((hL₂ b).sub (hL₂ q)).integrable_mul hprobl2
    change Integrable (fun ω => (W b (V ω) - W q (V ω)) * _) P
    simpa only [W, V, Pi.mul_def, Pi.sub_def, fiberInnovation_eq_actual X hab, fiberInnovation_eq_actual X haq] using h
  have hgI : Integrable (fun ω => g (ω,V ω)) P := by
    apply (integrable_const (K * ((elapsedMeasure a b).restrict (Ioc q b)).real univ)).mono'
      (hg.comp hp).aestronglyMeasurable
    refine .of_forall fun ω =>
      norm_integral_le_of_norm_le_const (μ := (elapsedMeasure a b).restrict (Ioc q b))
        (.of_forall fun r => restartActualFiberMixedScore_bound X j a E l (r,(ω,V ω)))
  have hNative : ∀ z B, MeasurableSet[vectorBrownianFiltration D.N
      (((q : ℝ) - (a : ℝ)).toNNReal)] B →
      (∫ w in B, f (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) ∂vectorDisorderBrownianMeasure D.N) =
      ∫ w in B, g (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) ∂vectorDisorderBrownianMeasure D.N := by
    intro z B hB
    let p := (X.restartEnteringState a z).1
    let x := (X.restartEnteringState a z).2
    have ht : oldTime D < 1 := by unfold oldTime; linarith
    obtain ⟨hmS, hiS⟩ := nativeGridPhysicalMixedScore_data D.profile.val j D.β (oldTime D)
      (oldTimeBound D) a b p x (E z) l
    have h := nativeGrid_terminal_pairing_exact D.positiveSize D.profile.val j D.β (oldTime D)
      D.positiveBeta.ne' ht a p x (E z) l q b haq hqb hB hmS hiS
    dsimp only at h
    simp_rw [f, W, fiberInnovation_eq_native hab, fiberInnovation_eq_native haq,
      restartFiberProbability_eq_native X j E a b hab, mul_comm
        (_ - _ : ℝ) (nativeGridSpinPrediction _ _ _ _ _ _ _ _ _ _ _)]
    refine h.trans ?_
    rw [← Measure.prod_restrict, integral_prod_symm _ (hiS.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))]
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (restartActualFiberMixedScore_eq_native X j a r
      (haq.trans (show q < r from hr.1).le) E l z w).symm
  have h := setIntegral_actual_rawPast_eq_of_integrable_native_fiber X a q haq
    hX hInd f g hf hg hfI hgI hNative hA
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun ω => ?_
    change (X.innovation a b ω l - X.innovation a q ω l) *
      X.restartedEventProbability (pinRoundedTrial D restartPureDyadicMesh j) rfl a b E ω =
      (vectorContinuousNoise (X.stoppedWiener a ω) ((b : ℝ) - (a : ℝ)) l -
        vectorContinuousNoise (X.stoppedWiener a ω) ((q : ℝ) - (a : ℝ)) l) *
        restartFiberProbability X j E a b (ω, X.stoppedWiener a ω)
    rw [fiberInnovation_eq_actual X hab, fiberInnovation_eq_actual X haq,
      restartFiberProbability_eq_actual X j E a b hab]
  let F (u : Level × Ω) := restartActualFiberMixedScore X j a E l (u.1,(u.2,V u.2))
  have hF : Measurable F :=
    hscore.comp (measurable_fst.prodMk (hp.comp measurable_snd))
  have hFi : Integrable F ((elapsedMeasure a b).prod P) :=
    (integrable_const K).mono' hF.aestronglyMeasurable
      (.of_forall fun u => restartActualFiberMixedScore_bound X j a E l _)
  rw [← Measure.prod_restrict]
  exact (integral_prod_symm _ (hFi.mono_measure
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm

end SKUpper
