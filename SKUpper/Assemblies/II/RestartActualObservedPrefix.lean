module
public import SKUpper.Assemblies.II.RestartStoppedStateFactor

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open scoped NNReal Topology

namespace SKUpper

set_option maxHeartbeats 650000

def ElapsedExperiment.restartEnteringState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (ω : Ω) : (Couplings D.N × ℝ) × Field D.N :=
  ((X.sample ω).1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (a : ℝ).toNNReal (X.sample ω).1)

theorem measurable_restartEnteringState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) :
    Measurable[X.entry] (X.restartEnteringState a) := by
  let d (z : Sample D) := z.1.1
  let y (z : Sample D) := vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (a : ℝ).toNNReal z.1
  have hd : Measurable[observedPast D a] d := Measurable.of_comap_le le_sup_left
  have hy : Measurable[observedPast D a] y := by
    apply Measurable.of_comap_le
    exact (le_iSup (fun q : {q : Level // q ≤ a} =>
      MeasurableSpace.comap (fun z : Sample D => vectorMeasureState D.profile.val
        D.β (oldTime D) (oldTimeBound D) (q.val : ℝ).toNNReal z.1) inferInstance)
      ⟨a, le_rfl⟩).trans le_sup_right
  exact (((hd.prodMk hy).comp (comap_measurable X.sample)).mono hX.2.2.1 le_rfl)

def elapsedPrefixHorizon (a r : Level) (har : a ≤ r) : Level :=
  ⟨(r : ℝ) - (a : ℝ), sub_nonneg.mpr har,
    (sub_le_self _ a.property.1).trans r.property.2⟩

@[instance_reducible] def restartWienerPrefix {n : ℕ} (h : Level) :
    MeasurableSpace (VectorWienerPath n) :=
  (inferInstance : MeasurableSpace (VectorWienerPath n)).comap (stopRestartWienerPath h)

theorem restartWienerPrefix_le {n : ℕ} (h : Level) :
    restartWienerPrefix (n := n) h ≤ (inferInstance : MeasurableSpace (VectorWienerPath n)) :=
  (measurable_stopRestartWienerPath h).comap_le

private theorem elapsedField_eq_noiseRestart {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) (ω : Ω) :
    vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (q : ℝ).toNNReal (X.sample ω).1 =
    vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a
      (X.restartEnteringState a ω, vectorFutureBrownianPath (a : ℝ).toNNReal (X.sample ω).1)
      ((q : ℝ) - a) := by
  let τ := ((q : ℝ) - (a : ℝ)).toNNReal
  have hτ : (τ : ℝ) = (q : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hH : ((vectorRestartHorizon a : ℝ≥0) : ℝ) = 1 - (a : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)
  have hτH : τ ≤ vectorRestartHorizon a := by
    rw [← NNReal.coe_le_coe, hτ, hH]
    exact sub_le_sub_right q.property.2 _
  have hq : (a : ℝ).toNNReal + τ = (q : ℝ).toNNReal := by
    dsimp only [τ]
    rw [← Real.toNNReal_add a.property.1 (sub_nonneg.mpr haq)]
    congr 1
    ring
  have he := vectorAdditiveState_restart
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) 0 a (X.sample ω).1 τ hτH
  rw [hq, hτ] at he
  exact he

theorem observedElapsedPrefix_le_entry_join_stoppedWiener
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (a r : Level) (har : a ≤ r) (hX : X.IsCompatible a) :
    X.entry ⊔ (⨆ u : {u : Level // a ≤ u ∧ u ≤ r},
      (inferInstance : MeasurableSpace (Fin D.N → ℝ)).comap
        (fun ω => elapsedField D u.val (X.sample ω))) ≤
      X.entry ⊔ (restartWienerPrefix (n := D.N) (elapsedPrefixHorizon a r har)).comap
        (X.stoppedWiener a) := by
  let h := elapsedPrefixHorizon a r har
  let W := X.stoppedWiener a
  let e := X.restartEnteringState a
  let G := X.entry ⊔ (restartWienerPrefix (n := D.N) h).comap W
  let : MeasurableSpace Ω := m
  have he : Measurable[G] e := (measurable_restartEnteringState X a hX).mono le_sup_left le_rfl
  have hw : Measurable[G] (stopRestartWienerPath h ∘ W) := by
    apply Measurable.of_comap_le
    rw [← MeasurableSpace.comap_comp]
    exact le_sup_right
  refine sup_le le_sup_left (iSup_le fun u => ?_)
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let q := u.val
  let t := (q : ℝ) - (a : ℝ)
  have htH : t ∈ Icc (0 : ℝ) (vectorRestartHorizon a : ℝ) := by
    exact ⟨sub_nonneg.mpr u.property.1, by
      rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)]
      exact sub_le_sub_right q.property.2 _⟩
  have ht : t ≤ (h : ℝ) := by
    change (q : ℝ) - (a : ℝ) ≤ (r : ℝ) - (a : ℝ)
    exact sub_le_sub_right (show (q : ℝ) ≤ (r : ℝ) from u.property.2) _
  have ht₁ : t ≤ ((elapsedWienerHorizon a : Level) : ℝ) := by
    change (q : ℝ) - (a : ℝ) ≤ 1 - (a : ℝ)
    exact sub_le_sub_right q.property.2 _
  have hEq (ω : Ω) :
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q : ℝ).toNNReal (X.sample ω).1 =
      vectorNoiseRestartStatePath d σ a (e ω, stopRestartWienerPath h (W ω)) t := by
    refine (elapsedField_eq_noiseRestart X u.property.1 ω).trans ?_
    let V := vectorFutureBrownianPath (a : ℝ).toNNReal (X.sample ω).1
    have h₀ := vectorNoiseStatePath_stop_of_le (vectorTimeShiftDriftData d (a : ℝ).toNNReal)
      σ (vectorRestartHorizon a) (e ω).1 (e ω).2 V (elapsedWienerHorizon a) htH ht₁
    have h₁ := vectorNoiseStatePath_stop_of_le (vectorTimeShiftDriftData d (a : ℝ).toNNReal)
      σ (vectorRestartHorizon a) (e ω).1 (e ω).2 (W ω) h htH ht
    exact h₀.symm.trans h₁.symm
  have hm : Measurable[G] (fun ω =>
      vectorNoiseRestartStatePath d σ a (e ω, stopRestartWienerPath h (W ω)) t) :=
    (measurable_uncurry_vectorNoiseRestartStatePath d σ a).comp
      ((measurable_const (a := t)).prodMk (he.prodMk hw))
  have hm' : Measurable[G] (fun ω =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q : ℝ).toNNReal (X.sample ω).1) := (funext hEq).symm ▸ hm
  exact ((WithLp.measurable_ofLp 2 _).comp hm').comap_le

end SKUpper
