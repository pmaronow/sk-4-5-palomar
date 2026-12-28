module
public import SKUpper.Statements.II.RestartInnovationParts
public import QuantitativePaper.VectorTiltedBrownian
public import QuantitativePaper.VectorBrownianFuture

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper FourPapersCommon
open scoped NNReal ENNReal Topology

namespace SKUpper

def stopRestartWienerPath {n : ℕ} (h : Level) (V : VectorWienerPath n) : VectorWienerPath n :=
  fun i => (V i).comp ⟨fun r => min r h, continuous_id.min continuous_const⟩

theorem measurable_stopRestartWienerPath {n : ℕ} (h : Level) :
    Measurable (stopRestartWienerPath (n := n) h) := by
  apply Measurable.of_eval
  intro i
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact (ContinuousMap.measurable_eval (min r h)).comp (measurable_pi_apply i)

def elapsedWienerHorizon (a : Level) : Level :=
  ⟨1 - (a : ℝ), sub_nonneg.mpr a.property.2, by linarith [a.property.1]⟩

def ElapsedExperiment.stoppedWiener {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (ω : Ω) : VectorWienerPath D.N :=
  stopRestartWienerPath (elapsedWienerHorizon a)
    (vectorFutureBrownianPath (a : ℝ).toNNReal (X.sample ω).1)

private def addElapsedLevel (a : Level) (u : Level) : Level :=
  ⟨(a : ℝ) + ((min u (elapsedWienerHorizon a) : Level) : ℝ),
    add_nonneg a.property.1 (min u (elapsedWienerHorizon a)).property.1,
    by
      have h : ((min u (elapsedWienerHorizon a) : Level) : ℝ) ≤ 1 - (a : ℝ) :=
        min_le_right _ _
      linarith⟩

private theorem stoppedWiener_apply {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (ω : Ω) (i : Fin D.N) (u : Level) :
    X.stoppedWiener a ω i u = X.innovation a (addElapsedLevel a u) ω i := by
  have ha : a ≤ addElapsedLevel a u := by
    change (a : ℝ) ≤ (a : ℝ) + ((min u (elapsedWienerHorizon a) : Level) : ℝ)
    linarith [(min u (elapsedWienerHorizon a)).property.1]
  have ht : ((addElapsedLevel a u : Level) : ℝ).toNNReal =
      (a : ℝ).toNNReal + ((min u (elapsedWienerHorizon a) : Level) : ℝ).toNNReal :=
    Real.toNNReal_add a.property.1 (min u (elapsedWienerHorizon a)).property.1
  simp only [ElapsedExperiment.stoppedWiener, stopRestartWienerPath, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, vectorFutureBrownianPath, canonicalFutureBrownianPath,
    ElapsedExperiment.innovation, max_eq_right ha, ht, PiLp.sub_apply, disorderVectorBrownian,
    vectorBrownian_apply]

theorem stoppedWiener_measurable_from_innovation {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) :
    Measurable[MeasurableSpace.comap (fun ω q => X.innovation a q ω) inferInstance]
      (X.stoppedWiener a) := by
  let J (ω : Ω) (q : Level) := X.innovation a q ω
  let S := MeasurableSpace.comap J inferInstance
  let : MeasurableSpace Ω := m
  have hW : Measurable[S] J := comap_measurable J
  have hEq (i : Fin D.N) (u : Level) : (fun ω => X.stoppedWiener a ω i u) =
      fun ω => J ω (addElapsedLevel a u) i :=
    funext fun ω => stoppedWiener_apply X a ω i u
  change Measurable[S] (X.stoppedWiener a)
  let : MeasurableSpace Ω := S
  apply Measurable.of_eval
  intro i
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro u
  rw [hEq i u]
  exact (EuclideanSpace.proj i).measurable.comp
    ((measurable_pi_apply (addElapsedLevel a u)).comp hW)

theorem hasLaw_stoppedWiener {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) :
    HasLaw (X.stoppedWiener a)
      ((vectorWienerMeasure D.N).map (stopRestartWienerPath (elapsedWienerHorizon a)))
      (X.law : Measure Ω) := by
  let P := (X.law : Measure Ω)
  have hsample : HasLaw X.sample (physicalLaw D) P := ⟨hX.1.aemeasurable, hX.2.1⟩
  have hdis := (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).hasLaw.comp hsample
  let f : VectorBrownianSample D.N → VectorWienerPath D.N :=
    fun w i => canonicalFutureBrownianPath (a : ℝ).toNNReal (w i)
  have hf : Measurable f :=
    Measurable.of_eval fun i => (measurable_canonicalFutureBrownianPath _).comp (measurable_pi_apply i)
  have hand : HasLaw (vectorFutureBrownianPath (n := D.N) (a : ℝ).toNNReal)
      (vectorWienerMeasure D.N) (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) := by
    refine ⟨(measurable_vectorFutureBrownianPath _).aemeasurable, ?_⟩
    change (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s).map
      (fun z : VectorDisorderBrownianSample D.N => f z.2) = _
    rw [vectorMeasureDisorderTilt_map_wienerFunction D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) f hf]
    exact (hasLaw_vectorFutureBrownianPath (n := D.N) (a : ℝ).toNNReal).map_eq
  let clip := stopRestartWienerPath (n := D.N) (elapsedWienerHorizon a)
  have hclip := hasLaw_map (P := vectorWienerMeasure D.N)
    (measurable_stopRestartWienerPath (n := D.N) (elapsedWienerHorizon a)).aemeasurable
  exact hclip.comp (hand.comp hdis)

theorem hasLaw_entry_and_stoppedWiener {D : Trial} {Ω A : Type}
    [m : MeasurableSpace Ω] [mA : MeasurableSpace A]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hI : Indep (MeasurableSpace.comap (fun ω q => X.innovation a q ω) inferInstance)
      X.entry (X.law : Measure Ω))
    (R : Ω → A) (hR : Measurable[X.entry] R) :
    HasLaw (fun ω => (R ω, X.stoppedWiener a ω))
      (((X.law : Measure Ω).map R).prod
        ((vectorWienerMeasure D.N).map (stopRestartWienerPath (elapsedWienerHorizon a))))
      (X.law : Measure Ω) := by
  have hi : IndepFun R (X.stoppedWiener a) (X.law : Measure Ω) :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le hI.symm hR.comap_le
      (stoppedWiener_measurable_from_innovation X a).comap_le)
  exact hi.hasLaw_prod (hasLaw_map ((hR.mono hX.2.2.2.1 le_rfl).aemeasurable))
    (hasLaw_stoppedWiener X a hX)

end SKUpper
