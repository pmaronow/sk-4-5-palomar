module
public import SKUpper.Assemblies.II.RestartActualFiniteTower
public import SKUpper.Assemblies.II.RestartJointScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000

def restartFiniteStateParam {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level) (z : Level × Ω) :
    Ω × (Level × VectorState D.N) :=
  (z.2,(z.1,((X.restartEnteringState a z.2).1,
    restartFiberField (D := D) X j a z.1 (z.2, X.stoppedWiener a z.2))))

theorem restartFiniteStateParam_measurable {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level) (hX : X.IsCompatible a) :
    @Measurable _ _ inferInstance (X.entry.prod inferInstance) (restartFiniteStateParam X j a) := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let d := vectorMeasureDriftData (n := D.N) G.profile.val G.β (oldTime G) (oldTimeBound G)
  let c := Real.sqrt (fieldSpeed G.β G.ρ)
  let W := VectorWienerPath D.N
  let V := X.stoppedWiener a
  have hV : Measurable V := (measurable_stopRestartWienerPath (elapsedWienerHorizon a)).comp
    ((measurable_vectorFutureBrownianPath _).comp (measurable_fst.comp hX.1))
  have he : Measurable[m, X.entry] (id : Ω → Ω) := (@measurable_id Ω X.entry).mono hX.2.2.2.1 le_rfl
  have he' : @Measurable (Level × Ω) Ω inferInstance X.entry Prod.snd := he.comp measurable_snd
  have hg := (measurable_restartEnteringState X a hX).comp he'
  have hξ : Measurable (fun z : Level × Ω => restartFiberField (D := D) X j a z.1 (z.2, V z.2)) :=
    (measurable_uncurry_vectorNoiseRestartStatePath d c a).comp
      (((continuous_subtype_val.measurable.comp measurable_fst).sub measurable_const).prodMk
        (hg.prodMk (hV.comp measurable_snd)))
  exact he'.prodMk (measurable_fst.prodMk (hg.fst.prodMk hξ))

def restartedFiniteCurrentCov {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level)
    (v : Configuration D.N → ℝ) (E : Ω → Configuration D.N → Bool) :
    Level × Ω → ℝ :=
  let G := pinRoundedTrial D restartPureDyadicMesh j
  restartJointCovariance G.profile.val G.β (oldTime G) (oldTimeBound G) v
    (restartFiberEvent (D := D) E) ∘ restartFiniteStateParam X j a

def restartedFiniteFutureCov {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level)
    (v : Configuration D.N → ℝ) (E : Ω → Configuration D.N → Bool)
    (z : Level × Level × Ω) : ℝ :=
  let G := pinRoundedTrial D restartPureDyadicMesh j
  restartJointFreshCovariance G.profile.val G.β (oldTime G) (oldTimeBound G) v
    (restartFiberEvent (D := D) E) (z.2.1,restartFiniteStateParam X j a (z.1,z.2.2))

theorem restartedFiniteCov_data {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a : Level)
    (v : Configuration D.N → ℝ) (E : Ω → Configuration D.N → Bool)
    (hX : X.IsCompatible a) (hE : X.Event E) (hv : ∀ σ, ‖v σ‖ ≤ 1) :
    Measurable (restartedFiniteCurrentCov X j a v E) ∧
    Measurable (restartedFiniteFutureCov X j a v E) ∧
    (∀ z, ‖restartedFiniteCurrentCov X j a v E z‖ ≤ 2) ∧
    (∀ z, ‖restartedFiniteFutureCov X j a v E z‖ ≤ 2) := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let w := restartFiberEvent (D := D) E
  have hw (σ : Configuration D.N) : Measurable[X.entry] (fun z => w z σ) :=
    Measurable.ite (hE σ (measurableSet_singleton true)) measurable_const measurable_const
  have hwb := restartFiberEvent_bound (D := D) E
  have hparam := restartFiniteStateParam_measurable X j a hX
  refine ⟨(@restartJointCovariance_measurable D.N Ω X.entry G.profile.val G.β
      (oldTime G) (oldTimeBound G) v w hw hv hwb).comp hparam,
    (@restartJointFreshCovariance_measurable D.N Ω X.entry G.profile.val G.β
      (oldTime G) (oldTimeBound G) v w hw hv hwb).comp
      (measurable_snd.fst.prodMk (hparam.comp (measurable_fst.prodMk measurable_snd.snd))),
    fun z => restartJointCovariance_bound _ _ _ _ v w hv hwb _,
    fun z => restartJointFreshCovariance_bound _ _ _ _ v w hv hwb _⟩

theorem restartedFiniteCov_setIntegral_tower {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a q r : Level) (haq : a ≤ q) (hqr : q ≤ r)
    (hX : X.IsCompatible a)
    (v : Configuration D.N → ℝ) (E : Ω → Configuration D.N → Bool)
    (hE : X.Event E) (hv : ∀ σ, ‖v σ‖ ≤ 1)
    (hInd : Indep (MeasurableSpace.comap (fun ω t => X.innovation a t ω) inferInstance)
      X.entry (X.law : Measure Ω))
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    (∫ ω in A, restartedFiniteFutureCov X j a v E (q,r,ω) ∂(X.law : Measure Ω)) =
      ∫ ω in A, restartedFiniteCurrentCov X j a v E (r,ω) ∂(X.law : Measure Ω) := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let w := restartFiberEvent (D := D) E
  let p (ω : Ω) := (X.restartEnteringState a ω).1
  let f (z : Ω × Field D.N) := restartJointCovariance G.profile.val G.β (oldTime G)
    (oldTimeBound G) v w (z.1,(r,(p z.1,z.2)))
  have hw (σ : Configuration D.N) : Measurable[X.entry] (fun z => w z σ) :=
    Measurable.ite (hE σ (measurableSet_singleton true)) measurable_const measurable_const
  have hwb := restartFiberEvent_bound (D := D) E
  have hfm : @Measurable _ _ (X.entry.prod inferInstance) inferInstance f :=
    (@restartJointCovariance_measurable D.N Ω X.entry G.profile.val G.β
      (oldTime G) (oldTimeBound G) v w hw hv hwb).comp
      ((@measurable_fst Ω (Field D.N) X.entry _).prodMk
        (measurable_const.prodMk
          (((measurable_restartEnteringState X a hX).fst.comp
            (@measurable_fst Ω (Field D.N) X.entry _)).prodMk
              (@measurable_snd Ω (Field D.N) X.entry _))))
  exact actual_dyadic_restart_tower X j a q r haq hqr hX hInd f hfm 2
    (fun z => restartJointCovariance_bound _ _ _ _ v w hv hwb _) hA

end SKUpper
