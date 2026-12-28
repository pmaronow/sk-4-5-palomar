module
public import ShortThermalVectorFuture

@[expose] public section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (ht : 0 < D.ρ)

abbrev trialState (q : Level) (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :=
  anisotropicNativeObservation (trialCompleted D ht) D.profile.val q z.1

abbrev nativeTerminal (q : Level) :=
  anisotropicObservationTerminalSpinKernel (trialCompleted D ht) D.profile.val q

abbrev nativeAdvance (q u : Level) :=
  anisotropicObservationTransition (trialCompleted D ht) D.profile.val q u

theorem trialState_measurable (q : Level) : Measurable (trialState D ht q) :=
  (measurable_anisotropicNativeObservation (trialCompleted D ht) D.profile.val q).comp measurable_fst

theorem trialState_map (q : Level) :
    (trialNativeLaw D ht).map (trialState D ht q) =
      (anisotropicMeasureSampleLaw (trialCompleted D ht) D.profile.val D.s).map
        (anisotropicNativeObservation (trialCompleted D ht) D.profile.val q) := by
  have hMP := measurePreserving_anisotropicMeasureSpinPathLaw_fst (trialCompleted D ht) D.profile.val D.s
  rw [← hMP.map_eq, Measure.map_map
    (measurable_anisotropicNativeObservation (trialCompleted D ht) D.profile.val q) measurable_fst]
  rfl

theorem trialState_advance_ae {q u : Level} (hqu : q ≤ u)
    {E : Set (AnisotropicObservationState D.N)} (hE : MeasurableSet E)
    (he : ∀ᵐ z ∂trialNativeLaw D ht, trialState D ht u z ∈ E) :
    ∀ᵐ z ∂trialNativeLaw D ht, ∀ᵐ y ∂nativeAdvance D ht q u (trialState D ht q z), y ∈ E := by
  have h₁ := (ae_map_iff (trialState_measurable D ht u).aemeasurable hE).2 he
  rw [trialState_map D ht u, anisotropicNativeObservation_transition_law _ _ _ q u hqu,
    ← trialState_map D ht q] at h₁
  have h₂ := Measure.ae_ae_of_ae_comp h₁
  have hMP : MeasurePreserving (trialState D ht q) (trialNativeLaw D ht)
      ((trialNativeLaw D ht).map (trialState D ht q)) :=
    ⟨trialState_measurable D ht q,rfl⟩
  exact hMP.quasiMeasurePreserving.ae h₂

def vectorSpinReadAt (u : Level) (i : Fin D.N) (z : VectorState D.N) : ℝ :=
  max (-1) (min 1 (vectorMeasureGradient D.profile.val D.β (oldTime D) u z.1 z.2 i))

theorem vectorSpinReadAt_measurable (u : Level) (i : Fin D.N) :
    Measurable (vectorSpinReadAt D u i) := by
  have hm := (measurable_vectorMeasureGradient (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D)).comp ((measurable_const (a := u)).prodMk measurable_id)
  exact measurable_const.max (measurable_const.min ((PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).measurable.comp hm))

theorem vectorSpinReadAt_bound (u : Level) (i : Fin D.N) (z : VectorState D.N) :
    ‖vectorSpinReadAt D u i z‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem vectorSpinReadAt_path (u : Level) (i : Fin D.N) (z : Sample D) :
    vectorSpinReadAt D u i (vectorTrialObservation D u z.1) = meanComponent D u i z := by
  have h := abs_le.mp (meanComponent_abs_le D u i z)
  change max (-1) (min 1 (meanComponent D u i z)) = _
  rw [min_eq_right h.2, max_eq_right h.1]

theorem nativeTerminalRead_ae (u : Level) (i : Fin D.N) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      terminalRead (trialCompleted D ht) D.profile.val u (fun σ => Paper.spinSign (σ i))
          (trialState D ht u z) =
        vectorSpinReadAt D u i (completedState D.β (oldTime D) (trialState D ht u z)) := by
  have hMP := measurePreserving_anisotropicMeasureSpinPathLaw_fst (trialCompleted D ht) D.profile.val D.s
  have h := hMP.quasiMeasurePreserving.ae (terminalRead_coordinate_ae (trialCompleted D ht) D.profile.val D.s u i)
  filter_upwards [h] with z hz
  change _ = anisotropicProcessMagnetization (trialCompleted D ht) D.profile.val u z.1 i at hz
  rw [hz, trialCompletedState_path D ht, standardSKAnisotropicProcessMagnetization]
  exact (vectorSpinReadAt_path D u i (standardSKMarkedCompression z)).symm

set_option maxHeartbeats 950000 in
theorem freshTerminalProduct_read (hN : 2 ≤ D.N) {q u : Level} (hqu : q ≤ u) (i j : Fin D.N) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      (∫ y, terminalRead (trialCompleted D ht) D.profile.val u (fun σ => Paper.spinSign (σ i)) y *
        terminalRead (trialCompleted D ht) D.profile.val u (fun σ => Paper.spinSign (σ j)) y
        ∂nativeAdvance D ht q u (trialState D ht q z)) =
      (meanComponent D q i (standardSKMarkedCompression z) *
        meanComponent D q j (standardSKMarkedCompression z)) +
        armCovariance D q (some u) (standardSKMarkedCompression z) i j := by
  let K (k : Fin D.N) := terminalRead (trialCompleted D ht) D.profile.val u (fun σ => Paper.spinSign (σ k))
  let G (k : Fin D.N) := vectorSpinReadAt D u k
  let B := completedState (n := D.N) D.β (oldTime D)
  let E (k : Fin D.N) : Set (AnisotropicObservationState D.N) := {y | K k y = G k (B y)}
  have hE (k) : MeasurableSet (E k) := measurableSet_eq_fun
    (terminalRead_measurable (trialCompleted D ht) D.profile.val u (fun σ => Paper.spinSign (σ k)))
    ((vectorSpinReadAt_measurable D u k).comp (completedState_measurable D.β (oldTime D)))
  have ha (k) := trialState_advance_ae D ht hqu (hE k) (nativeTerminalRead_ae D ht u k)
  let f := G i * G j
  have hf : Measurable f := (vectorSpinReadAt_measurable D u i).mul (vectorSpinReadAt_measurable D u j)
  have hb (z) : ‖f z‖ ≤ 1 := by
    change ‖G i z*G j z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (vectorSpinReadAt_bound D u i z) (vectorSpinReadAt_bound D u j z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  have he :
      (fun z : Sample D => f (vectorTrialObservation D u z.1)) = meanComponent D u i * meanComponent D u j := by
    funext z
    change vectorSpinReadAt D u i (vectorTrialObservation D u z.1) *
        vectorSpinReadAt D u j (vectorTrialObservation D u z.1) =
      meanComponent D u i z * meanComponent D u j z
    rw [vectorSpinReadAt_path D u i z, vectorSpinReadAt_path D u j z]
  have hh := vectorTrialTransition_condExp D hqu f hf 1 hb
  rw [he] at hh
  have hC := hh.symm.trans (freshMeanProduct_condExp D hN ht hqu i j)
  filter_upwards [ha i,ha j,hP.quasiMeasurePreserving.ae hC] with z hi hj hCz
  change (∫ y, K i y*K j y ∂nativeAdvance D ht q u (trialState D ht q z)) = _
  calc
    _ = ∫ y, f (B y) ∂nativeAdvance D ht q u (trialState D ht q z) := by
      apply integral_congr_ae
      filter_upwards [hi,hj] with y hiy hjy
      change K i y = G i (B y) at hiy
      change K j y = G j (B y) at hjy
      rw [hiy,hjy]
      rfl
    _ = ∫ y, f y ∂vectorTrialTransition D q u (vectorTrialObservation D q (standardSKMarkedCompression z).1) := by
      rw [completedTransition_integral D ht hqu f hf, trialCompletedState_path]
      rfl
    _ = _ := hCz

end
end SKSharp.Thermal
