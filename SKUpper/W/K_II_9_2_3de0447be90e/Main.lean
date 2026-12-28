module
public import SKUpper.Statements.II.FinitePinnedPosterior
public import SKUpper.Definitions.Response
public import SKUpper.Statements.II.MarkedLimitParts
import QuantitativePaper.VectorRestartGridPathLaw
import QuantitativePaper.VectorFiniteFutureCovariance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter QuantitativePaper QuantitativeFollowup
open FourPapersCommon
open scoped ENNReal Topology
namespace SKUpper

private theorem pinRestartField_eq_of_le (D : Trial) (g : Couplings D.N × ℝ)
    (a r : Level) (x : Field D.N) (w : VectorBrownianSample D.N)
    (h : r ≤ a) : pinRestartField D g a r x w = x := by
  simp [pinRestartField, h]

private theorem pinRestartTransition_eq_dirac_of_le (D : Trial) (g : Couplings D.N × ℝ)
    (a r : Level) (x : Field D.N) (h : r ≤ a) :
    pinRestartTransition D g a r x = Measure.dirac x := by
  unfold pinRestartTransition
  calc
    (vectorBrownianMeasure D.N).map (pinRestartField D g a r x) =
        (vectorBrownianMeasure D.N).map (fun _ => x) :=
      Measure.map_congr (Eventually.of_forall fun w => pinRestartField_eq_of_le D g a r x w h)
    _ = Measure.dirac x := by rw [Measure.map_const]; simp

private theorem pinRestartSpin_probability (D : Trial) (g : Couplings D.N × ℝ)
    (a : Level) (x : Field D.N) : IsProbabilityMeasure (pinRestartSpin D g a x) := by
  unfold pinRestartSpin
  infer_instance

private theorem vectorNoiseRestartStatePath_one_zero {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ)
    (q : Paper.Overlap) (hq : (q : ℝ) = 1) (z : VectorNoiseInitialData n) :
    vectorNoiseRestartStatePath d σ q z (1 - (q : ℝ)) = z.1.2 := by
  have h0 : (1 - (q : ℝ)) = 0 := by rw [hq]; norm_num
  have hr : (1 - (q : ℝ)) ∈ Set.Icc (0 : ℝ) ((vectorRestartHorizon q : NNReal) : ℝ) := by
    simp [vectorRestartHorizon, hq]
  unfold vectorNoiseRestartStatePath
  rw [vectorNoiseStatePath_equation _ σ _ _ _ hr]
  simp only [h0, intervalIntegral.integral_same, vectorContinuousNoise_zero, smul_zero,
    add_zero]

private theorem cavityVectorEndpointAdvance_one {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (hq : (q : ℝ) = 1)
    (p : VectorState n) (w : VectorWienerPath n) :
    cavityVectorEndpointAdvance μ β t ht q (p, w) = p := by
  unfold cavityVectorEndpointAdvance
  rw [vectorNoiseRestartStatePath_one_zero _ _ q hq]

private theorem cavityVectorEndpointSpinKernel_one_real {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (hq : (q : ℝ) = 1)
    (p : VectorState n) (σ : Configuration n) :
    (cavityVectorEndpointSpinKernel μ β t ht q p).real {σ} =
      terminalWeight (vectorTerminalExponent n β t p.1 p.2) σ := by
  have hK : independentNoiseKernel (vectorWienerMeasure n)
      (cavityVectorEndpointAdvance μ β t ht q) p = Measure.dirac p := by
    rw [independentNoiseKernel_apply _ _ (measurable_cavityVectorEndpointAdvance μ β t ht q) p]
    have hf : (fun w : VectorWienerPath n => cavityVectorEndpointAdvance μ β t ht q (p, w)) =
        fun _ => p := funext fun w => cavityVectorEndpointAdvance_one μ β t ht q hq p w
    rw [hf, Measure.map_const]
    simp
  have hcomp : (cavityVectorEndpointSpinKernel μ β t ht q p) {σ} =
      ENNReal.ofReal (terminalWeight (vectorTerminalExponent n β t p.1 p.2) σ) := by
    unfold cavityVectorEndpointSpinKernel
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton σ), hK, lintegral_dirac]
    rw [terminalSpinKernel, Kernel.coe_mk, terminalLaw, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton σ)]
    rfl
  rw [Measure.real, hcomp, ENNReal.toReal_ofReal (terminalWeight_pos _ σ).le]

private theorem pinRestartSpin_one_real (D : Trial) (g : Couplings D.N × ℝ) (x : Field D.N)
    (σ : Configuration D.N) :
    (pinRestartSpin D g 1 x).real {σ} = pinGibbsWeight D g x σ := by
  unfold pinRestartSpin pinGibbsWeight
  exact cavityVectorEndpointSpinKernel_one_real _ _ _ _ 1 (by simp) (g, x) σ

end SKUpper

namespace SKUpper
open Set
open scoped NNReal

private def driftAfter {N : ℕ} (d : VectorAdditiveDriftData N) (a : Level) :
    VectorAdditiveDriftData N where
  drift r g y := if (a : ℝ) < (r : ℝ) then d.drift r g y else 0
  bound := d.bound
  spatialLip := d.spatialLip
  measurable := Measurable.ite (measurableSet_lt measurable_const
    (NNReal.continuous_coe.measurable.comp measurable_fst)) d.measurable measurable_const
  norm_le r g y := by
    split_ifs
    · exact d.norm_le r g y
    · simp
  lipschitz r g := by
    by_cases h : (a : ℝ) < (r : ℝ)
    · simpa [h] using d.lipschitz r g
    · simpa [h] using (LipschitzWith.const (0 : Field N)).weaken
        (show 0 ≤ d.spatialLip from zero_le)

private theorem measurable_driftAfter {N : ℕ} (d : VectorAdditiveDriftData N) :
    Measurable (fun p : Level × ℝ≥0 × (Couplings N × ℝ) × Field N =>
      (driftAfter d p.1).drift p.2.1 p.2.2.1 p.2.2.2) :=
  Measurable.ite
    (measurableSet_lt (continuous_subtype_val.measurable.comp measurable_fst)
      (NNReal.continuous_coe.measurable.comp measurable_snd.fst))
    (d.measurable.comp measurable_snd) measurable_const

private theorem measurable_noiseStateAfter {N : ℕ} (d : VectorAdditiveDriftData N) (σ : ℝ) :
    Measurable (fun p : ℝ × Level × VectorNoiseInitialData N =>
      vectorNoiseStatePath (driftAfter d p.2.1) σ 1 p.2.2 p.1) := by
  let F (p : Level × VectorNoiseInitialData N) :=
    vectorContinuousNoiseDrift (driftAfter d p.1) σ p.2
  have hF : Measurable (fun p : (ℝ × Field N) × Level × VectorNoiseInitialData N =>
      F p.2 p.1.1 p.1.2) := by
    exact (measurable_driftAfter d).comp (measurable_snd.fst.prodMk
      ((continuous_real_toNNReal.measurable.comp measurable_fst.fst).prodMk
        (measurable_snd.snd.fst.fst.prodMk
          ((measurable_snd.snd.fst.snd.add measurable_fst.snd).add
            ((continuous_vectorContinuousNoise.measurable.comp
              (measurable_fst.fst.prodMk measurable_snd.snd.snd)).const_smul σ)))))
  have hPic := VectorIntegralPicard.measurable_uncurry_solution_compProj
    (show (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) by norm_num) (0 : Field N) F
    (fun p => bounded_vectorContinuousNoiseDrift (driftAfter d p.1) σ p.2) hF
  exact (measurable_snd.snd.fst.snd.add hPic).add
    ((continuous_vectorContinuousNoise.measurable.comp
      (measurable_fst.prodMk measurable_snd.snd.snd)).const_smul σ)

private def pinPath {N : ℕ} (d : VectorAdditiveDriftData N) (σ : ℝ) (g : Couplings N × ℝ)
    (a : Level) (x : Field N) (w : VectorBrownianSample N) : ℝ → Field N :=
  let W := vectorCanonicalBrownianPath w
  vectorNoiseStatePath (driftAfter d a) σ 1 ((g, x - σ • vectorContinuousNoise W a), W)

private theorem noise_future_add {N : ℕ} (a : Level) (g : Couplings N × ℝ)
    (w : VectorBrownianSample N) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 - (a : ℝ))) :
    vectorContinuousNoise (vectorCanonicalBrownianPath w) ((a : ℝ) + s) -
        vectorContinuousNoise (vectorCanonicalBrownianPath w) a =
      vectorContinuousNoise (vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) s := by
  let an := (a : ℝ).toNNReal
  let sn := s.toNNReal
  have ha : (an : ℝ) = (a : ℝ) := Real.coe_toNNReal _ a.property.1
  have ht : (sn : ℝ) = s := Real.coe_toNNReal _ hs.1
  have hsum : an + sn ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_add, NNReal.coe_one, ha, ht]
    linarith [hs.2]
  have han : an ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    simpa only [ha, NNReal.coe_one] using a.property.2
  have hsn : sn ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [ht, NNReal.coe_one]
    linarith [a.property.1, hs.2]
  have h1 := vectorContinuousNoise_canonical (g, w) (an + sn) hsum
  have h2 := vectorContinuousNoise_canonical (g, w) an han
  have h3 := vectorContinuousNoise_future an (g, w) sn hsn
  rw [NNReal.coe_add, ha, ht] at h1
  rw [ha] at h2
  rw [ht] at h3
  rw [h1, h2]
  exact h3.symm

private theorem pinPath_shift {N : ℕ} (d : VectorAdditiveDriftData N) (σ : ℝ)
    (g : Couplings N × ℝ) (a : Level) (x : Field N) (w : VectorBrownianSample N)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 - (a : ℝ))) :
    pinPath d σ g a x w ((a : ℝ) + r) =
      vectorNoiseRestartStatePath d σ a
        ((g, x), vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) r := by
  let X := pinPath d σ g a x w
  have hX : Continuous X := continuous_vectorNoiseStatePath _ _ _ _
  have hH : ((vectorRestartHorizon a : ℝ≥0) : ℝ) = 1 - (a : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)
  unfold vectorNoiseRestartStatePath
  apply vectorNoiseStatePath_unique _ _ _ _ (fun s => X ((a : ℝ) + s))
    (hX.comp (continuous_const.add continuous_id)) _ r (by simpa only [hH] using hr)
  intro s hs
  rw [hH] at hs
  have hu : (a : ℝ) + s ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) :=
    ⟨by linarith [a.property.1, hs.1], by simp; linarith [hs.2]⟩
  let f : ℝ → Field N := fun u => d.drift u.toNNReal g (X u)
  have hi : (∫ u in (0 : ℝ)..((a : ℝ) + s),
      (driftAfter d a).drift u.toNNReal g (X u)) = ∫ u in (a : ℝ)..((a : ℝ) + s), f u := by
    have h₁ : (0 : ℝ) ≤ (a : ℝ) + s := hu.1
    have h₂ : (a : ℝ) ≤ (a : ℝ) + s := by linarith [hs.1]
    rw [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]
    calc
      _ = ∫ u in Ioc (0 : ℝ) ((a : ℝ) + s), (Ioi (a : ℝ)).indicator f u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u h
        simp [f, driftAfter, Real.coe_toNNReal _ h.1.le, Set.indicator]
      _ = _ := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        have he : Ioi (a : ℝ) ∩ Ioc 0 ((a : ℝ) + s) = Ioc (a : ℝ) ((a : ℝ) + s) :=
          Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩,
            fun h => ⟨h.1, a.property.1.trans_lt h.1, h.2⟩⟩
        rw [he]
  have hshift : (∫ u in (0 : ℝ)..s,
      (vectorTimeShiftDriftData d (a : ℝ).toNNReal).drift u.toNNReal g (X ((a : ℝ) + u))) =
      ∫ u in (a : ℝ)..((a : ℝ) + s), f u := by
    calc
      _ = ∫ u in (0 : ℝ)..s, f ((a : ℝ) + u) := by
        apply intervalIntegral.integral_congr
        intro u h
        rw [uIcc_of_le hs.1] at h
        simp only [vectorTimeShiftDriftData, f, Real.toNNReal_add a.property.1 h.1]
      _ = _ := by
        simpa only [add_zero] using
          intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := s) f (a : ℝ)
  have he := vectorNoiseStatePath_equation (driftAfter d a) σ 1
    ((g, x - σ • vectorContinuousNoise (vectorCanonicalBrownianPath w) a),
      vectorCanonicalBrownianPath w) _ hu
  change X ((a : ℝ) + s) = x - σ • vectorContinuousNoise (vectorCanonicalBrownianPath w) a +
    σ • vectorContinuousNoise (vectorCanonicalBrownianPath w) ((a : ℝ) + s) +
    ∫ u in (0 : ℝ)..((a : ℝ) + s), (driftAfter d a).drift u.toNNReal g (X u) at he
  change X ((a : ℝ) + s) = x + σ • vectorContinuousNoise
    (vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) s + _
  rw [hshift, he, hi, ← noise_future_add a g w s hs, smul_sub]
  abel

private theorem restart_at_zero {N : ℕ} (d : VectorAdditiveDriftData N) (σ : ℝ)
    (a : Level) (z : VectorNoiseInitialData N) :
    vectorNoiseRestartStatePath d σ a z 0 = z.1.2 := by
  unfold vectorNoiseRestartStatePath
  rw [vectorNoiseStatePath_equation _ σ _ _ 0 ⟨le_rfl, (vectorRestartHorizon a).coe_nonneg⟩]
  simp

private theorem pinRestartField_eq_pinPath (D : Trial) (g : Couplings D.N × ℝ)
    (a r : Level) (x : Field D.N) (w : VectorBrownianSample D.N) :
    pinRestartField D g a r x w =
      pinPath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt (fieldSpeed D.β D.ρ)) g a x w (max (a : ℝ) (r : ℝ)) := by
  by_cases h : r ≤ a
  · rw [pinRestartField_eq_of_le D g a r x w h, max_eq_left (show (r : ℝ) ≤ a from h)]
    have he := pinPath_shift (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt (fieldSpeed D.β D.ρ)) g a x w 0 ⟨le_rfl, sub_nonneg.mpr a.property.2⟩
    simpa only [add_zero, restart_at_zero] using he.symm
  · have h' : (a : ℝ) ≤ r := le_of_lt (lt_of_not_ge h)
    rw [pinRestartField, ite_eq_right h, max_eq_right h']
    have he := pinPath_shift (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt (fieldSpeed D.β D.ρ)) g a x w ((r : ℝ) - (a : ℝ))
      ⟨sub_nonneg.mpr h', by linarith [r.property.2]⟩
    simpa only [add_sub_cancel] using he.symm

private abbrev TransitionInput (N : ℕ) := (Couplings N × ℝ) × Level × Level × Field N
private abbrev SpinInput (N : ℕ) := (Couplings N × ℝ) × Level × Field N

set_option maxHeartbeats 1200000 in
private theorem measurable_pinRestartField (D : Trial) :
    Measurable (fun p : (Couplings D.N × ℝ) × Level × Level × Field D.N ×
      VectorBrownianSample D.N => pinRestartField D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  simp_rw [pinRestartField_eq_pinPath]
  let c := Real.sqrt (fieldSpeed D.β D.ρ)
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let P := (Couplings D.N × ℝ) × Level × Level × Field D.N × VectorBrownianSample D.N
  let W (p : P) := vectorCanonicalBrownianPath p.2.2.2.2
  have hW : Measurable W :=
    measurable_vectorCanonicalBrownianPath.comp measurable_snd.snd.snd.snd
  have ha : Measurable (fun p : P => (p.2.1 : ℝ)) :=
    continuous_subtype_val.measurable.comp measurable_snd.fst
  have hr : Measurable (fun p : P => (p.2.2.1 : ℝ)) :=
    continuous_subtype_val.measurable.comp measurable_snd.snd.fst
  have hX : Measurable (fun p : P => p.2.2.2.1 - c • vectorContinuousNoise (W p) p.2.1) :=
    measurable_snd.snd.snd.fst.sub
      ((continuous_vectorContinuousNoise.measurable.comp (ha.prodMk hW)).const_smul c)
  exact (measurable_noiseStateAfter d c).comp
    ((ha.max hr).prodMk
      (measurable_snd.fst.prodMk ((measurable_fst.prodMk hX).prodMk hW)))

private theorem measurable_pinRestartTransition (D : Trial) :
    Measurable (fun p : TransitionInput D.N => pinRestartTransition D p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let F (p : TransitionInput D.N × VectorBrownianSample D.N) :=
    pinRestartField D p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  have hF : Measurable F := (measurable_pinRestartField D).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.fst.prodMk
        (measurable_fst.snd.snd.snd.prodMk measurable_snd))))
  let K := independentNoiseKernel (vectorBrownianMeasure D.N) F
  have hK (p : TransitionInput D.N) :
      K p = pinRestartTransition D p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    independentNoiseKernel_apply _ _ hF p
  have he : (fun p : TransitionInput D.N =>
      pinRestartTransition D p.1 p.2.1 p.2.2.1 p.2.2.2) =
      (K : TransitionInput D.N → Measure (Field D.N)) := funext fun p => (hK p).symm
  rw [he]
  exact K.measurable

private theorem pinRestartField_one_eq (D : Trial) (g : Couplings D.N × ℝ)
    (a : Level) (x : Field D.N) (w : VectorBrownianSample D.N) :
    (g, pinRestartField D g a 1 x w) =
      cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) a
        ((g, x), vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) := by
  refine Prod.ext ?_ ?_
  · rfl
  rw [pinRestartField_eq_pinPath]
  have hc : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
    simp [fieldSpeed, oldTime, mul_comm]
  simp only [cavityVectorEndpointAdvance, hc]
  have he := pinPath_shift
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) g a x w (1 - (a : ℝ))
    ⟨sub_nonneg.mpr a.property.2, le_rfl⟩
  change pinPath _ _ _ _ _ _ (max (a : ℝ) 1) = _
  simpa only [max_eq_right a.property.2, show (a : ℝ) + (1 - a) = 1 by ring] using he

private theorem map_futurePath {N : ℕ} (g : Couplings N × ℝ) (a : Level) :
    (vectorBrownianMeasure N).map
      (fun w => vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) = vectorWienerMeasure N := by
  change (Measure.pi (fun _ : Fin N => Paper.canonicalBrownianMeasure)).map
    (fun w i => canonicalFutureBrownianPath (a : ℝ).toNNReal (w i)) = _
  rw [Measure.pi_map_pi
    (fun _ => (measurable_canonicalFutureBrownianPath (a : ℝ).toNNReal).aemeasurable)]
  simp only [canonicalFutureBrownianPath_law]
  rfl

private def pinEndpointKernel (D : Trial) : Kernel (SpinInput D.N) (VectorState D.N) :=
  independentNoiseKernel (vectorBrownianMeasure D.N) (fun p =>
    (p.1.1, pinRestartField D p.1.1 p.1.2.1 1 p.1.2.2 p.2))

private theorem measurable_pinEndpointMap (D : Trial) :
    Measurable (fun p : SpinInput D.N × VectorBrownianSample D.N =>
      (p.1.1, pinRestartField D p.1.1 p.1.2.1 1 p.1.2.2 p.2)) :=
  measurable_fst.fst.prodMk ((measurable_pinRestartField D).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_const.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))))

private theorem pinEndpointKernel_apply (D : Trial) (g : Couplings D.N × ℝ)
    (a : Level) (x : Field D.N) :
    pinEndpointKernel D (g, a, x) = independentNoiseKernel (vectorWienerMeasure D.N)
      (cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) a) (g, x) := by
  rw [pinEndpointKernel, independentNoiseKernel_apply _ _ (measurable_pinEndpointMap D),
    independentNoiseKernel_apply _ _ (measurable_cavityVectorEndpointAdvance _ _ _ _ _)]
  have h1 : Measurable (fun w : VectorBrownianSample D.N =>
      vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) :=
    (measurable_vectorFutureBrownianPath _).comp measurable_prodMk_left
  have h2 : Measurable (fun W : VectorWienerPath D.N =>
      cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) a ((g, x), W)) :=
    (measurable_cavityVectorEndpointAdvance _ _ _ _ _).comp measurable_prodMk_left
  rw [← map_futurePath g a, Measure.map_map h2 h1]
  congr 1
  exact funext (pinRestartField_one_eq D g a x)

private theorem pinRestartSpin_eq_kernel (D : Trial) (g : Couplings D.N × ℝ)
    (a : Level) (x : Field D.N) :
    pinRestartSpin D g a x =
      ((terminalSpinKernel (fun p : VectorState D.N =>
        vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
        (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))) ∘ₖ
        pinEndpointKernel D) (g, a, x) := by
  unfold pinRestartSpin cavityVectorEndpointSpinKernel
  ext S hS
  rw [Kernel.comp_apply' _ _ _ hS, Kernel.comp_apply' _ _ _ hS, pinEndpointKernel_apply]

private theorem measurable_pinRestartSpin (D : Trial) :
    Measurable (fun p : SpinInput D.N => pinRestartSpin D p.1 p.2.1 p.2.2) := by
  simp_rw [pinRestartSpin_eq_kernel]
  exact (Kernel.measurable _).comp (by fun_prop)

private theorem terminalMean_singleton {N : ℕ} (E : Configuration N → ℝ)
    (σ : Configuration N) :
    terminalMean E (({σ} : Set (Configuration N)).indicator (fun _ => 1)) =
      terminalWeight E σ := by
  classical
  unfold terminalMean
  rw [Finset.sum_eq_single σ]
  · rw [indicator_of_mem (mem_singleton σ), mul_one]
  · intro τ _ h
    rw [indicator_of_notMem (show τ ∉ ({σ} : Set (Configuration N)) from h), mul_zero]
  · simp

private theorem continuous_pinGibbsWeight (D : Trial) (σ : Configuration D.N) :
    Continuous (fun p : VectorState D.N => pinGibbsWeight D p.1 p.2 σ) := by
  simpa only [terminalMean_singleton, pinGibbsWeight] using
    continuous_vectorTerminalMean_joint D.β (oldTime D)
      (({σ} : Set (Configuration D.N)).indicator (fun _ => (1 : ℝ)))

private theorem pinRestartSpin_real_integral (D : Trial) (g : Couplings D.N × ℝ)
    (a : Level) (x : Field D.N) (σ : Configuration D.N) :
    (pinRestartSpin D g a x).real {σ} =
      ∫ w, pinGibbsWeight D g (pinRestartField D g a 1 x w) σ ∂vectorBrownianMeasure D.N := by
  let f : Configuration D.N → ℝ := ({σ} : Set (Configuration D.N)).indicator (fun _ => 1)
  have hf : Integrable f (pinRestartSpin D g a x) := by
    have := pinRestartSpin_probability D g a x
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton σ)
  have he := integral_indicator_const (μ := pinRestartSpin D g a x)
    (1 : ℝ) (measurableSet_singleton σ)
  change (∫ s, f s ∂pinRestartSpin D g a x) = _ at he
  rw [smul_eq_mul, mul_one] at he
  rw [← he, pinRestartSpin_eq_kernel D g a x, Kernel.integral_comp
    (by simpa only [pinRestartSpin_eq_kernel D g a x] using hf)]
  rw [pinEndpointKernel, independentNoiseKernel_apply _ _ (measurable_pinEndpointMap D)]
  let K := terminalSpinKernel (fun p : VectorState D.N =>
    vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))
  have hM : Measurable (fun w : VectorBrownianSample D.N =>
      (g, pinRestartField D g a 1 x w)) :=
    (measurable_pinEndpointMap D).comp (measurable_prodMk_left (x := (g, a, x)))
  have hF : (fun p => ∫ s, f s ∂K p) = fun p : VectorState D.N =>
      pinGibbsWeight D p.1 p.2 σ := by
    ext p
    change (∫ s, f s ∂terminalLaw (vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)) = _
    rw [integral_terminalLaw, terminalMean_singleton, pinGibbsWeight]
  change (∫ p, (fun p => ∫ s, f s ∂K p) p ∂(vectorBrownianMeasure D.N).map
      (fun w => (g, pinRestartField D g a 1 x w))) = _
  rw [hF, integral_map hM.aemeasurable]
  exact (continuous_pinGibbsWeight D σ).measurable.aestronglyMeasurable

private theorem tendsto_round_coe {fixed : Set Level} (M : RetainedMesh fixed) (a : Level) :
    Tendsto (fun n => (M.round n a : ℝ)) atTop (𝓝 (a : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [M.uniform (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq]
  exact (hn a).trans_lt (by linarith)

private theorem integral_startDifference (a b : Level) (C : ℝ) :
    (∫ s in (0 : ℝ)..1, (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => C) s) =
      max ((b : ℝ) - (a : ℝ)) 0 * C := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have he : Ioc (a : ℝ) (b : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc (a : ℝ) (b : ℝ) :=
    inter_eq_left.mpr (Ioc_subset_Ioc_left a.property.1 |>.trans
      (Ioc_subset_Ioc_right b.property.2))
  rw [he, integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioc, ENNReal.toReal_ofReal']

private theorem tendsto_pinRestartField (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (hM : NestedRightRounding M)
    (hCDF : Tendsto (fun n => Paper.parisiCDFDistance (pinRoundedTrial D M n).profile.val
      D.profile.val) atTop (𝓝 0))
    (g : Couplings D.N × ℝ) (a : Level) (x : Field D.N) (xn : ℕ → Field D.N)
    (hx : Tendsto xn atTop (𝓝 x)) (w : VectorBrownianSample D.N) (r : Level) :
    Tendsto (fun n => pinRestartField (pinRoundedTrial D M n) g
      (M.round n a) (M.round n r) (xn n) w) atTop (𝓝 (pinRestartField D g a r x w)) := by
  let μ := D.profile.val
  let ν (n : ℕ) := (pinRoundedTrial D M n).profile.val
  let d := vectorMeasureDriftData (n := D.N) μ D.β (oldTime D) (oldTimeBound D)
  let dn (n : ℕ) := vectorMeasureDriftData (n := D.N) (ν n) D.β (oldTime D) (oldTimeBound D)
  let c := (1 - oldTime D) * D.β ^ 2
  let σ := Real.sqrt (fieldSpeed D.β D.ρ)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (oldTimeBound D)) (sq_nonneg _)
  let G (n : ℕ) := (2 * ((D.N : ℝ) * c + D.N)) * Real.sqrt (Paper.parisiCDFDistance (ν n) μ)
  have hG0 (n : ℕ) : 0 ≤ G n := by dsimp only [G]; positivity
  have hG : Tendsto G atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, G] using hCDF.sqrt.const_mul (2 * ((D.N : ℝ) * c + D.N))
  let an (n : ℕ) := M.round n a
  let A (n : ℕ) (s : ℝ) := c * (Real.sqrt D.N * |Paper.parisiCDF (ν n) s - Paper.parisiCDF μ s| + G n)
  let B (n : ℕ) := (Ioc (a : ℝ) (an n : ℝ)).indicator (fun _ => (d.bound : ℝ))
  have hAi (n : ℕ) : IntervalIntegrable (A n) volume 0 1 :=
    (((Paper.parisiCDF_abs_diff_intervalIntegrable (ν n) μ 0 1).const_mul
      (Real.sqrt D.N)).add intervalIntegrable_const).const_mul c
  have hBi (n : ℕ) : IntervalIntegrable (B n) volume 0 1 := by
    refine (intervalIntegrable_const (c := (d.bound : ℝ))).mono_fun'
      (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by
      simp only [B, Set.indicator]
      split_ifs <;> simp
  have hA0 (n : ℕ) (s : ℝ) : 0 ≤ A n s := by dsimp only [A]; positivity
  have hB0 (n : ℕ) (s : ℝ) : 0 ≤ B n s := indicator_nonneg (fun _ _ => d.bound.coe_nonneg) _
  have hdiff (n : ℕ) (s : ℝ≥0) (y : Field D.N) :
      ‖(driftAfter (dn n) (an n)).drift s g y - (driftAfter d a).drift s g y‖ ≤
        A n s + B n s := by
    have ha : (a : ℝ) ≤ an n := hM.1 n a
    by_cases hn : (an n : ℝ) < (s : ℝ)
    · simp only [driftAfter, ite_eq_left hn, ite_eq_left (ha.trans_lt hn),
        B, indicator_of_notMem (show (s : ℝ) ∉ Ioc (a : ℝ) (an n : ℝ) from fun h => hn.not_ge h.2),
        add_zero]
      exact norm_vectorMeasureDrift_sub_le (ν n) μ D.β (oldTime D) (oldTimeBound D)
        (G n) (hG0 n) (fun q p z => by
          rw [← dist_eq_norm]
          exact vectorMeasureGradient_CDFDistance_dist_le _ _ _ _ (oldTimeBound D) _ _ _) s g y
    · by_cases ht : (a : ℝ) < (s : ℝ)
      · simp only [driftAfter, ite_eq_right hn, ite_eq_left ht, B,
          indicator_of_mem (show (s : ℝ) ∈ Ioc (a : ℝ) (an n : ℝ) from ⟨ht, le_of_not_gt hn⟩),
          zero_sub, norm_neg]
        exact (d.norm_le s g y).trans (le_add_of_nonneg_left (hA0 n s))
      · simpa only [driftAfter, ite_eq_right hn, ite_eq_right ht, sub_zero, norm_zero] using
          add_nonneg (hA0 n s) (hB0 n s)
  have hA : Tendsto (fun n => ∫ s in (0 : ℝ)..1, A n s) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ s in (0 : ℝ)..1, A n s) =
        c * (Real.sqrt D.N * Paper.parisiCDFDistance (ν n) μ + G n) :=
      vectorMeasureDrift_envelope_integral (n := D.N) (ν n) μ D.β (oldTime D) (G n)
    simp only [he]
    simpa only [mul_zero, add_zero] using ((hCDF.const_mul (Real.sqrt D.N)).add hG).const_mul c
  have ha := tendsto_round_coe M a
  have hB : Tendsto (fun n => ∫ s in (0 : ℝ)..1, B n s) atTop (𝓝 0) := by
    simp only [B, integral_startDifference]
    have hb := (ha.sub_const (a : ℝ)).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [an, sub_self, max_self, zero_mul] using hb.mul_const (d.bound : ℝ)
  let W := vectorCanonicalBrownianPath w
  let v (n : ℕ) := xn n - σ • vectorContinuousNoise W (an n)
  let u := x - σ • vectorContinuousNoise W a
  have hN : Continuous (fun s : ℝ => σ • vectorContinuousNoise W s) :=
    (continuous_vectorContinuousNoise.comp (continuous_id.prodMk continuous_const)).const_smul σ
  have hv : Tendsto (fun n => ‖v n - u‖) atTop (𝓝 0) := by
    simpa only [v, u, an, Function.comp_def, sub_self, norm_zero] using
      ((hx.sub ((hN.tendsto _).comp ha)).sub_const u).norm
  let R (n : ℕ) := max (an n : ℝ) (M.round n r : ℝ)
  let X (n : ℕ) := pinPath (dn n) σ g (an n) (xn n) w
  let Y := pinPath d σ g a x w
  have hR : Tendsto R atTop (𝓝 (max (a : ℝ) (r : ℝ))) :=
    ha.max (tendsto_round_coe M r)
  have hY : Tendsto (fun n => Y (R n)) atTop (𝓝 (Y (max (a : ℝ) (r : ℝ)))) :=
    ((continuous_vectorNoiseStatePath (driftAfter d a) σ 1 ((g, u), W)).tendsto _).comp hR
  have hbound (n : ℕ) : ‖X n (R n) - Y (R n)‖ ≤
      (‖v n - u‖ + ((∫ s in (0 : ℝ)..1, A n s) + ∫ s in (0 : ℝ)..1, B n s)) *
        Real.exp (d.spatialLip : ℝ) := by
    have hr0 : 0 ≤ R n := (an n).property.1.trans (le_max_left _ _)
    have hr1 : R n ≤ 1 := max_le (an n).property.2 (M.round n r).property.2
    have h := norm_vectorNoiseStatePath_sub_le_of_L1Drift (driftAfter (dn n) (an n))
      (driftAfter d a) σ 1 g g (v n) u W (fun s => A n s + B n s) (hAi n |>.add (hBi n))
      (fun s _ => add_nonneg (hA0 n s) (hB0 n s)) (fun s _ => hdiff n s) (R n)
      ⟨hr0, hr1⟩
    change ‖X n (R n) - Y (R n)‖ ≤ _ at h
    rw [NNReal.coe_one, intervalIntegral.integral_add (hAi n) (hBi n)] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by
      exact add_nonneg (norm_nonneg _) (add_nonneg
        (intervalIntegral.integral_nonneg zero_le_one (fun s _ => hA0 n s))
        (intervalIntegral.integral_nonneg zero_le_one (fun s _ => hB0 n s))))
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right d.spatialLip.coe_nonneg hr1
  have hnorm := squeeze_zero (fun n => norm_nonneg _) hbound
    (by simpa only [zero_add, zero_mul] using ((hv.add (hA.add hB)).mul_const
      (Real.exp (d.spatialLip : ℝ))))
  have he : (fun n => pinRestartField (pinRoundedTrial D M n) g (M.round n a)
      (M.round n r) (xn n) w) = fun n => X n (R n) := funext fun n =>
    pinRestartField_eq_pinPath (pinRoundedTrial D M n) g (M.round n a) (M.round n r) (xn n) w
  rw [he, pinRestartField_eq_pinPath]
  change Tendsto (fun n => X n (R n)) atTop (𝓝 (Y (max (a : ℝ) (r : ℝ))))
  exact tendsto_of_tendsto_of_dist hY (by simpa only [dist_eq_norm, norm_sub_rev] using hnorm)

private theorem gibbsWeight_norm_le (D : Trial) (g : Couplings D.N × ℝ)
    (y : Field D.N) (σ : Configuration D.N) : ‖pinGibbsWeight D g y σ‖ ≤ 1 := by
  let E := vectorTerminalExponent D.N D.β (oldTime D) g y
  change ‖terminalWeight E σ‖ ≤ 1
  rw [Real.norm_of_nonneg (terminalWeight_pos E σ).le]
  exact (Finset.single_le_sum (fun τ _ => (terminalWeight_pos E τ).le)
    (Finset.mem_univ σ)).trans_eq (terminalWeight_sum E)

private theorem measurable_pinRestartSection (D : Trial) (g : Couplings D.N × ℝ)
    (a r : Level) (x : Field D.N) : Measurable (pinRestartField D g a r x) :=
  (measurable_pinRestartField D).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))))

set_option maxHeartbeats 1000000 in
private theorem tendsto_integral_gibbs (D : Trial) (g : Couplings D.N × ℝ)
    (σ : Configuration D.N) (F : ℕ → VectorBrownianSample D.N → Field D.N)
    (Y : VectorBrownianSample D.N → Field D.N) (hF : ∀ n, Measurable (F n))
    (hY : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (Y w))) :
    Tendsto (fun n => ∫ w, pinGibbsWeight D g (F n w) σ ∂vectorBrownianMeasure D.N) atTop
      (𝓝 (∫ w, pinGibbsWeight D g (Y w) σ ∂vectorBrownianMeasure D.N)) := by
  let K (y : VectorState D.N) := pinGibbsWeight D y.1 y.2 σ
  let A (n : ℕ) (w : VectorBrownianSample D.N) : VectorState D.N := (g, F n w)
  let B (w : VectorBrownianSample D.N) : VectorState D.N := (g, Y w)
  have hK : Continuous K := continuous_pinGibbsWeight D σ
  have hA (n : ℕ) : Measurable (A n) := measurable_const.prodMk (hF n)
  have hB (w : VectorBrownianSample D.N) : Tendsto (fun n => A n w) atTop (𝓝 (B w)) :=
    tendsto_const_nhds.prodMk_nhds (hY w)
  let U (n : ℕ) (w : VectorBrownianSample D.N) := K (A n w)
  let V (w : VectorBrownianSample D.N) := K (B w)
  change Tendsto (fun n => ∫ w, U n w ∂vectorBrownianMeasure D.N) atTop
    (𝓝 (∫ w, V w ∂vectorBrownianMeasure D.N))
  refine tendsto_integral_of_dominated_convergence (μ := vectorBrownianMeasure D.N)
    (F := U) (f := V) (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (hK.measurable.comp (hA n)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun w => gibbsWeight_norm_le D g (F n w) σ
  · exact Eventually.of_forall fun w => (hK.tendsto (B w)).comp (hB w)

set_option maxHeartbeats 1000000 in
private theorem tendsto_pinRestartSpin (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed)
    (g : Couplings D.N × ℝ) (a : Level) (x : Field D.N) (xn : ℕ → Field D.N)
    (h : ∀ w : VectorBrownianSample D.N,
      Tendsto (fun n => pinRestartField (pinRoundedTrial D M n) g (M.round n a) 1 (xn n) w)
        atTop (𝓝 (pinRestartField D g a 1 x w))) (σ : Configuration D.N) :
    Tendsto (fun n => (pinRestartSpin (pinRoundedTrial D M n) g (M.round n a) (xn n)).real {σ})
      atTop (𝓝 ((pinRestartSpin D g a x).real {σ})) := by
  let F (n : ℕ) (w : VectorBrownianSample D.N) :=
    pinRestartField (pinRoundedTrial D M n) g (M.round n a) 1 (xn n) w
  have hm (n : ℕ) : Measurable (F n) :=
    measurable_pinRestartSection (pinRoundedTrial D M n) g (M.round n a) 1 (xn n)
  have hlim := tendsto_integral_gibbs D g σ F (pinRestartField D g a 1 x) hm h
  have hEq (n : ℕ) :
      (∫ w, pinGibbsWeight D g (F n w) σ ∂vectorBrownianMeasure D.N) =
        (pinRestartSpin (pinRoundedTrial D M n) g (M.round n a) (xn n)).real {σ} :=
    (pinRestartSpin_real_integral (pinRoundedTrial D M n) g (M.round n a) (xn n) σ).symm
  have h0 := pinRestartSpin_real_integral D g a x σ
  exact h0.symm ▸ hlim.congr' (Eventually.of_forall hEq)

private theorem shiftedRestart_of_grid (H : MarkedLimitMovingMarkedGridStatement) :
    ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    (Measurable (fun p : (Couplings D.N × ℝ) × Level × Level × Field D.N ×
      VectorBrownianSample D.N => pinRestartField D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) ∧
    (Measurable (fun p : TransitionInput D.N =>
      pinRestartTransition D p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (Measurable (fun p : SpinInput D.N => pinRestartSpin D p.1 p.2.1 p.2.2)) ∧
    (∀ g a x, pinRestartTransition D g a a x = Measure.dirac x ∧
      IsProbabilityMeasure (pinRestartSpin D g a x)) ∧
    (∀ g x (σ : Configuration D.N), (pinRestartSpin D g 1 x).real {σ} = pinGibbsWeight D g x σ) ∧
    ∀ (fixed : Set Level) (M : RetainedMesh fixed), NestedRightRounding M →
    ∀ g (a : Level) (x : Field D.N) (xn : ℕ → Field D.N), Tendsto xn atTop (𝓝 x) →
    (∀ w r, a ≤ r →
      Tendsto (fun n => pinRestartField (pinRoundedTrial D M n) g
        (M.round n a) (M.round n r) (xn n) w) atTop
          (𝓝 (pinRestartField D g a r x w))) ∧
    ∀ σ : Configuration D.N,
      Tendsto (fun n => (pinRestartSpin (pinRoundedTrial D M n) g
        (M.round n a) (xn n)).real {σ}) atTop (𝓝 ((pinRestartSpin D g a x).real {σ})) := by
  intro D hN hρ
  refine ⟨measurable_pinRestartField D, measurable_pinRestartTransition D, measurable_pinRestartSpin D,
    fun g a x => ⟨pinRestartTransition_eq_dirac_of_le D g a a x le_rfl, pinRestartSpin_probability D g a x⟩,
    pinRestartSpin_one_real D, ?_⟩
  intro fixed M hM g a x xn hx
  have h := tendsto_pinRestartField D M hM (H.2 D hN hρ fixed M hM).2.2.1 g a x xn hx
  refine ⟨fun w r _ => h w r, tendsto_pinRestartSpin D M g a x xn (fun w => ?_)⟩
  simpa only [M.one] using h w 1

end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open scoped BigOperators NNReal InnerProductSpace

private def tailDepth {k : ℕ} (i : Fin (k + 2)) : ℕ := k + 1 - i.val

private def tailNode {k : ℕ} (i : Fin (k + 2)) (j : Fin (tailDepth i + 1)) :
    Fin (k + 2) := ⟨i.val + j.val, by have hj := j.isLt; unfold tailDepth at hj; omega⟩

private def tailEdge {k : ℕ} (i : Fin (k + 2)) (j : Fin (tailDepth i)) :
    Fin (k + 1) := ⟨i.val + j.val, by have hj := j.isLt; unfold tailDepth at hj; omega⟩

private def tailCoordinates {N k : ℕ} (i : Fin (k + 2)) (z : VectorGaussianSpace N k) :
    Fin (tailDepth i) → Field N :=
  fun j => (vectorEuclideanCoordinates N k z).2 (tailEdge i j).succ

private theorem measurable_tailCoordinates {N k : ℕ} (i : Fin (k + 2)) :
    Measurable (tailCoordinates (N := N) i) :=
  Measurable.of_eval fun j => (measurable_pi_apply (tailEdge i j).succ).comp
    (measurable_vectorEuclideanCoordinates N k).snd

private theorem pinField_next {N k : ℕ} (G : FinitePinGrid N k) (z : VectorGaussianSpace N k)
    (j : Fin (k + 1)) :
    G.field 0 j.succ z = G.field 0 j.castSucc z +
      vectorFieldIncrement G.scheme G.β (1 - G.ρ) j.succ • (vectorEuclideanCoordinates N k z).2 j.succ := by
  simp only [FinitePinGrid.field, Real.sqrt_zero, zero_smul, add_zero]
  rw [vectorCoordinateHistory_next]
  simp [vectorCoordinateUpdate, show j.val + 1 ≤ k + 1 by omega,
    vectorStateUpdate, fieldShift, vectorFieldIncrement]

private theorem continuationField_next {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k + 2)) (x : Field N) (z : VectorGaussianSpace N k) (j : Fin (k + 1)) :
    G.continuationField i j.succ x z = G.continuationField i j.castSucc x z +
      vectorFieldIncrement G.scheme G.β (1 - G.ρ) j.succ • (vectorEuclideanCoordinates N k z).2 j.succ := by
  simp only [FinitePinGrid.continuationField, pinField_next]
  abel

private theorem tailHistory_field {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N)
    (z : VectorGaussianSpace N k) (j : Fin (tailDepth i + 1)) :
    (vectorHistoryFrom G.scheme G.β (1 - G.ρ) (k + 2 - tailDepth i)
      g x (tailDepth i) (tailCoordinates i z) j).2 =
        G.continuationField i (tailNode i j) x z := by
  induction j using Fin.induction with
  | zero =>
    rw [vectorHistoryFrom_initial, show tailNode i 0 = i from Fin.ext (Nat.add_zero _)]
    simp [FinitePinGrid.continuationField]
  | succ j ih =>
    have h : k + 2 - tailDepth i = i.val + 1 := by unfold tailDepth; omega
    have h' : i.val + j.val ≤ k := by
      have hj := j.isLt
      unfold tailDepth at hj
      omega
    have he :
        tailNode i j.succ = (tailEdge i j).succ :=
      Fin.ext (by simp [tailNode, tailEdge]; omega)
    have he' : tailNode i j.castSucc = (tailEdge i j).castSucc := rfl
    rw [show vectorHistoryFrom G.scheme G.β (1 - G.ρ) (k + 2 - tailDepth i)
      g x (tailDepth i) (tailCoordinates i z) j.succ =
      vectorCoordinateUpdate G.scheme G.β (1 - G.ρ) (k + 2 - tailDepth i + j.val)
        (vectorHistoryFrom G.scheme G.β (1 - G.ρ) (k + 2 - tailDepth i)
          g x (tailDepth i) (tailCoordinates i z) j.castSucc) (tailCoordinates i z j) from
        independentHistory_next _ _ _ j]
    rw [he, continuationField_next, ← he', ← ih]
    simp [vectorCoordinateUpdate, vectorStateUpdate, fieldShift, vectorFieldIncrement,
      tailCoordinates, tailEdge, h, h', Nat.add_right_comm i.val]

private theorem tailHistory_potential {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N)
    (z : VectorGaussianSpace N k) (j : Fin (tailDepth i + 1)) :
    vectorTailHistoryPotential G.scheme G.β (1 - G.ρ) g x (tailDepth i) j.val (tailCoordinates i z) =
      G.statePotential g (tailNode i j) (G.continuationField i (tailNode i j) x z) := by
  unfold vectorTailHistoryPotential FinitePinGrid.statePotential
  rw [historyExtended_fin, tailHistory_field]
  simp only [tailDepth, tailNode, Nat.sub_sub]

private theorem sum_tailEdges {R : Type*} [AddCommMonoid R] {k : ℕ} (i : Fin (k + 2))
    (f : Fin (k + 1) → R) :
    (∑ j, if i.val ≤ j.val then f j else 0) = ∑ j : Fin (tailDepth i), f (tailEdge i j) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => tailEdge i j)
  · intro j _
    simp [tailEdge]
  · intro j _ l _ h
    have he := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel he)
  · intro j hj
    have hi : i.val ≤ j.val := by simpa using hj
    refine ⟨⟨j.val - i.val, by unfold tailDepth; omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (Nat.add_sub_of_le hi)
  · intros
    rfl

private theorem tailNode_last {k : ℕ} (i : Fin (k + 2)) :
    tailNode i (Fin.last (tailDepth i)) = Fin.last (k + 1) :=
  Fin.ext (Nat.add_sub_of_le (by omega))

private theorem continuationLogWeight_eq_tail {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N)
    (z : VectorGaussianSpace N k) (σ : Configuration N) :
    G.continuationLogWeight g i x z σ =
      vectorTailPosteriorLogDensity G.scheme G.β (1 - G.ρ) g x
        (tailDepth i) (tailCoordinates i z, σ) := by
  unfold FinitePinGrid.continuationLogWeight vectorTailPosteriorLogDensity
  have hsum (j : Fin (k + 1)) : G.fullMass j.castSucc = G.scheme.m (j.val + 1) := by
    simp [FinitePinGrid.fullMass, show j.val ≠ k + 1 by omega]
  simp only [hsum]
  change (∑ j : Fin (k + 1), if i.val ≤ j.val then
      G.scheme.m (j.val + 1) *
        (G.statePotential g j.succ (G.continuationField i j.succ x z) -
          G.statePotential g j.castSucc (G.continuationField i j.castSucc x z)) else 0) + _ - _ = _
  rw [sum_tailEdges i]
  have hL : k + 2 - tailDepth i = i.val + 1 := by unfold tailDepth; omega
  have hMass (j : Fin (tailDepth i)) : k + 2 - tailDepth i + j.val =
      (tailEdge i j).val + 1 := by rw [hL]; simp [tailEdge]; omega
  have hNext (j : Fin (tailDepth i)) : tailNode i j.succ = (tailEdge i j).succ :=
    Fin.ext (by simp [tailNode, tailEdge]; omega)
  have hPrev (j : Fin (tailDepth i)) : tailNode i j.castSucc = (tailEdge i j).castSucc := rfl
  have hPot (j : Fin (tailDepth i)) :
      vectorTailHistoryPotential G.scheme G.β (1 - G.ρ) g x (tailDepth i)
        (j.val + 1) (tailCoordinates i z) =
        G.statePotential g (tailEdge i j).succ
          (G.continuationField i (tailEdge i j).succ x z) := by
    rw [← hNext]
    exact tailHistory_potential G g i x z j.succ
  have hPot' (j : Fin (tailDepth i)) :
      vectorTailHistoryPotential G.scheme G.β (1 - G.ρ) g x (tailDepth i)
        j.val (tailCoordinates i z) =
        G.statePotential g (tailEdge i j).castSucc
          (G.continuationField i (tailEdge i j).castSucc x z) := by
    rw [← hPrev]
    exact tailHistory_potential G g i x z j.castSucc
  have ht := tailHistory_potential G g i x z (Fin.last (tailDepth i))
  simp only [Fin.val_last, tailNode_last] at ht
  rw [tailHistory_field, tailNode_last, ht]
  simp only [hMass, hPot, hPot']
  ring

private theorem map_finGaussian {N k : ℕ} (i : Fin (k + 2)) :
    (Measure.pi (fun _ : Fin (k + 2) => fieldGaussian N)).map
      (fun z (j : Fin (tailDepth i)) => z (tailEdge i j).succ) =
        Measure.pi (fun _ : Fin (tailDepth i) => fieldGaussian N) := by
  have hI : Function.Injective (fun j : Fin (tailDepth i) => (tailEdge i j).succ) := by
    intro j l h
    have he : i.val + j.val + 1 = i.val + l.val + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have h := iIndepFun_pi (μ := fun _ : Fin (k + 2) => fieldGaussian N)
    (X := fun _ => id) (fun _ => aemeasurable_id)
  exact ((h.precomp hI).hasLaw_pi
    (fun j => (measurePreserving_eval (fun _ : Fin (k + 2) => fieldGaussian N)
      (tailEdge i j).succ).hasLaw)).map_eq

private theorem map_tailCoordinates {N k : ℕ} (i : Fin (k + 2)) :
    (SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)).map
      (tailCoordinates (N := N) i) = Measure.pi (fun _ : Fin (tailDepth i) => fieldGaussian N) := by
  let f : (Fin (k + 2) → Field N) → (Fin (tailDepth i) → Field N) :=
    fun z j => z (tailEdge i j).succ
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  let e := vectorEuclideanCoordinates N k
  have he := measurable_vectorEuclideanCoordinates N k
  change (SYK.standardGaussianMeasureOnEuclidean _).map (f ∘ (Prod.snd ∘ e)) = _
  rw [← Measure.map_map hf (measurable_snd.comp he),
    ← Measure.map_map measurable_snd he, vectorEuclideanCoordinates_map,
    vectorGaussianCoordinateLaw, Measure.map_snd_prod, measure_univ, one_smul]
  exact map_finGaussian i

private theorem map_continuationLaw_tail {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) :
    (G.continuationLaw g i x).map (Prod.map (tailCoordinates i) id) =
      vectorTailGaussianPosterior G.scheme G.β (1 - G.ρ) g x (tailDepth i) := by
  let φ := Prod.map (tailCoordinates (N := N) i) (id : Configuration N → Configuration N)
  have hφ : Measurable φ := (measurable_tailCoordinates i).prodMap measurable_id
  have hi : tailDepth i ≤ k + 2 := by unfold tailDepth; omega
  rw [vectorTailGaussianPosterior_eq_exp_density _ _ _ _ _ _ hi, FinitePinGrid.continuationLaw]
  change (((SYK.standardGaussianMeasureOnEuclidean _).prod Measure.count).withDensity
      (fun z => ENNReal.ofReal (Real.exp (G.continuationLogWeight g i x z.1 z.2)))).map φ = _
  simp only [continuationLogWeight_eq_tail]
  change (((SYK.standardGaussianMeasureOnEuclidean _).prod Measure.count).withDensity
    (fun z => ENNReal.ofReal (Real.exp (vectorTailPosteriorLogDensity G.scheme G.β
      (1 - G.ρ) g x (tailDepth i) (φ z))))).map φ = _
  rw [map_withDensity_pullback _ _ hφ _
    (measurable_vectorTailPosteriorLogDensity G.scheme G.β (1 - G.ρ) g x
      (tailDepth i)).exp.ennreal_ofReal]
  rw [← Measure.map_prod_map _ _ (measurable_tailCoordinates i) measurable_id,
    map_tailCoordinates, Measure.map_id]
  rfl

private theorem continuationLaw_isProbability {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) :
    IsProbabilityMeasure (G.continuationLaw g i x) := by
  constructor
  have he := congrArg (fun P : Measure ((Fin (tailDepth i) → Field N) × Configuration N) =>
    P univ) (map_continuationLaw_tail G g i x)
  rw [Measure.map_apply ((measurable_tailCoordinates i).prodMap
    (measurable_id : Measurable (id : Configuration N → Configuration N)))
      MeasurableSet.univ, preimage_univ] at he
  exact he.trans measure_univ

private theorem gradient_statePotential_eq_integral {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) :
    gradient (G.statePotential g i) x = ∫ w, pinSpinVector w.2 ∂G.continuationLaw g i x := by
  have hi : tailDepth i ≤ k + 2 := by unfold tailDepth; omega
  have hm : Measurable (fun z : (Fin (tailDepth i) → Field N) × Configuration N =>
      pinSpinVector z.2) := (measurable_of_finite pinSpinVector).comp measurable_snd
  have hh := integral_map (μ := G.continuationLaw g i x)
    ((measurable_tailCoordinates i).prodMap
      (measurable_id : Measurable (id : Configuration N → Configuration N))).aemeasurable
    hm.aestronglyMeasurable
  rw [map_continuationLaw_tail, vectorTailGaussianPosterior_eq_exp_density _ _ _ _ _ _ hi,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_vectorTailPosteriorLogDensity G.scheme G.β (1 - G.ρ) g x
        (tailDepth i)).exp.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
  change _ = (∫ w, pinSpinVector w.2 ∂G.continuationLaw g i x) at hh
  rw [← hh]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact (vectorMagnetization_eq_gradient G.scheme G.β (1 - G.ρ) g (tailDepth i) x).symm.trans
    (integral_vectorTailPosterior_exp_spinVector G.scheme G.β (1 - G.ρ) g x (tailDepth i) hi).symm

private theorem finite_summationByParts {k : ℕ} (u m : Fin (k + 2) → ℝ) :
    (∑ j : Fin (k + 1), m j.castSucc * (u j.succ - u j.castSucc)) =
      m (Fin.last (k + 1)) * u (Fin.last (k + 1)) -
        (m 0 * u 0 + ∑ j : Fin (k + 1), (m j.succ - m j.castSucc) * u j.succ) := by
  have he : m 0 * u 0 + (∑ j : Fin (k + 1), m j.succ * u j.succ) =
      (∑ j : Fin (k + 1), m j.castSucc * u j.castSucc) + m (Fin.last (k + 1)) * u (Fin.last (k + 1)) :=
    (Fin.sum_univ_succ (fun j => m j * u j)).symm.trans (Fin.sum_univ_castSucc (fun j => m j * u j))
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  linarith

private theorem continuationLogWeight_eq_sub {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N)
    (z : VectorGaussianSpace N k) (σ : Configuration N) :
    G.continuationLogWeight g i x z σ =
      vectorTerminalExponent N G.β (1 - G.ρ) g (G.continuationField i (Fin.last (k + 1)) x z) σ -
      G.fullMass i * G.statePotential g i x -
      ∑ j, if i < j then G.freeMass j *
        G.statePotential g j (G.continuationField i j x z) else 0 := by
  classical
  let u (j : Fin (k + 2)) := G.statePotential g j (G.continuationField i j x z)
  let m (j : Fin (k + 2)) := if i ≤ j then G.fullMass j else 0
  let d (j : Fin (k + 2)) := (if i = j then G.fullMass i else 0) +
    (if i < j then G.freeMass j else 0)
  have hlast : m (Fin.last (k + 1)) = 1 := by
    simp [m, FinitePinGrid.fullMass, Fin.le_last]
  have hzero : m 0 = d 0 := by
    by_cases h : i = 0
    · subst i
      simp [m, d]
    · simp [m, d, h]
  have hnext (j : Fin (k + 1)) : m j.succ - m j.castSucc = d j.succ := by
    have hfree : G.freeMass j.succ = G.fullMass j.succ - G.fullMass j.castSucc := by
      simp [FinitePinGrid.freeMass, FinitePinGrid.fullMass, show j.val ≠ k + 1 by omega]
    rcases lt_trichotomy i j.succ with hij | hij | hij
    · have hle : i ≤ j.castSucc := by
        simp only [Fin.lt_def, Fin.val_succ] at hij
        exact Fin.le_def.mpr (by simpa only [Fin.val_castSucc] using (show i.val ≤ j.val by omega))
      simp [m, d, hij.le, hle, hij.ne, hij, hfree]
    · have hle : ¬ i ≤ j.castSucc := by
        subst i
        exact (Fin.not_le.mpr (Fin.lt_def.mpr (by simp)))
      simp [m, d, hij]
    · have hle : ¬ i ≤ j.castSucc := by
        exact (Fin.not_le.mpr ((Fin.lt_def.mpr (by simp : j.castSucc.val < j.succ.val)).trans hij))
      simp [m, d, hij.not_ge, hle, hij.ne', hij.not_gt]
  have hs : (∑ j : Fin (k + 1), if i ≤ j.castSucc then
      G.fullMass j.castSucc * (u j.succ - u j.castSucc) else 0) =
      u (Fin.last (k + 1)) - ∑ j, d j * u j := by
    calc
      _ = ∑ j : Fin (k + 1), m j.castSucc * (u j.succ - u j.castSucc) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [m, ite_mul, zero_mul]
      _ = _ := by
        rw [finite_summationByParts, hlast, one_mul, hzero,
          Fin.sum_univ_succ (fun j => d j * u j)]
        simp only [hnext]
  have hd : (∑ j, d j * u j) = G.fullMass i * G.statePotential g i x +
      ∑ j, if i < j then G.freeMass j * u j else 0 := by
    simp only [d, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, u, FinitePinGrid.continuationField, sub_self, add_zero]
  unfold FinitePinGrid.continuationLogWeight
  change _ + _ - u (Fin.last (k + 1)) = _
  rw [hs, hd]
  ring

private theorem differentiable_statePotential {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) :
    Differentiable ℝ (G.statePotential g i) :=
  (contDiff_vectorRecursion_field _ _ _ _ _).differentiable (by simp)

private theorem gradient_subtract {N : ℕ} {f h : Field N → ℝ} {x : Field N}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    gradient (fun y => f y - h y) x = gradient f x - gradient h x := by
  simp only [gradient, fderiv_fun_sub hf hh, map_sub]

private theorem gradient_continuationLogWeight {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N)
    (z : VectorGaussianSpace N k) (σ : Configuration N) :
    gradient (fun y => G.continuationLogWeight g i y z σ) x =
      pinSpinVector σ - G.fullMass i • gradient (G.statePotential g i) x -
        ∑ j : Fin (k + 2), if i < j then G.freeMass j •
          gradient (G.statePotential g j) (G.continuationField i j x z) else 0 := by
  classical
  let δ (j : Fin (k + 2)) := G.field 0 j z - G.field 0 i z
  let τ := Fin.last (k + 1)
  let A (j : Fin (k + 2)) (y : Field N) := G.statePotential g j (y + δ j)
  let E (y : Field N) := vectorTerminalExponent N G.β (1 - G.ρ) g (y + δ τ) σ
  let B (j : Fin (k + 2)) (y : Field N) := if i < j then G.freeMass j * A j y else 0
  let C (y : Field N) := G.fullMass i * G.statePotential g i y
  have hA (j : Fin (k + 2)) : Differentiable ℝ (A j) :=
    (differentiable_statePotential G g j).comp (differentiable_id.add_const _)
  have hB (j : Fin (k + 2)) : Differentiable ℝ (B j) := by
    by_cases h : i < j
    · simpa only [B, ite_eq_left h] using (hA j).const_mul (G.freeMass j)
    · simpa only [B, ite_eq_right h] using (differentiable_const (0 : ℝ) (𝕜 := ℝ) (E := Field N))
  have hC : Differentiable ℝ C := (differentiable_statePotential G g i).const_mul _
  have hEs : E = fun y => vectorTerminalExponent N G.β (1 - G.ρ) g (δ τ) σ +
      (innerSL ℝ) (spinVector σ) y := vectorTerminalExponent_eq_affine _ _ _ _ _
  have hE : Differentiable ℝ E := by rw [hEs]; fun_prop
  have hEa : gradient E x = pinSpinVector σ := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hEs, fderiv_const_add, ContinuousLinearMap.fderiv,
      innerSL_apply_apply]
    rfl
  have hAa (j : Fin (k + 2)) : gradient (A j) x =
      gradient (G.statePotential g j) (G.continuationField i j x z) := by
    apply ext_inner_right ℝ
    intro v
    simp only [inner_gradient_left]
    have h := (((differentiable_statePotential G g j) (x + δ j)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (δ j))).fderiv
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, A, δ, FinitePinGrid.continuationField]
      using congrArg (fun L : Field N →L[ℝ] ℝ => L v) h
  have hBa (j : Fin (k + 2)) : gradient (B j) x = if i < j then G.freeMass j •
      gradient (G.statePotential g j) (G.continuationField i j x z) else 0 := by
    by_cases h : i < j
    · simp only [B, ite_eq_left h, gradient_const_mul _ (hA j), hAa]
    · simp [B, h, gradient]
  have he : (fun y => G.continuationLogWeight g i y z σ) =
      fun y => E y - C y - ∑ j, B j y := by
    funext y
    simpa only [E, C, B, A, τ, δ, FinitePinGrid.continuationField] using
      continuationLogWeight_eq_sub G g i y z σ
  rw [he, gradient_subtract (f := fun y => E y - C y) (h := fun y => ∑ j, B j y)
      ((hE.sub hC) x) (Differentiable.fun_sum (fun j _ => hB j) x),
    gradient_subtract (hE x) (hC x), hEa, gradient_finite_sum _ B (fun j _ => hB j)]
  simp only [hBa, C, gradient_const_mul _ (differentiable_statePotential G g i)]

private theorem pinLevel_val {N k : ℕ} (G : FinitePinGrid N k) (j : Fin (k + 2)) :
    (G.level j : ℝ) = G.scheme.q (j.val + 1) := by
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (show G.scheme.q (j.val + 1) ∈ Icc (0 : ℝ) 1 from
      ⟨G.scheme.q_nonneg (by omega), G.scheme.q_le_one (by omega)⟩))

private theorem profileMatches_eq_scheme {D : Trial} {k : ℕ} (G : FinitePinGrid D.N k)
    (h : G.profileMatches D) : D.profile.val = Paper.parisiSchemeMeasure G.scheme := by
  classical
  apply FRSB.eq_of_parisiCDF_ae_eq
  refine Eventually.of_forall fun r => ?_
  change cdf D r = _
  rw [h.2.2.2 r]
  let F (j : Fin (k + 2)) :=
    if (G.level j : ℝ) ≤ r then G.fullMass j - G.scheme.m j.val else 0
  let S (j : Fin (k + 2)) := if j = 0 ∧ 0 ≤ r then G.s else 0
  have hF (j : Fin (k + 2)) :
      (if (G.level j : ℝ) ≤ r then G.freeMass j else 0) = F j - S j := by
    by_cases hz : j = 0
    · subst j
      simp only [pinLevel_val, Fin.val_zero, zero_add, G.rootAtZero, FinitePinGrid.freeMass,
        FinitePinGrid.fullMass, ite_true, F, S, true_and, G.scheme.m_zero, sub_zero]
      split_ifs <;> ring
    · simp [F, S, FinitePinGrid.freeMass, FinitePinGrid.fullMass, hz]
  simp_rw [hF, Finset.sum_sub_distrib]
  have hS : (∑ j, S j) = if 0 ≤ r then G.s else 0 := by
    simp [S, ite_and]
  rw [hS, show (if 0 ≤ r then G.s else 0) +
      ((∑ j, F j) - (if 0 ≤ r then G.s else 0)) = ∑ j, F j by ring]
  have hlast : F (Fin.last (k + 1)) = 0 := by
    simp [F, FinitePinGrid.fullMass, Fin.val_last, G.scheme.m_top]
  rw [Fin.sum_univ_castSucc, hlast, add_zero]
  have hmeas : MeasurableSet {t : Level | (t : ℝ) ≤ r} :=
    isClosed_le continuous_subtype_val continuous_const |>.measurableSet
  change _ = (Paper.parisiSchemeRawMeasure G.scheme {t : Level | (t : ℝ) ≤ r}).toReal
  simp only [Paper.parisiSchemeRawMeasure, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas]
  have hd (j : Fin (k + 1)) :
      {t : Level | (t : ℝ) ≤ r}.indicator 1 (Paper.parisiSchemeAtom G.scheme j) =
        if (G.level j.castSucc : ℝ) ≤ r then (1 : ℝ≥0∞) else 0 := by
    by_cases hq : G.scheme.q (j.val + 1) ≤ r <;>
      simp [Set.indicator, Paper.parisiSchemeAtom, pinLevel_val, hq]
  simp only [hd, mul_ite, mul_one, mul_zero]
  have hm (j : Fin (k + 1)) : G.fullMass j.castSucc = G.scheme.m (j.val + 1) := by
    simp [FinitePinGrid.fullMass, show j.val ≠ k + 1 by omega]
  have hn (j : Fin (k + 1)) : 0 ≤ F j.castSucc := by
    simp only [F, hm]
    split_ifs
    · exact sub_nonneg.mpr (G.scheme.m_mono j.val (by omega))
    · exact le_rfl
  have hE (j : Fin (k + 1)) : (if (G.level j.castSucc : ℝ) ≤ r then
      ENNReal.ofReal (G.scheme.m (j.val + 1) - G.scheme.m j.val) else 0) =
      ENNReal.ofReal (F j.castSucc) := by
    simp only [F, hm]
    split_ifs <;> simp
  simp only [hE, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hn j)]

private def liftCouplings {N : ℕ} (g : Couplings N) : AnisotropicDisorder N :=
  WithLp.toLp 2 (fun e : AnisotropicCouplingIndex N =>
    if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0)

private theorem compress_liftCouplings {N : ℕ} (g : Couplings N) :
    standardSKOffDiagonalCompression (liftCouplings g) = (g, 0) := by
  refine Prod.ext ?_ rfl
  funext e
  change liftCouplings g ⟨e.val, e.property.le⟩ = g e
  simp [liftCouplings, e.property]

private theorem measureTailPotential_eq_scheme {N k : ℕ} (S : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Level) (g : Couplings N × ℝ) :
    vectorMeasureTailPotential (Paper.parisiSchemeMeasure S) β t q g =
      vectorTailRecursion S β t q g (k + 2) := by
  funext x
  rw [vectorMeasureTailPotential_diagonal_shift _ _ _ ht.le]
  have hd := vectorRecursion_diagonal_shift (vectorClampedScheme S q q.property) β t g (k + 2) x
  rw [← vectorTailRecursion_eq_clamped S β t q q.property g le_rfl,
    ← vectorTailRecursion_eq_clamped S β t q q.property (g.1, 0) le_rfl] at hd
  rw [hd]
  congr 1
  have hμ := standardSKOffDiagonalMeasureTailPotential (Paper.parisiSchemeMeasure S)
    β t hβ ht q (liftCouplings g.1) x
  rw [anisotropicMeasureTailPotential_scheme_eq_finite, standardSKOffDiagonalTailRecursion,
    compress_liftCouplings] at hμ
  exact hμ.symm

private theorem measurePotential_eq_scheme {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (g : Couplings N × ℝ) (x : Field N) :
    vectorMeasurePotential (Paper.parisiSchemeMeasure S) β t g x =
      vectorRecursion S β t g (k + 2) x := by
  have h := congrFun (measureTailPotential_eq_scheme S β t hβ ht ⟨0, by norm_num⟩ g) x
  change vectorMeasureTailPotential (Paper.parisiSchemeMeasure S) β t 0 g x =
    vectorTailRecursion S β t (0 : ℝ) g (k + 2) x at h
  rw [vectorMeasureTailPotential_zero _ _ _ ht.le, vectorTailRecursion_zero _ _ _ _ le_rfl] at h
  exact h

private theorem measureGradient_eq_scheme {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (q : Level) (g : Couplings N × ℝ) (x : Field N) :
    vectorMeasureGradient (Paper.parisiSchemeMeasure S) β t q g x =
      vectorFiniteTailGradient S β t q g x := by
  rw [vectorMeasureGradient_eq_gradient _ _ _ ht.le, measureTailPotential_eq_scheme S β t hβ ht,
    vectorFiniteTailGradient]

private theorem pinField_root {N k : ℕ} (G : FinitePinGrid N k) (z : VectorGaussianSpace N k) :
    G.field 0 0 z = 0 := by
  simp only [FinitePinGrid.field, Real.sqrt_zero, zero_smul, add_zero]
  exact congrArg Prod.snd (vectorCoordinateHistory_one G.scheme G.β (1 - G.ρ) G.rootAtZero
    (vectorEuclideanCoordinates N k z))

private theorem pinValue_eq_history {N k : ℕ} (G : FinitePinGrid N k)
    (j : Fin (k + 2)) (z : VectorGaussianSpace N k) :
    G.value 0 j z 0 =
      vectorHistoryPotential G.scheme G.β (1 - G.ρ)
        (vectorCoordinateHistory G.scheme G.β (1 - G.ρ) (vectorEuclideanCoordinates N k z))
        (j.val + 1) := by
  have he : j.val + 1 = j.succ.val := rfl
  rw [FinitePinGrid.value, vectorHistoryPotential, he, historyExtended_fin]
  simp only [FinitePinGrid.field, Real.sqrt_zero, zero_smul, add_zero,
    vectorCoordinateHistory_disorder, Fin.val_succ]
  rw [show k + 2 - (j.val + 1) = k + 1 - j.val by omega]

private theorem rootNormalizer_eq_outerPartition {N k : ℕ} (G : FinitePinGrid N k) :
    G.rootNormalizer 0 = vectorOuterPartition (n := N) G.scheme G.β (1 - G.ρ) G.s := by
  let P := SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)
  let u (g : Couplings N × ℝ) := Real.exp (G.s * vectorRecursion G.scheme G.β (1 - G.ρ) g (k + 2) 0)
  let e (z : VectorGaussianSpace N k) := (vectorEuclideanCoordinates N k z).1
  have hm : Measurable e := (measurable_vectorEuclideanCoordinates _ _).fst
  have hu : Measurable u := (measurable_const.mul
    ((measurable_vectorRecursion G.scheme G.β (1 - G.ρ) (k + 2)).comp
      (measurable_id.prodMk measurable_const))).exp
  have he : P.map e = completionLaw N := by
    change P.map (Prod.fst ∘ vectorEuclideanCoordinates N k) = _
    rw [← Measure.map_map measurable_fst (measurable_vectorEuclideanCoordinates N k)]
    change ((SYK.standardGaussianMeasureOnEuclidean _).map _).map Prod.fst = _
    rw [vectorEuclideanCoordinates_map, vectorGaussianCoordinateLaw, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [FinitePinGrid.rootNormalizer, vectorOuterPartition]
  change (∫ z, _ ∂P) = ∫ g, u g ∂completionLaw N
  rw [← he, integral_map hm.aemeasurable hu.aestronglyMeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [FinitePinGrid.value, pinField_root, add_zero, Fin.val_zero, Nat.sub_zero]
  unfold u e
  rw [vectorRecursion_root_eq_of_zero_first_breakpoint _ _ _ G.rootAtZero]

private theorem markedLaw_eq_vectorEuclideanJointLaw {N k : ℕ} (G : FinitePinGrid N k) :
    G.markedLaw 0 = vectorEuclideanJointLaw (n := N) G.scheme G.β (1 - G.ρ) G.s := by
  unfold FinitePinGrid.markedLaw vectorEuclideanJointLaw
  congr 1
  funext p
  rcases p with ⟨z, σ⟩
  let p : VectorGaussianSpace N k × Configuration N := (z, σ)
  let H := vectorCoordinateHistory G.scheme G.β (1 - G.ρ) (vectorEuclideanCoordinates N k p.1)
  let U := vectorHistoryPotential G.scheme G.β (1 - G.ρ) H
  change _ = vectorNormalizedDensity G.scheme G.β (1 - G.ρ) G.s (H, p.2)
  have hdis (j) : (H j).1 = (H 0).1 :=
    (vectorCoordinateHistory_disorder G.scheme G.β (1 - G.ρ) _ j).trans
      (vectorCoordinateHistory_disorder G.scheme G.β (1 - G.ρ) _ 0).symm
  have hu (j : Fin (k + 2)) : G.value 0 j p.1 0 = U (j.val + 1) :=
    pinValue_eq_history G j p.1
  simp only [vectorNormalizedDensity, vectorFullHistoryDensity]
  rw [vectorProfile_path_density_eq_exp G.scheme G.β (1 - G.ρ) H hdis,
    vectorHistoryTerminalWeight_eq_exp G.scheme G.β (1 - G.ρ) H p.2]
  have hp0 : G.value 0 0 p.1 0 =
      vectorRecursion G.scheme G.β (1 - G.ρ) (H 0).1 (k + 2) 0 := by
    unfold FinitePinGrid.value H
    rw [vectorCoordinateHistory_disorder, vectorRecursion_root_eq_of_zero_first_breakpoint _ _ _ G.rootAtZero]
    simp only [pinField_root, add_zero, Fin.val_zero, Nat.sub_zero]
  have hstep : (∑ j ∈ Finset.range (k + 2), G.scheme.m j * (U (j + 1) - U j)) =
      ∑ j : Fin (k + 1), G.scheme.m (j.val + 1) *
        (G.value 0 j.succ p.1 0 - G.value 0 j.castSucc p.1 0) := by
    rw [Finset.sum_range_succ', G.scheme.m_zero, zero_mul, add_zero]
    simp only [hu, Fin.val_succ, Fin.val_castSucc]
    exact (Fin.sum_univ_eq_sum_range
      (fun j => G.scheme.m (j + 1) * (U (j + 1 + 1) - U (j + 1))) (k + 1)).symm
  have ht : U (k + 2) = G.value 0 (Fin.last (k + 1)) p.1 0 :=
    (hu (Fin.last (k + 1))).symm
  have hE : vectorTerminalExponent N G.β (1 - G.ρ) (H (Fin.last (k + 2))).1
      (H (Fin.last (k + 2))).2 p.2 = G.terminalEnergy 0 p.2 p.1 := by
    unfold FinitePinGrid.terminalEnergy H
    rw [vectorCoordinateHistory_disorder]
    simp [FinitePinGrid.field]
  change _ = vectorInitialStateWeight G.scheme G.β (1 - G.ρ) G.s (H 0) *
    ENNReal.ofReal (Real.exp (∑ j ∈ Finset.range (k + 2), G.scheme.m j * (U (j + 1) - U j))) *
    ENNReal.ofReal (Real.exp (vectorTerminalExponent N G.β (1 - G.ρ)
      (H (Fin.last (k + 2))).1 (H (Fin.last (k + 2))).2 p.2 - U (k + 2)))
  rw [vectorInitialStateWeight, vectorOuterWeight, ← hp0, ← rootNormalizer_eq_outerPartition G,
    hstep, ht, hE, Real.exp_sum]
  have hN : 0 ≤ G.rootNormalizer 0 := by
    rw [rootNormalizer_eq_outerPartition G]
    exact (vectorOuterPartition_pos (n := N) _ _ _ _).le
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hN),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (Real.exp_pos _).le hN)
      (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)))]

end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open scoped BigOperators NNReal InnerProductSpace

private theorem measureState_eq_finiteState {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (r : ℝ≥0) (hr : r ≤ 1)
    (w : VectorDisorderBrownianSample N) :
    vectorMeasureState (Paper.parisiSchemeMeasure S) β t ht.le r w =
      vectorFiniteState S β t ht.le r w := by
  have he := norm_vectorMeasureState_sub_finite_le (Paper.parisiSchemeMeasure S) S β t ht.le
    0 le_rfl (fun q g x => by rw [measureGradient_eq_scheme _ _ _ hβ ht, sub_self, norm_zero]) r hr w
  have hCDF : Paper.parisiCDFDistance (Paper.parisiSchemeMeasure S) (Paper.parisiSchemeMeasure S) = 0 := by
    simp [Paper.parisiCDFDistance]
  rw [hCDF, mul_zero, zero_add, mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

private theorem measureSpinPathLaw_eq_finite {N k : ℕ} (S : RSBScheme k)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) :
    vectorMeasureSpinPathLaw (n := N) (Paper.parisiSchemeMeasure S) β t a ht.le =
      vectorFiniteSpinPathLaw S β t a ht.le := by
  have htilt : vectorMeasureDisorderTilt (n := N) (Paper.parisiSchemeMeasure S) β t a =
      vectorFiniteDisorderTilt S β t a := by
    unfold vectorMeasureDisorderTilt vectorFiniteDisorderTilt vectorMeasureOuterWeight vectorOuterWeight
      vectorMeasureOuterPartition vectorOuterPartition
    simp only [measurePotential_eq_scheme S β t hβ ht]
  have hstate : vectorMeasureJointState (n := N) (Paper.parisiSchemeMeasure S) β t ht.le 1 =
      vectorFiniteJointState S β t ht.le 1 := by
    funext w
    simp only [vectorMeasureJointState, vectorFiniteJointState, measureState_eq_finiteState S β t hβ ht 1 le_rfl]
  simp only [vectorMeasureSpinPathLaw, vectorFiniteSpinPathLaw, htilt, hstate]

private theorem markedLaw_map_physical {D : Trial} {k : ℕ} (G : FinitePinGrid D.N k)
    (hρ : 0 < D.ρ) (h : G.profileMatches D) :
    (G.markedLaw 0).map (fun z => ((vectorEuclideanCoordinates D.N k z.1).1,
      (fun i : Fin (k+2) => G.field 0 i z.1), z.2)) =
    (physicalLaw D).map (fun z => (z.1.1, (fun i : Fin (k+2) =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (G.level i : ℝ).toNNReal z.1), z.2)) := by
  let F (h : FiniteHistory (VectorState D.N) (k + 2) × Configuration D.N) :=
    ((h.1 0).1, (fun i : Fin (k + 2) => (h.1 i.succ).2), h.2)
  have hF : Measurable F := ((measurable_pi_apply 0).comp measurable_fst).fst.prodMk
    ((Measurable.of_eval fun i => ((measurable_pi_apply i.succ).comp measurable_fst).snd).prodMk measurable_snd)
  have hβ := D.positiveBeta.ne'
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hβ' : G.β ≠ 0 := by rwa [h.1]
  have ht' : 1 - G.ρ < 1 := by rwa [h.2.1]
  rw [markedLaw_eq_vectorEuclideanJointLaw G]
  have heq₁ : (fun z : VectorGaussianSpace D.N k × Configuration D.N =>
      ((vectorEuclideanCoordinates D.N k z.1).1, (fun i : Fin (k + 2) => G.field 0 i z.1), z.2)) =
      F ∘ vectorEuclideanJointMap G.scheme G.β (1 - G.ρ) := by
    funext z
    simp only [F, Function.comp_apply, vectorEuclideanJointMap, vectorCoordinateJointMap,
      vectorCoordinateHistory_disorder, FinitePinGrid.field, Real.sqrt_zero, zero_smul, add_zero]
  have hm : Measurable (fun p : Sample D =>
      (vectorFiniteHistory G.scheme G.β (1 - G.ρ) ht'.le (k + 2) p.1, p.2)) :=
    (measurable_vectorFiniteHistory _ _ _ _ _).prodMap measurable_id
  rw [heq₁, ← Measure.map_map hF (measurable_vectorEuclideanJointMap _ _ _),
    vectorEuclideanJointLaw_map, ← vectorFiniteSpinPathLaw_map _ _ _ _ hβ' ht',
    Measure.map_map hF hm]
  simp only [physicalLaw]
  rw [profileMatches_eq_scheme G h, measureSpinPathLaw_eq_finite _ _ _ _ hβ ht,
    ← h.1, ← h.2.2.1]
  have htD : oldTime D = 1 - G.ρ := by rw [h.2.1, oldTime]
  let L (t : {t : ℝ // t ≤ 1}) :=
    (vectorFiniteSpinPathLaw (n := D.N) G.scheme G.β t.val G.s t.property).map
      (fun z => (z.1.1, (fun i : Fin (k + 2) =>
        vectorMeasureState (Paper.parisiSchemeMeasure G.scheme) G.β t.val t.property
          (G.level i : ℝ).toNNReal z.1), z.2))
  have htime : (⟨oldTime D, oldTimeBound D⟩ : {t : ℝ // t ≤ 1}) =
      ⟨1 - G.ρ, ht'.le⟩ := Subtype.ext htD
  change _ = L ⟨oldTime D, oldTimeBound D⟩
  rw [htime]
  dsimp only [L]
  congr 1
  funext z
  simp only [Function.comp_apply, F, vectorFiniteHistory, historySample, vectorFiniteJointState,
    pinLevel_val, Fin.val_succ]
  have hi (i : Fin (k+2)) : (G.scheme.q (i.val + 1)).toNNReal ≤ 1 := by
    simpa using Real.toNNReal_le_toNNReal (G.scheme.q_le_one (by omega : i.val + 1 ≤ k + 2))
  have hstate (i : Fin (k + 2)) := measureState_eq_finiteState G.scheme G.β (1 - G.ρ) hβ' ht'
    (G.scheme.q (i.val + 1)).toNNReal (hi i) z.1
  simp only [hstate]
end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open scoped BigOperators NNReal InnerProductSpace

private def schemeElapsed {k : ℕ} (S : RSBScheme k) (a : Level) (l : ℕ) : ℝ≥0 :=
  (S.q l - (a : ℝ)).toNNReal

private theorem restart_transition_pairing {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (a : Level) (g : Couplings N × ℝ) (x : Field N)
    (i : ℕ) (hi : i ≤ k + 1) (hai : (a : ℝ) ≤ S.q i)
    {F : VectorParameter N → ℝ} (hF : VectorBoundedC3 F)
    (Z : VectorDisorderBrownianSample N → ℝ)
    (hZ : Measurable[vectorBrownianFiltration N (schemeElapsed S a i)] Z)
    (C : ℝ≥0) (hC : ∀ w, ‖Z w‖ ≤ C) :
    let R := vectorRestartJointState (Paper.parisiSchemeMeasure S) β t ht.le a g x
    (∫ w, Z w * F (R (schemeElapsed S a (i + 1)) w) ∂vectorDisorderBrownianMeasure N) =
    ∫ w, Z w * (∫ y, F y ∂vectorProfileKernel S β t i (R (schemeElapsed S a i) w))
      ∂vectorDisorderBrownianMeasure N := by
  let μ := Paper.parisiSchemeMeasure S
  let A := schemeElapsed S a i
  let Q := schemeElapsed S a (i + 1)
  have hA : (A : ℝ) = S.q i - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hai)
  have hQ : (Q : ℝ) = S.q (i + 1) - (a : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (hai.trans (S.q_mono i hi)))
  have hAQ : A ≤ Q := Real.toNNReal_le_toNNReal (sub_le_sub_right (S.q_mono i hi) _)
  have hQH : Q ≤ vectorRestartHorizon a :=
    Real.toNNReal_le_toNNReal (sub_le_sub_right (S.q_le_one (by omega)) _)
  let c := (1 - t) * β ^ 2
  have hc : 0 < c := mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ)
  let R := vectorRestartJointState (n := N) μ β t ht.le a g x
  let U := vectorRestartState (n := N) μ β t ht.le a g x
  let T := vectorRecursionJointResponseData S β t (k + 1 - i) hF
  have hd (r : ℝ≥0) (hr : r ∈ Ioo A Q) (w : VectorDisorderBrownianSample N) :
      vectorAdditiveDrift (vectorRestartDriftData μ β t ht.le a g) (Real.sqrt c) x
        (vectorRestartHorizon a) r w =
        c • (S.m i • gradient (vectorColeHopfStep (c * ((Q : ℝ) - r))
          (S.m i) (vectorRecursion S β t g (k + 1 - i))) (U r w)) := by
    have hl : (A : ℝ) < r := hr.1
    have hu : (r : ℝ) < Q := hr.2
    rw [hA] at hl
    rw [hQ] at hu
    have hphys : (a : ℝ) + (r : ℝ) ∈ Ioo (S.q i) (S.q (i + 1)) :=
      ⟨by linarith, by linarith⟩
    have hvar : (Q : ℝ) - r = S.q (i + 1) - ((a : ℝ) + r) := by rw [hQ]; ring
    have hre : r ≤ vectorRestartHorizon a := hr.2.le.trans hQH
    rw [vectorAdditiveDrift, ite_eq_left hre]
    change vectorMeasureDrift μ β t ht.le ((a : ℝ).toNNReal + r) g (U r w) = _
    unfold vectorMeasureDrift
    rw [NNReal.coe_add, Real.coe_toNNReal _ a.property.1,
      measureGradient_eq_scheme _ _ _ hβ ht, Paper.parisiCDF_scheme_cell _ hi
        ⟨hphys.1.le, hphys.2⟩]
    unfold vectorFiniteTailGradient
    rw [projIcc_of_mem _ ⟨add_nonneg a.property.1 r.coe_nonneg,
        hphys.2.le.trans (S.q_le_one (by omega))⟩,
      vectorTailRecursion_eq_finiteCell S β t _ g i hi ⟨hphys.1.le, hphys.2.le⟩, hvar, smul_smul]
    rfl
  have hvar : (Q : ℝ) - A = S.q (i + 1) - S.q i := by rw [hA, hQ]; ring
  have hh := (vector_jointResponse_endpoint_martingale_past (T.fieldData g).fixedParameter
    (vectorItoCharacteristics_vectorRestartState μ β t ht.le a g x)
    (Real.sq_sqrt hc.le) hc A Q hAQ (fun r hr w => hd r hr w) Z hZ C hC).2
  simp only [vectorJointResponse, hvar] at hh
  let Y (w : VectorDisorderBrownianSample N) :=
    ∫ y, F y ∂vectorProfileKernel S β t i (R A w)
  have he (w : VectorDisorderBrownianSample N) : Y w = vectorStepResponse
      (c * (S.q (i + 1) - S.q i)) (S.m i) (vectorRecursion S β t g (k + 1 - i))
      (fun y => F (g, y)) (U A w) :=
    vectorProfileKernel_jointResponse S β t i hi hF (R A w)
  have hM (u : ℝ≥0) : Measurable (R u) :=
    (adapted_vectorRestartJointState μ β t ht.le a g x u).mono ((vectorBrownianFiltration N).le u) le_rfl
  have hZm : Measurable Z := hZ.mono ((vectorBrownianFiltration N).le A) le_rfl
  have hFm : Measurable F := hF.regularity.continuous.measurable
  have hFn (y : VectorParameter N) : ‖F y‖ ≤ hF.bounds 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hF.jets 0 (by omega) y
  let := vectorProfileKernel_markov (n := N) S β t i
  have hY : Measurable Y :=
    (stronglyMeasurable_kernelObservable (vectorProfileKernel S β t i) F hFm).measurable.comp (hM A)
  have hYn (w : VectorDisorderBrownianSample N) : ‖Y w‖ ≤ hF.bounds 0 := by
    simpa only [Y, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := vectorProfileKernel S β t i (R A w)) (.of_forall hFn)
  have hI₁ : Integrable (fun w => Z w * F (R Q w)) (vectorDisorderBrownianMeasure N) :=
    bounded_real_integrable _ (hZm.mul (hFm.comp (hM Q))) (C * hF.bounds 0) fun w => by
      rw [norm_mul]
      exact mul_le_mul (hC w) (hFn _) (norm_nonneg _) C.coe_nonneg
  have hI₂ : Integrable (fun w => Z w * Y w) (vectorDisorderBrownianMeasure N) :=
    bounded_real_integrable _ (hZm.mul hY) (C * hF.bounds 0) fun w => by
      rw [norm_mul]
      exact mul_le_mul (hC w) (hYn w) (norm_nonneg _) C.coe_nonneg
  change (∫ w, Z w * F (R Q w) ∂vectorDisorderBrownianMeasure N) =
    ∫ w, Z w * Y w ∂vectorDisorderBrownianMeasure N
  apply sub_eq_zero.mp
  rw [← integral_sub hI₁ hI₂]
  simp only [he]
  simpa only [R, U, vectorRestartJointState, c, mul_sub] using hh

private theorem restart_history_law {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (a : Level) (g : Couplings N × ℝ) (x : Field N)
    (L : ℕ) (hL : L ≤ k + 2) (ha : (a : ℝ) = S.q L) :
    (vectorDisorderBrownianMeasure N).map
      (historySample (vectorRestartJointState (Paper.parisiSchemeMeasure S) β t ht.le a g x)
        (fun j => schemeElapsed S a (L + j)) (k + 2 - L)) =
    vectorTailFieldLaw S β t g x (k + 2 - L) := by
  let μ := Paper.parisiSchemeMeasure S
  let R := vectorRestartJointState (n := N) μ β t ht.le a g x
  let s (j : ℕ) := schemeElapsed S a (L + j)
  let K (j : ℕ) := vectorProfileKernel (n := N) S β t (L + j)
  have hSm : ∀ i j, i ≤ j → j ≤ k + 2 - L → s i ≤ s j :=
    fun i j hij hj => Real.toNNReal_le_toNNReal
      (sub_le_sub_right (S.q_mono' _ (by omega) _ (by omega)) _)
  have hR (r : ℝ≥0) : Measurable (R r) :=
    (adapted_vectorRestartJointState μ β t ht.le a g x r).mono ((vectorBrownianFiltration N).le r) le_rfl
  have hstep (j : ℕ) (hj : j < k + 2 - L) (E : Set (VectorDisorderBrownianSample N))
      (hE : MeasurableSet[vectorBrownianFiltration N (s j)] E) :
      ((vectorDisorderBrownianMeasure N).restrict E).map (R (s (j + 1))) =
        K j ∘ₘ (((vectorDisorderBrownianMeasure N).restrict E).map (R (s j))) := by
    let := vectorProfileKernel_markov (n := N) S β t (L + j)
    have hLq : (a : ℝ) ≤ S.q (L + j) := by
      rw [ha]
      exact S.q_mono' _ (by omega) _ (by omega)
    apply restricted_transitionLaw_of_weighted_fourier (vectorBrownianFiltration N (s j))
      (vectorDisorderBrownianMeasure N) ((vectorBrownianFiltration N).le _) _ _
      (hR _) (hR _) (K j) ?_ ?_ E hE
    · intro b Z hZ hZb
      simpa only [s, K, Nat.add_assoc] using
        restart_transition_pairing S β t hβ ht a g x (L + j) (by omega) hLq
        (vectorCosineTestData b) Z hZ 1 (by simpa only [NNReal.coe_one] using hZb)
    · intro b Z hZ hZb
      simpa only [s, K, Nat.add_assoc] using
        restart_transition_pairing S β t hβ ht a g x (L + j) (by omega) hLq
        (vectorSineTestData b) Z hZ 1 (by simpa only [NNReal.coe_one] using hZb)
  have h := historySample_law_of_restricted_up_to (vectorDisorderBrownianMeasure N)
    (vectorBrownianFiltration N) R (adapted_vectorRestartJointState μ β t ht.le a g x) s
    (k + 2 - L) hSm K (fun j => vectorProfileKernel_markov S β t (L + j)) hstep _ le_rfl
  have hinit : (vectorDisorderBrownianMeasure N).map (R (s 0)) = Measure.dirac (g, x) := by
    have hs : s 0 = 0 := by simp [s, schemeElapsed, ha]
    rw [hs, show R 0 = fun _ => (g, x) from funext fun w => by
      simp [R, vectorRestartJointState, vectorRestartState_zero], Measure.map_const]
    simp
  rw [hinit] at h
  simpa only [vectorTailFieldLaw, show k + 2 - (k + 2 - L) = L by omega] using h
end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open scoped BigOperators NNReal InnerProductSpace

private def tailHistoryMap {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) :=
  vectorTailCoordinateJointMap G.scheme G.β (1 - G.ρ) g x (tailDepth i) ∘
    Prod.map (tailCoordinates (N := N) i) (id : Configuration N → Configuration N)

private theorem measurable_tailHistoryMap {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) :
    Measurable (tailHistoryMap G g i x) :=
  (measurable_vectorTailCoordinateJointMap _ _ _ _ _ _).comp
    ((measurable_tailCoordinates i).prodMap measurable_id)

private theorem continuationLaw_map_tailHistory {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) :
    (G.continuationLaw g i x).map (tailHistoryMap G g i x) =
      vectorTailPosteriorLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i) := by
  rw [tailHistoryMap, ← Measure.map_map (measurable_vectorTailCoordinateJointMap _ _ _ _ _ _)
    ((measurable_tailCoordinates i).prodMap measurable_id),
    map_continuationLaw_tail, vectorTailGaussianPosterior_map]

private theorem continuation_integral_spin {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N) (f : Configuration N → ℝ) :
    (∫ z, f z.2 ∂G.continuationLaw g i x) =
      vectorObservableResponse G.scheme G.β (1 - G.ρ) g f (tailDepth i) 0 x := by
  have h := integral_map (μ := G.continuationLaw g i x) (measurable_tailHistoryMap G g i x).aemeasurable
    ((measurable_of_finite f).comp (measurable_snd (α := FiniteHistory (VectorState N) (tailDepth i)))).aestronglyMeasurable
  rw [continuationLaw_map_tailHistory] at h
  change (∫ z, f z.2 ∂vectorTailPosteriorLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i)) =
    (∫ z, f z.2 ∂G.continuationLaw g i x) at h
  rw [integral_vectorTailPosteriorLaw_spin _ _ _ _ _ _
    (show tailDepth i ≤ k + 2 by unfold tailDepth; omega) f, vectorConditionalMean_zero_eq_response] at h
  exact h.symm

private theorem fullMass_eq_depth {N k : ℕ} (G : FinitePinGrid N k) (i : Fin (k + 2)) :
    G.fullMass i = observableDepthMass G.scheme (tailDepth i) := by
  unfold FinitePinGrid.fullMass observableDepthMass tailDepth
  have h : k + 1 - i.val = 0 ↔ i.val = k + 1 := by omega
  simp only [h]
  split_ifs
  · rfl
  · congr 1
    omega

set_option maxHeartbeats 700000 in
private theorem continuation_variance_eq_covariance {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x v : Field N) :
    variance (fun z => inner ℝ v (pinSpinVector z.2)) (G.continuationLaw g i x) =
    vectorObservableCovariance G.scheme G.β (1 - G.ρ) g (fun σ => fieldDot v σ)
      (tailDepth i) 0 x := by
  have := continuationLaw_isProbability G g i x
  let f : Configuration N → ℝ := fieldDot v
  have hp : MemLp (fun z : VectorGaussianSpace N k × Configuration N => f z.2) 2
      (G.continuationLaw g i x) :=
    MemLp.of_bound ((measurable_of_finite f).comp measurable_snd).aestronglyMeasurable
      (Real.sqrt N * ‖v‖) (Eventually.of_forall fun z => by
        exact abs_fieldDot v z.2)
  have he : (fun z : VectorGaussianSpace N k × Configuration N => inner ℝ v (pinSpinVector z.2)) =
      fun z => f z.2 := funext fun z => (fieldDot_eq_inner v z.2).symm
  rw [he]
  rw [variance_eq_sub hp, show (fun z : VectorGaussianSpace N k × Configuration N => f z.2) ^ 2 =
    (fun z => f z.2 ^ 2) from rfl, continuation_integral_spin G g i x (fun σ => f σ ^ 2),
    continuation_integral_spin G g i x f]
  unfold vectorObservableCovariance
  rw [vectorConditionalMean_zero_independent_tilt, vectorConditionalMean_zero_eq_response]

private theorem continuation_hessian_bounds {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x v : Field N) :
    let V := variance (fun z => inner ℝ v (pinSpinVector z.2)) (G.continuationLaw g i x)
    G.fullMass i * V ≤ directionalHessian (G.statePotential g i) x v ∧
      directionalHessian (G.statePotential g i) x v ≤ V := by
  let u := vectorRecursion G.scheme G.β (1 - G.ρ) g (tailDepth i)
  have hd : inner ℝ v (vectorFieldHessian G.scheme G.β (1 - G.ρ) g (tailDepth i) x v) =
      directionalHessian u x v := by
    rw [real_inner_comm, vectorFieldHessian, inner_hessianOperator]
    rfl
  dsimp only
  change _ ≤ directionalHessian u x v ∧ directionalHessian u x v ≤ _
  rw [← hd, continuation_variance_eq_covariance, fullMass_eq_depth]
  exact vectorFieldHessian_covariance_quadratic_bounds _ _ _ _ _ _ _

end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open OverlapPaper (sourceKernelExpectation sourceKernelExpectation_measurable sourceKernelExpectation_abs_le)
open scoped BigOperators NNReal InnerProductSpace ContDiff

private theorem profileKernel_eq_depth {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (l : ℕ) (hl : l ≤ k + 1) :
    vectorProfileKernel (n := N) S β t l = vectorDepthKernel S β t (k + 1 - l) := by
  rw [vectorProfileKernel, ite_eq_left hl, vectorDepthKernel]
  rw [show k + 2 - (k + 1 - l) = l + 1 by omega, show k + 1 - (k + 1 - l) = l by omega]

private theorem integral_tailField_node {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (g : Couplings N × ℝ) (x : Field N) (d : ℕ) (hd : d ≤ k + 2)
    (j : Fin (d + 1)) (F : VectorState N → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : 0 ≤ C) (hFC : ∀ z, |F z| ≤ C) :
    (∫ h, F (h j) ∂vectorTailFieldLaw S β t g x d) =
      sourceKernelExpectation (fun u => vectorDepthKernel S β t (d - j.val + u))
        j.val F (g, x) := by
  let L := k + 2 - d
  let ν : Measure (VectorState N) := Measure.dirac (g, x)
  let K (n : ℕ) := vectorProfileKernel (n := N) S β t (L + n)
  let Q (n : ℕ) := vectorDepthKernel (n := N) S β t (d - j.val + n)
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.dirac (g,x)))
  have hK n := vectorProfileKernel_markov (n := N) S β t (L + n)
  have hObs (h : FiniteHistory (VectorState N) d) : historyObservation d j.val h = h j :=
    congrArg h (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  have he (l : ℕ) (hl : j.val ≤ l) :
      (∫ h, F (historyObservation l j.val h) ∂finiteHistoryLaw ν K l) =
        ∫ h, F (h (Fin.last j.val)) ∂finiteHistoryLaw ν K j.val := by
    induction l, hl using Nat.le_induction with
    | base => simp only [historyObservation_last]
    | succ l hl ih =>
      rw [integral_history_observation_prefix ν K hK l j.val hl F hF C hFC, ih]
  simp only [vectorTailFieldLaw, ← hObs]
  rw [he d (by omega)]
  let A (l : ℕ) := sourceKernelExpectation Q (j.val - l) F
  have hMeas (l : ℕ) (_ : l ≤ j.val) : Measurable (A l) :=
    sourceKernelExpectation_measurable Q F hF _
  have hBound (l : ℕ) (_ : l ≤ j.val) :
      ∀ z, |A l z| ≤ C :=
    sourceKernelExpectation_abs_le Q (fun _ => inferInstance) F hF C hC hFC _
  have hback (l : ℕ) (hl : l < j.val) (z : VectorState N) :
      A l z = ∫ y, A (l + 1) y ∂K l z := by
    have he : j.val - l = (j.val - (l + 1)) + 1 := by omega
    have hk : K l = Q (j.val - (l + 1)) := by
      dsimp only [K, Q, L]
      rw [profileKernel_eq_depth _ _ _ _ (by omega)]
      congr 1
      omega
    simp only [A, he, sourceKernelExpectation, hk]
  have h := integral_history_backward_at_initial_upto ν K hK j.val A hMeas C hBound hback
  simpa only [A, Nat.sub_self, Nat.sub_zero, sourceKernelExpectation, ν, integral_dirac] using h

private theorem integral_tailPosterior_spin_at_node {N k : ℕ} (S : RSBScheme k)
    (β t : ℝ) (g : Couplings N × ℝ) (x : Field N) (d : ℕ) (hd : d ≤ k + 2)
    (j : Fin (d + 1)) (b : Configuration N → ℝ) (C : ℝ) (hC : ∀ σ, |b σ| ≤ C) :
    (∫ p, b p.2 ∂vectorTailPosteriorLaw S β t g x d) =
      ∫ h, vectorBackwardMean S β t b (k + 2 - d + j.val) (h j)
        ∂vectorTailFieldLaw S β t g x d := by
  let L := k + 2 - d
  let K (l : ℕ) := vectorProfileKernel (n := N) S β t (L + l)
  let f (l : ℕ) := vectorBackwardMean (n := N) S β t b (L + l)
  have hf (l : ℕ) : Measurable (f l) := measurable_vectorBackwardMean S β t b (L + l)
  have hb (l : ℕ) (z : VectorState N) : |f l z| ≤ C :=
    abs_vectorBackwardMean_le S β t b C hC (L + l) z
  have ht (l : ℕ) (z : VectorState N) : f l z = ∫ y, f (l + 1) y ∂K l z := by
    simpa only [f, K, Nat.add_assoc] using vectorBackwardMean_kernel S β t b (L + l) z
  have hi : Integrable (fun p : FiniteHistory (VectorState N) d × Configuration N => b p.2)
      (vectorTailPosteriorLaw S β t g x d) :=
    bounded_real_integrable _ ((measurable_of_finite b).comp measurable_snd) C (fun p => hC p.2)
  unfold vectorTailPosteriorLaw
  rw [Measure.integral_compProd hi]
  have hr (h : FiniteHistory (VectorState N) d) :
      (∫ σ, b σ ∂vectorTailTerminalKernel S β t d h) = f d (h (Fin.last d)) := by
    change (∫ σ, b σ ∂terminalLaw (vectorTerminalExponent N β t (h (Fin.last d)).1
      (h (Fin.last d)).2)) = _
    rw [integral_terminalLaw]
    simp only [f, L, show k + 2 - d + d = k + 2 by omega, vectorBackwardMean_terminal]
  simp only [hr]
  have he := integral_history_backward_pairing (Measure.dirac (g, x)) K
    (fun l => vectorProfileKernel_markov S β t (L + l)) f hf C hb ht d j.val
    (by omega) (fun _ => 1) measurable_const 1 (by simp)
  have hObs (h : FiniteHistory (VectorState N) d) : historyObservation d j.val h = h j :=
    congrArg h (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  simpa only [one_mul, hObs, vectorTailFieldLaw, K, f] using he

private theorem inner_gradient_eq_backwardMean {N k : ℕ} (S : RSBScheme k)
    (β t : ℝ) (j : ℕ) (z : VectorState N) (v : Field N) :
    inner ℝ v (gradient (vectorRecursion S β t z.1 (k + 2 - j)) z.2) =
      vectorBackwardMean S β t (fieldDot v) j z := by
  let u := vectorRecursion S β t z.1 (k + 2 - j)
  have hu : ContDiff ℝ 2 u := (contDiff_vectorRecursion_field _ _ _ _ _).of_le (by simp)
  have he := (hasDerivAt_on_affine_line u hu z.2 v 0).unique
    (hasDerivAt_vectorRecursion_field_line S β t z.1 v (k + 2 - j) 0 z.2)
  rw [vectorBackwardMean, vectorConditionalMean_zero_eq_response]
  simpa only [zero_smul, add_zero, inner_gradient_right, starRingEnd_apply, star_trivial] using he

private theorem variance_sub_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (f m s : Ω → ℝ)
    (hf : MemLp f 2 Q) (hm : MemLp m 2 Q) (hs : Integrable s Q)
    (hmean : (∫ z, f z ∂Q) = ∫ z, m z ∂Q)
    (hsecond : (∫ z, f z ^ 2 ∂Q) = ∫ z, s z ∂Q) :
    variance f Q - variance m Q = ∫ z, s z - m z ^ 2 ∂Q := by
  rw [variance_eq_sub hf, variance_eq_sub hm]
  change ((∫ z, f z ^ 2 ∂Q) - (∫ z, f z ∂Q)^2) -
    ((∫ z, m z ^ 2 ∂Q) - (∫ z, m z ∂Q)^2) = _
  rw [hmean, hsecond, sub_sub_sub_cancel_right, integral_sub hs hm.integrable_sq]

set_option maxHeartbeats 1500000 in
private theorem variance_sub_gradient_eq_expectation {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x v : Field N)
    (j : Fin (tailDepth i + 1)) :
    let l := tailNode i j
    let P := G.continuationLaw g i x
    variance (fun w => inner ℝ v (pinSpinVector w.2)) P -
      variance (fun w => inner ℝ v (gradient (G.statePotential g l)
        (G.continuationField i l x w.1))) P =
      sourceKernelExpectation (fun u => vectorDepthKernel G.scheme G.β (1 - G.ρ) (tailDepth l + u))
        j.val (vectorDepthCovariance G.scheme G.β (1 - G.ρ) (fieldDot v) (tailDepth l)) (g, x) := by
  let l := tailNode i j
  let d := tailDepth i
  let a := k + 2 - d + j.val
  let t := 1 - G.ρ
  let h := tailHistoryMap G g i x
  let P := G.continuationLaw g i x
  let Q := vectorTailPosteriorLaw G.scheme G.β t g x d
  let W := vectorTailFieldLaw G.scheme G.β t g x d
  let b := fieldDot v
  let C : ℝ≥0 := ⟨Real.sqrt N * ‖v‖, by positivity⟩
  have hb : ∀ σ, |b σ| ≤ C := abs_fieldDot v
  let M := vectorBackwardMean (n := N) G.scheme G.β t b a
  let M₂ := vectorBackwardMean (n := N) G.scheme G.β t (fun σ => b σ ^ 2) a
  have hm : Measurable M := measurable_vectorBackwardMean _ _ _ _ _
  have hm₂ : Measurable M₂ := measurable_vectorBackwardMean _ _ _ _ _
  let e (p : FiniteHistory (VectorState N) d × Configuration N) := p.1 j
  have he : Measurable e := (measurable_pi_apply _).comp measurable_fst
  have hW : Q.map e = W.map (fun H => H j) := by
    change Q.map ((fun H : FiniteHistory (VectorState N) d => H j) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply j) measurable_fst]
    change (vectorTailPosteriorLaw G.scheme G.β t g x d).fst.map _ = _
    rw [vectorTailPosteriorLaw, Measure.fst_compProd]
  have hφ : MeasurePreserving h P Q := ⟨measurable_tailHistoryMap _ _ _ _, continuationLaw_map_tailHistory _ _ _ _⟩
  have hd : d ≤ k + 2 := by dsimp only [d, tailDepth]; omega
  have ha : k + 2 - a = tailDepth l := by
    dsimp only [a, d, l, tailDepth, tailNode]
    omega
  have hl : d - j.val = tailDepth l := by simp only [d, l, tailDepth, tailNode, Nat.sub_sub]
  have hgrad (w : VectorGaussianSpace N k × Configuration N) :
      inner ℝ v (gradient (G.statePotential g l) (G.continuationField i l x w.1)) =
        M (e (h w)) := by
    have he' : e (h w) = (g, G.continuationField i l x w.1) :=
      Prod.ext (vectorHistoryFrom_disorder _ _ _ _ _ _ _ _ j) (tailHistory_field G g i x w.1 j)
    change _ = vectorBackwardMean G.scheme G.β t b a (e (h w))
    rw [he', ← inner_gradient_eq_backwardMean, ha]
    rfl
  have hSpinMeas : Measurable (fun p : FiniteHistory (VectorState N) d × Configuration N => b p.2) :=
    (measurable_of_finite b).comp measurable_snd
  have hbQ : MemLp (fun p : FiniteHistory (VectorState N) d × Configuration N => b p.2) 2 Q :=
    MemLp.of_bound hSpinMeas.aestronglyMeasurable
      C (Eventually.of_forall fun p => hb p.2)
  have hMQ : MemLp (M ∘ e) 2 Q :=
    MemLp.of_bound (hm.comp he).aestronglyMeasurable C
      (Eventually.of_forall fun p => abs_vectorBackwardMean_le G.scheme G.β t b C hb a (e p))
  have hE (F : VectorState N → ℝ) (hf : Measurable F) :
      (∫ p, F (e p) ∂Q) = ∫ H, F (H j) ∂W := by
    rw [← integral_map he.aemeasurable hf.aestronglyMeasurable, hW,
      integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable]
  have hmean : (∫ p, b p.2 ∂Q) = ∫ p, M (e p) ∂Q :=
    (integral_tailPosterior_spin_at_node G.scheme G.β t g x d hd j b C hb).trans (hE M hm).symm
  have hsecond : (∫ p, (b p.2) ^ 2 ∂Q) = ∫ p, M₂ (e p) ∂Q := by
    refine (integral_tailPosterior_spin_at_node G.scheme G.β t g x d hd j _ ((C : ℝ) ^ 2) ?_).trans
      (hE M₂ hm₂).symm
    intro σ
    simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2
  have hDepth (z : VectorState N) :
      M₂ z - M z ^ 2 = vectorDepthCovariance G.scheme G.β t b (tailDepth l) z := by
    have h0 := vectorBackwardVariance_eq_observableCovariance G.scheme G.β t b a z
    simpa only [vectorBackwardVariance, vectorDepthCovariance, M₂, M, ha] using h0
  have hCov : (∫ p, M₂ (e p) - (M (e p))^2 ∂Q) =
      sourceKernelExpectation (fun u => vectorDepthKernel G.scheme G.β t (tailDepth l + u))
        j.val (vectorDepthCovariance G.scheme G.β t b (tailDepth l)) (g, x) := by
    simp only [hDepth]
    rw [hE _ (measurable_vectorDepthCovariance G.scheme G.β t b (tailDepth l))]
    simpa only [hl] using integral_tailField_node G.scheme G.β t g x d hd j _
      (measurable_vectorDepthCovariance G.scheme G.β t b (tailDepth l)) ((C : ℝ) ^ 2) (sq_nonneg _)
      (vectorDepthCovariance_abs_le G.scheme G.β t b C hb (tailDepth l))
  have h1 : Integrable (fun p => M₂ (e p)) Q :=
    bounded_real_integrable _ (hm₂.comp he) ((C : ℝ) ^ 2) (fun p =>
      abs_vectorBackwardMean_le G.scheme G.β t (fun σ => b σ ^ 2) ((C : ℝ) ^ 2) (fun σ => by
        simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2) a (e p))
  let spin (w : VectorGaussianSpace N k × Configuration N) := inner ℝ v (pinSpinVector w.2)
  let projected (w : VectorGaussianSpace N k × Configuration N) :=
    inner ℝ v (gradient (G.statePotential g l) (G.continuationField i l x w.1))
  let f (w : FiniteHistory (VectorState N) d × Configuration N) := b w.2
  let m := M ∘ e
  let s := M₂ ∘ e
  have hSpin : spin = f ∘ h := by
    funext w
    have hsnd : (h w).2 = w.2 := rfl
    change inner ℝ v (pinSpinVector w.2) = b (h w).2
    rw [hsnd]
    exact (fieldDot_eq_inner v w.2).symm
  have hProjected : projected = m ∘ h := funext hgrad
  let V (F : VectorGaussianSpace N k × Configuration N → ℝ) := variance F P
  have hV : V spin = variance f Q :=
    (congrArg V hSpin).trans (hφ.variance_fun_comp (f := f) hSpinMeas.aemeasurable)
  have hVProjected : V projected = variance m Q :=
    (congrArg V hProjected).trans (hφ.variance_fun_comp (f := m) (hm.comp he).aemeasurable)
  change V spin - V projected = _
  calc
    _ = variance f Q - variance m Q := congrArg₂ (· - ·) hV hVProjected
    _ = ∫ z, s z - m z ^ 2 ∂Q := variance_sub_of_moments Q f m s hbQ hMQ h1 hmean hsecond
    _ = _ := hCov
end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open OverlapPaper (sourceKernelExpectation)
open scoped BigOperators NNReal InnerProductSpace

private theorem freeMass_eq_depth_difference {N k : ℕ} (G : FinitePinGrid N k)
    (j : Fin (k + 2)) (hj : j ≠ 0) :
    G.freeMass j =
      observableDepthMass G.scheme (tailDepth j) - observableDepthMass G.scheme (tailDepth j + 1) := by
  rw [← fullMass_eq_depth G j, observableDepthMass_succ]
  simp only [FinitePinGrid.freeMass, ite_eq_right hj, FinitePinGrid.fullMass]
  congr 2
  unfold tailDepth
  omega

private theorem sum_nodes_by_depth {S : Type*} [AddCommMonoid S] {k : ℕ} (i : Fin (k + 2))
    (f : ℕ → S) :
    (∑ j : Fin (k + 2), if i < j then f (tailDepth j) else 0) =
      ∑ p ∈ Finset.range (tailDepth i), f p := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => tailDepth j)
  · intro j hj
    have hh : i.val < j.val := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_range, tailDepth]
    omega
  · intro j _ l _ h
    unfold tailDepth at h
    exact Fin.ext (by omega)
  · intro p hp
    have hh := Finset.mem_range.mp hp
    let l : Fin (k + 2) := ⟨k + 1 - p, by omega⟩
    have hl : i < l := Fin.lt_def.mpr (by dsimp [l, tailDepth] at *; omega)
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, by
      dsimp [tailDepth, l] at *
      omega⟩
  · intros
    rfl

private theorem continuation_hessian_eq {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x v : Field N) :
    let P := G.continuationLaw g i x
    let spin := fun w : VectorGaussianSpace N k × Configuration N => inner ℝ v (pinSpinVector w.2)
    let projected := fun j (w : VectorGaussianSpace N k × Configuration N) =>
      inner ℝ v (gradient (G.statePotential g j) (G.continuationField i j x w.1))
    directionalHessian (G.statePotential g i) x v = variance spin P -
      ∑ j : Fin (k + 2), if i < j then G.freeMass j * variance (projected j) P else 0 := by
  classical
  let t := 1 - G.ρ
  let b := fieldDot v
  let d := tailDepth i
  let P := G.continuationLaw g i x
  let V := variance (fun w => inner ℝ v (pinSpinVector w.2)) P
  let W (j : Fin (k + 2)) := variance (fun w => inner ℝ v
    (gradient (G.statePotential g j) (G.continuationField i j x w.1))) P
  let α (p : ℕ) := observableDepthMass G.scheme p - observableDepthMass G.scheme (p + 1)
  let f (p : ℕ) := sourceKernelExpectation (fun u => vectorDepthKernel G.scheme G.β t (p + u))
    (d - p) (vectorDepthCovariance G.scheme G.β t b p) (g, x)
  have hf (j : Fin (k + 2)) (hj : i < j) : V - W j = f (tailDepth j) := by
    let l : Fin (d + 1) := ⟨j.val - i.val, by dsimp only [d, tailDepth]; omega⟩
    have hij : i.val ≤ j.val := le_of_lt (Fin.lt_def.mp hj)
    have ht : tailNode i l = j := Fin.ext (Nat.add_sub_of_le hij)
    have hl : l.val = d - tailDepth j := by dsimp only [l, d, tailDepth]; omega
    simpa only [ht, hl, V, W, P, f, t, b] using variance_sub_gradient_eq_expectation G g i x v l
  have hw (j : Fin (k + 2)) (hj : i < j) : G.freeMass j = α (tailDepth j) :=
    freeMass_eq_depth_difference G j (ne_of_gt ((Fin.zero_le i).trans_lt hj))
  have hsum : (∑ j : Fin (k + 2), if i < j then G.freeMass j * (V - W j) else 0) =
      vectorFutureCovarianceKernelSum G.scheme G.β t b d (g, x) := by
    unfold vectorFutureCovarianceKernelSum
    change _ = ∑ p ∈ Finset.range d, α p * f p
    rw [← sum_nodes_by_depth i (fun p => α p * f p)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij, hf, hw]
  have hweights : (∑ j : Fin (k + 2), if i < j then G.freeMass j else 0) =
      1 - G.fullMass i := by
    rw [← show (∑ j : Fin (k + 2), if i < j then α (tailDepth j) else 0) =
        (∑ j : Fin (k + 2), if i < j then G.freeMass j else 0) from by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j <;> simp [hij, hw]]
    rw [sum_nodes_by_depth i α, fullMass_eq_depth]
    change (∑ p ∈ Finset.range d,
      (observableDepthMass G.scheme p - observableDepthMass G.scheme (p + 1))) = _
    rw [Finset.sum_range_sub']
    rfl
  have hH := vectorFieldHessian_future_covariance_sum G.scheme G.β t g d x v
  rw [real_inner_comm, vectorFieldHessian, inner_hessianOperator, ← hsum] at hH
  change directionalHessian (G.statePotential g i) x v =
    observableDepthMass G.scheme d * vectorObservableCovariance G.scheme G.β t g b d 0 x +
       ∑ j : Fin (k + 2), if i < j then G.freeMass j * (V - W j) else 0 at hH
  rw [← fullMass_eq_depth G i, ← continuation_variance_eq_covariance G g i x v] at hH
  have hlin : (∑ j : Fin (k + 2), if i < j then G.freeMass j * (V - W j) else 0) =
      (1 - G.fullMass i) * V - ∑ j : Fin (k + 2), if i < j then G.freeMass j * W j else 0 := by
    rw [← hweights, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [hij, mul_sub]
  rw [hlin] at hH
  change _ = V - ∑ j : Fin (k + 2), if i < j then G.freeMass j * W j else 0
  linarith
end SKUpper

namespace SKUpper
open Set SpinGlass.Targets
open scoped BigOperators NNReal InnerProductSpace

private theorem measure_map_pinRestartField (D : Trial) (g : Couplings D.N × ℝ)
    (a r : Level) (har : a ≤ r) (x : Field D.N) :
    (vectorBrownianMeasure D.N).map (fun w => (g, pinRestartField D g a r x w)) =
      (vectorDisorderBrownianMeasure D.N).map
        (vectorRestartJointState D.profile.val D.β (oldTime D) (oldTimeBound D)
          a g x ((r : ℝ) - (a : ℝ)).toNNReal) := by
  let μ := D.profile.val
  let β := D.β
  let t := oldTime D
  let ht := oldTimeBound D
  let d := vectorMeasureDriftData (n := D.N) μ β t ht
  let σ := Real.sqrt ((1 - t) * β ^ 2)
  let e := (r : ℝ) - (a : ℝ)
  let en := e.toNNReal
  let T := vectorRestartHorizon a
  have he0 : 0 ≤ e := sub_nonneg.mpr har
  have he : (en : ℝ) = e := Real.coe_toNNReal _ he0
  have hrT : e ≤ 1 - (a : ℝ) := sub_le_sub_right r.property.2 _
  have henT : en ≤ T := Real.toNNReal_le_toNNReal hrT
  have hT : T ≤ 1 := by
    have hz : 1 - (a : ℝ) ≤ 1 := by linarith [a.property.1]
    change (1 - (a : ℝ)).toNNReal ≤ 1
    simpa only [Real.toNNReal_one] using Real.toNNReal_le_toNNReal hz
  let F (W : VectorWienerPath D.N) := (g, vectorNoiseRestartStatePath d σ a ((g, x), W) e)
  have hm : Measurable F := measurable_const.prodMk
    ((measurable_uncurry_vectorNoiseRestartStatePath d σ a).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  let Wa (w : VectorBrownianSample D.N) := vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)
  let W0 (w : VectorDisorderBrownianSample D.N) := vectorCanonicalBrownianPath w.2
  have hWa : Measurable Wa := (measurable_vectorFutureBrownianPath _).comp measurable_prodMk_left
  have hW0 : Measurable W0 := measurable_vectorCanonicalBrownianPath.comp measurable_snd
  have h1 : (fun w => (g, pinRestartField D g a r x w)) = F ∘ Wa := by
    funext w
    apply Prod.ext
    · rfl
    · have hc : Real.sqrt (fieldSpeed D.β D.ρ) = σ := by simp [σ, fieldSpeed, β, t, oldTime, mul_comm]
      change pinRestartField D g a r x w = _
      rw [pinRestartField_eq_pinPath, max_eq_right (show (a : ℝ) ≤ r from har), hc]
      have hh := pinPath_shift d σ g a x w e ⟨he0, hrT⟩
      have hr : (a : ℝ) + e = r := by dsimp only [e]; ring
      change pinPath d σ g a x w (r : ℝ) = _
      exact (congrArg (pinPath d σ g a x w) hr).symm.trans hh
  have h2 : vectorRestartJointState μ β t ht a g x en = F ∘ W0 := by
    funext w
    apply Prod.ext
    · rfl
    · have hc := vectorNoiseStatePath_canonical (vectorRestartDriftData μ β t ht a g)
        σ x T hT w en henT
      change vectorRestartState μ β t ht a g x en w = _
      change _ = vectorRestartState μ β t ht a g x en w at hc
      rw [← hc, he]
      exact vectorNoiseStatePath_drift_congr _ _ _ _ _ _ _ _ (fun _ _ _ => rfl)
        e ⟨he0, by rwa [← he, NNReal.coe_le_coe]⟩
  rw [h1, h2, ← Measure.map_map hm hWa, ← Measure.map_map hm hW0]
  change ((vectorBrownianMeasure D.N).map Wa).map F =
    ((vectorDisorderBrownianMeasure D.N).map W0).map F
  have h0 : (vectorDisorderBrownianMeasure D.N).map W0 = vectorWienerMeasure D.N :=
    (hasLaw_vectorCanonicalBrownianPath.comp (hasLaw_vectorBrownian_samples_with_disorder D.N)).map_eq
  rw [map_futurePath g a, h0]

set_option maxHeartbeats 1000000 in
private theorem tailField_map_node {D : Trial} {k : ℕ} (G : FinitePinGrid D.N k)
    (hρ : 0 < D.ρ) (h : G.profileMatches D)
    (g : Couplings D.N × ℝ) (i : Fin (k + 2)) (x : Field D.N)
    (j : Fin (tailDepth i + 1)) :
    (vectorTailFieldLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i)).map (fun H => H j) =
      (vectorBrownianMeasure D.N).map (fun w =>
        (g, pinRestartField D g (G.level i) (G.level (tailNode i j)) x w)) := by
  let a := G.level i
  let r := G.level (tailNode i j)
  let L := i.val + 1
  have hL : L ≤ k + 2 := by dsimp only [L]; omega
  have hA : (a : ℝ) = G.scheme.q L := pinLevel_val G i
  have hR : (r : ℝ) = G.scheme.q (L + j.val) := by
    rw [pinLevel_val]
    congr 1
    simp only [tailNode, L]
    omega
  have haR : a ≤ r := by
    change (a : ℝ) ≤ (r : ℝ)
    rw [hA, hR]
    apply G.scheme.q_mono' _ (by dsimp only [L]; have hj := j.isLt; unfold tailDepth at hj; omega)
    omega
  have hβ : G.β ≠ 0 := by rw [h.1]; exact D.positiveBeta.ne'
  have ht : 1 - G.ρ < 1 := by rw [h.2.1]; linarith
  let R := vectorRestartJointState (n := D.N) (Paper.parisiSchemeMeasure G.scheme)
    G.β (1 - G.ρ) ht.le a g x
  have hDepth : k + 2 - L = tailDepth i := by unfold tailDepth L; omega
  have hLaw := restart_history_law G.scheme G.β (1 - G.ρ) hβ ht a g x L hL hA
  rw [hDepth] at hLaw
  have hH : Measurable (historySample R (fun j => schemeElapsed G.scheme a (L + j)) (tailDepth i)) :=
    Measurable.of_eval fun j =>
      (adapted_vectorRestartJointState _ _ _ _ _ _ _ _).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  rw [← hLaw, Measure.map_map (measurable_pi_apply j) hH]
  change (vectorDisorderBrownianMeasure D.N).map (R (schemeElapsed G.scheme a (L + j.val))) = _
  let u := ((r : ℝ) - (a : ℝ)).toNNReal
  have hu : schemeElapsed G.scheme a (L + j.val) = u := by
    dsimp only [schemeElapsed, u]
    rw [hR]
  rw [hu, measure_map_pinRestartField D g a r haR x]
  have hp := profileMatches_eq_scheme G h
  have htD : oldTime D = 1 - G.ρ := by rw [h.2.1, oldTime]
  have htime : (⟨1 - G.ρ, ht.le⟩ : {t : ℝ // t ≤ 1}) =
      ⟨oldTime D, oldTimeBound D⟩ := Subtype.ext htD.symm
  let V (p : Paper.ParisiMeasure × ℝ × {t : ℝ // t ≤ 1}) :=
    (vectorDisorderBrownianMeasure D.N).map
      (vectorRestartJointState p.1 p.2.1 p.2.2.val p.2.2.property a g x u)
  change V (Paper.parisiSchemeMeasure G.scheme, G.β, ⟨1 - G.ρ, ht.le⟩) =
    V (D.profile.val, D.β, ⟨oldTime D, oldTimeBound D⟩)
  exact congrArg V (Prod.ext hp.symm (Prod.ext h.1 htime))

private theorem tailPosterior_map_state {N k : ℕ} (G : FinitePinGrid N k)
    (g : Couplings N × ℝ) (i : Fin (k + 2)) (x : Field N)
    (j : Fin (tailDepth i + 1)) :
    (G.continuationLaw g i x).map (fun z => (g, G.continuationField i (tailNode i j) x z.1)) =
      (vectorTailFieldLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i)).map (fun h => h j) := by
  let F := fun p : FiniteHistory (VectorState N) (tailDepth i) × Configuration N => p.1 j
  have hF : Measurable F := (measurable_pi_apply j).comp measurable_fst
  have he : (fun z : VectorGaussianSpace N k × Configuration N =>
      (g, G.continuationField i (tailNode i j) x z.1)) = F ∘ tailHistoryMap G g i x := by
    funext w
    exact (Prod.ext (vectorHistoryFrom_disorder _ _ _ _ _ _ _ _ j)
      (tailHistory_field G g i x w.1 j)).symm
  rw [he, ← Measure.map_map hF (measurable_tailHistoryMap _ _ _ _), continuationLaw_map_tailHistory]
  change (vectorTailPosteriorLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i)).map
    ((fun h : FiniteHistory (VectorState N) (tailDepth i) => h j) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply j) measurable_fst]
  change (vectorTailPosteriorLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i)).fst.map _ = _
  rw [vectorTailPosteriorLaw, Measure.fst_compProd]

private theorem continuationField_measurable {N k : ℕ} (G : FinitePinGrid N k)
    (i j : Fin (k + 2)) (x : Field N) :
    Measurable (fun z => G.continuationField i j x z) := by
  have h (l : Fin (k + 2)) : Measurable (G.field 0 l) := by
    change Measurable (fun z => G.field 0 l z)
    simp only [FinitePinGrid.field, Real.sqrt_zero, zero_smul, add_zero]
    exact ((measurable_pi_apply l.succ).comp
      ((measurable_vectorCoordinateHistory _ _ _).comp (measurable_vectorEuclideanCoordinates _ _))).snd
  exact measurable_const.add ((h j).sub (h i))

private theorem continuation_map_transition {D : Trial} {k : ℕ} (G : FinitePinGrid D.N k)
    (hρ : 0 < D.ρ) (h : G.profileMatches D)
    (g : Couplings D.N × ℝ) (i : Fin (k + 2)) (x : Field D.N)
    (j : Fin (k + 2)) (hij : i ≤ j) :
    (G.continuationLaw g i x).map (fun z => G.continuationField i j x z.1) =
      pinRestartTransition D g (G.level i) (G.level j) x := by
  let l : Fin (tailDepth i + 1) := ⟨j.val - i.val, by unfold tailDepth; omega⟩
  have hJ : tailNode i l = j := Fin.ext (Nat.add_sub_of_le hij)
  have hm := (tailPosterior_map_state G g i x l).trans (tailField_map_node G hρ h g i x l)
  rw [hJ] at hm
  have he := congrArg (fun P : Measure (VectorState D.N) => P.map Prod.snd) hm
  have hc : Measurable (fun z : VectorGaussianSpace D.N k × Configuration D.N =>
      (g, G.continuationField i j x z.1)) := measurable_const.prodMk
    ((continuationField_measurable G i j x).comp measurable_fst)
  have hR : Measurable (fun w : VectorBrownianSample D.N =>
      (g, pinRestartField D g (G.level i) (G.level j) x w)) :=
    measurable_const.prodMk (measurable_pinRestartSection D g (G.level i) (G.level j) x)
  rw [Measure.map_map measurable_snd hc, Measure.map_map measurable_snd hR] at he
  exact he

private theorem continuation_map_spin {D : Trial} {k : ℕ} (G : FinitePinGrid D.N k)
    (hρ : 0 < D.ρ) (h : G.profileMatches D)
    (g : Couplings D.N × ℝ) (i : Fin (k + 2)) (x : Field D.N) :
    (G.continuationLaw g i x).map Prod.snd = pinRestartSpin D g (G.level i) x := by
  let d := tailDepth i
  let a := G.level i
  let P := G.continuationLaw g i x
  let Q := vectorTailPosteriorLaw G.scheme G.β (1 - G.ρ) g x d
  let H := vectorTailFieldLaw G.scheme G.β (1 - G.ρ) g x d
  let K := terminalSpinKernel (fun p : VectorState D.N =>
    vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))
  have h1 : G.level (tailNode i (Fin.last d)) = 1 := by
    apply Subtype.ext
    rw [tailNode_last, pinLevel_val]
    exact G.scheme.q_top
  have he := tailField_map_node G hρ h g i x (Fin.last d)
  rw [h1] at he
  have hEnd : H.map (fun H => H (Fin.last d)) = pinEndpointKernel D (g, a, x) :=
    he.trans (independentNoiseKernel_apply _ _ (measurable_pinEndpointMap D) (g, a, x)).symm
  have hmap : P.map Prod.snd = Q.map Prod.snd := by
    change (G.continuationLaw g i x).map Prod.snd =
      (vectorTailPosteriorLaw G.scheme G.β (1 - G.ρ) g x (tailDepth i)).map Prod.snd
    rw [← continuationLaw_map_tailHistory G g i x, Measure.map_map measurable_snd
      (measurable_tailHistoryMap G g i x)]
    rfl
  have htD : 1 - G.ρ = oldTime D := by rw [h.2.1, oldTime]
  rw [hmap, pinRestartSpin_eq_kernel, Kernel.comp_apply, ← hEnd]
  change Q.snd = _
  simp only [Q, vectorTailPosteriorLaw, Measure.snd_compProd]
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), Measure.bind_apply hS K.aemeasurable,
    lintegral_map (K.measurable_coe hS) (measurable_pi_apply (Fin.last d))]
  apply lintegral_congr
  intro y
  simp only [vectorTailTerminalKernel, Kernel.comap_apply]
  change terminalLaw (vectorTerminalExponent D.N G.β (1 - G.ρ) (y (Fin.last d)).1 (y (Fin.last d)).2) S =
    terminalLaw (vectorTerminalExponent D.N D.β (oldTime D) (y (Fin.last d)).1 (y (Fin.last d)).2) S
  rw [h.1, htD]

private theorem markedLimitFiniteTransitions : MarkedLimitFiniteTransitionsStatement := by
  constructor
  · intro N k G g i x hN
    exact ⟨continuationLaw_isProbability G g i x, gradient_statePotential_eq_integral G g i x,
      gradient_continuationLogWeight G g i x, continuation_hessian_eq G g i x,
      continuation_hessian_bounds G g i x⟩
  · intro D k G hN hρ h
    exact ⟨markedLaw_map_physical G hρ h, fun g i x =>
      ⟨continuation_map_spin G hρ h g i x, continuation_map_transition G hρ h g i x⟩⟩

end SKUpper

public theorem SKUpper.markedLimitShiftedStartingState_of_deps :
    SKUpper.FinitePinnedPosteriorStatement → SKUpper.JointSpinVersionStatement →
      SKUpper.MarkedLimitMovingMarkedGridStatement → SKUpper.MarkedLimitShiftedStartingStateStatement := by
  intro _ _ h
  exact ⟨SKUpper.markedLimitFiniteTransitions, SKUpper.shiftedRestart_of_grid h⟩
