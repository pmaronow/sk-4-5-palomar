module
public import SKUpper.Assemblies.II.RestartNativeSchemeMartingale
public import SKUpper.Assemblies.II.RestartFinitePredictable
public import SKUpper.Assemblies.II.RestartRawCellCover
public import SKUpper.Assemblies.II.RestartIntervalPairingContinuity
public import SKUpper.Assemblies.II.RestartNativeTerminalCellTest
public import SKUpper.Assemblies.II.RestartNativeClockRectangle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1100000

def nativeSchemeLevel {m : ℕ} (s : RSBScheme m) (k : ℕ) : Level :=
  projIcc 0 1 zero_le_one (s.q (min k (m+2)))

theorem coe_nativeSchemeLevel {m : ℕ} (s : RSBScheme m) (k : ℕ) :
    (nativeSchemeLevel s k : ℝ) = s.q (min k (m+2)) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨s.q_nonneg (min_le_right _ _), s.q_le_one (min_le_right _ _)⟩)

theorem nativeSchemeLevel_mono {m : ℕ} (s : RSBScheme m) : Monotone (nativeSchemeLevel s) := by
  intro k l h
  change (nativeSchemeLevel s k : ℝ) ≤ (nativeSchemeLevel s l : ℝ)
  rw [coe_nativeSchemeLevel,coe_nativeSchemeLevel]
  exact s.q_mono' _ (min_le_right _ _) _ (min_le_min_right _ h)

theorem nativeSchemeLevel_zero {m : ℕ} (s : RSBScheme m) : nativeSchemeLevel s 0 = 0 := by
  apply Subtype.ext
  rw [coe_nativeSchemeLevel,Nat.zero_min,s.q_zero]
  rfl

theorem nativeSchemeLevel_last {m : ℕ} (s : RSBScheme m) : nativeSchemeLevel s (m+2) = 1 := by
  apply Subtype.ext
  rw [coe_nativeSchemeLevel,min_self,s.q_top]
  rfl

private theorem finiteNative_wiener_martingale {n : ℕ} (a : Level) (i : Fin n) :
    Martingale (fun (q : Level) w => disorderVectorBrownian (((q : ℝ) - (a : ℝ)).toNNReal) w i)
      (finiteNativeElapsedFiltration n a) (vectorDisorderBrownianMeasure n) :=
  martingale_comp_monotone (martingale_disorderVectorBrownian_coordinate i) _ (finiteNativeElapsed_mono a)

private theorem native_elapsed_clock_singleton_zero (a b t : Level) :
    elapsedMeasure a b {t} = 0 := by
  unfold elapsedMeasure
  rw [Measure.map_apply continuous_projIcc.measurable (measurableSet_singleton _),
    Measure.restrict_apply (continuous_projIcc.measurable (measurableSet_singleton _))]
  apply measure_mono_null _ (measure_singleton (t : ℝ))
  intro r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.2.1, hr.2.2.trans b.property.2⟩
  have ht : projIcc 0 1 zero_le_one r = t := hr.1
  rw [projIcc_of_mem _ h01] at ht
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val ht)

private theorem native_elapsed_time_sub {a s t : Level} (has : a ≤ s) (hst : s ≤ t) :
    ((((t : ℝ) - (a : ℝ)).toNNReal : ℝ≥0) : ℝ) -
      ((((s : ℝ) - (a : ℝ)).toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := by
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr (has.trans hst)),
    Real.coe_toNNReal _ (sub_nonneg.mpr has)]
  ring

theorem nativeScheme_terminal_pairing_of_local_mixed {n m : ℕ}
    (H : RSBScheme m) (β t : ℝ) (ht : t ≤ 1)
    (a : Level) (p : Couplings n × ℝ) (x : Field n)
    (v : Configuration n → ℝ) (B : ℝ) (hB : ∀ σ, ‖v σ‖ ≤ B) (l : Fin n)
    (s b : Level) (has : a ≤ s) (hsb : s ≤ b)
    {A : Set (VectorDisorderBrownianSample n)} (hA : MeasurableSet[finiteNativeElapsedFiltration n a s] A)
    (f : Level × VectorDisorderBrownianSample n → ℝ) :
    let P := vectorDisorderBrownianMeasure n
    let Q := (elapsedMeasure a b).prod P
    let M (q : Level) := nativeRestartSpinPrediction (Paper.parisiSchemeMeasure H) β t ht a p x v (max a q)
    let W (q : Level) (w : VectorDisorderBrownianSample n) :=
      disorderVectorBrownian (((q : ℝ) - (a : ℝ)).toNNReal) w l
    Integrable f Q →
    (∀ k < m + 2, ∀ u r : Level, s ≤ u → u ≤ r → r ≤ b →
      nativeSchemeLevel H k ≤ u → r < nativeSchemeLevel H (k+1) →
      (∫ w in A, (M r w - M u w) * (W r w - W u w) ∂P) =
        ∫ z in Ioc u r ×ˢ A, f z ∂Q) →
    (∫ w in A, M b w * (W b w - W s w) ∂P) =
      ∫ z in Ioc s b ×ˢ A, f z ∂Q := by
  intro P Q M W hf hlocal
  let F := finiteNativeElapsedFiltration n a
  let τ (q : Level) := ((q : ℝ) - (a : ℝ)).toNNReal
  have hAm : MeasurableSet A := F.le s A hA
  have h₀ : nativeSchemeLevel H 0 ≤ s := by rw [nativeSchemeLevel_zero]; exact s.property.1
  have hN : b ≤ nativeSchemeLevel H (m+2) := by
    rw [nativeSchemeLevel_last]; exact b.property.2
  obtain ⟨hM, hM₂⟩ := nativeRestartSpinPrediction_martingale (Paper.parisiSchemeMeasure H) β t ht a p x v B hB
  have hW := finiteNative_wiener_martingale a l
  have hW₂ (q : Level) : MemLp (W q) 2 P :=
    ((isBrownianReal_disorderVectorBrownian_coordinate l).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval (τ q)).memLp_two
  have hQt (r : Level) : Q ({r} ×ˢ (univ : Set (VectorDisorderBrownianSample n))) = 0 := by
    change ((elapsedMeasure a b).prod P) ({r} ×ˢ univ) = 0
    rw [Measure.prod_prod, native_elapsed_clock_singleton_zero, zero_mul]
  apply stitch_open_grid_pairings P Q hAm (M b) W f hf hQt
    (nativeSchemeLevel H) (nativeSchemeLevel_mono H) (m+2)
      hsb h₀ hN (fun r => ((hM₂ b).integrable_mul (hW₂ r)).integrableOn)
  · intro u r hsu hur hrb
    have huv : Tendsto (fun v => ∫ w, ((-W v w) - (-W r w))^2 ∂P) (𝓝[<] r) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := (r : ℝ))).sub
        (continuous_subtype_val.tendsto r)).mono_left (show 𝓝[<] r ≤ 𝓝 r from nhdsWithin_le_nhds)
      simp only [sub_self] at h
      apply h.congr'
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hur),
        eventually_mem_nhdsWithin (s := Iio r) (a := r)] with z huz hzr
      have htz : a ≤ z := has.trans (hsu.trans (show u < z from huz).le)
      have hz := integral_square_disorderVectorBrownianIncrement_coordinate
        (τ z) (τ r) (finiteNativeElapsed_mono a (show z < r from hzr).le) l
      rw [native_elapsed_time_sub htz (show z < r from hzr).le] at hz
      simpa only [neg_sub_neg, disorderVectorBrownianIncrement, PiLp.sub_apply, W, τ] using hz.symm
    have hT := tendsto_setIntegral_mul_wiener_increment P A (M b) (fun q w => -W q w)
      (hM₂ b) (fun q => (hW₂ q).neg) (𝓝[<] r) r u huv
    simpa only [neg_sub_neg] using hT
  · intro k hk u r hsu hku hur hrb hkr
    exact (terminal_value_cell_pairing_of_mixed hM hW hM₂ hW₂ hur hrb (F.mono hsu A hA)).trans
      (hlocal k hk u r hsu hur hrb hku hkr)

def nativeSchemePhysicalMixedScore {n m : ℕ}
    (H : RSBScheme m) (β t : ℝ) (ht : t ≤ 1) (a : Level)
    (p : Couplings n × ℝ) (x : Field n) (selected : Configuration n → Bool)
    (l : Fin n) (z : Level × VectorDisorderBrownianSample n) : ℝ :=
  finiteSchemeRestartPredictableCoefficient H β t (fun _ => p) selected
    (fun q w => vectorRestartState (Paper.parisiSchemeMeasure H) β t ht a p x
      ((q:ℝ)-(a:ℝ)).toNNReal w) z.1 z.2 l

theorem nativeScheme_terminal_pairing_exact {n m : ℕ} (hn : 0 < n)
    (H : RSBScheme m) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (a : Level) (p : Couplings n × ℝ) (x : Field n) (selected : Configuration n → Bool)
    (l : Fin n) (q b : Level) (haq : a ≤ q) (hqb : q ≤ b)
    {A : Set (VectorDisorderBrownianSample n)} (hA : MeasurableSet[finiteNativeElapsedFiltration n a q] A)
    (hfm : Measurable (nativeSchemePhysicalMixedScore H β t ht.le a p x selected l))
    (hfi : Integrable (nativeSchemePhysicalMixedScore H β t ht.le a p x selected l)
      ((elapsedMeasure a b).prod (vectorDisorderBrownianMeasure n))) :
    let P := vectorDisorderBrownianMeasure n
    let M := nativeRestartSpinPrediction (Paper.parisiSchemeMeasure H) β t ht.le a p x
      (fun σ => if selected σ then (1 : ℝ) else 0)
    let W (u : Level) (ω : VectorDisorderBrownianSample n) :=
      disorderVectorBrownian (((u : ℝ) - (a : ℝ)).toNNReal) ω l
    (∫ ω in A, M b ω * (W b ω - W q ω) ∂P) =
      ∫ z in Ioc q b ×ˢ A, nativeSchemePhysicalMixedScore H β t ht.le a p x selected l z
        ∂((elapsedMeasure a b).prod P) := by
  intro P M W
  let f := nativeSchemePhysicalMixedScore H β t ht.le a p x selected l
  let ν := Paper.parisiSchemeMeasure H
  let s := H
  let v := fun σ : Configuration n => if selected σ then (1 : ℝ) else 0
  have hv (σ : Configuration n) : ‖v σ‖ ≤ 1 := by dsimp [v]; split <;> norm_num
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  have h := nativeScheme_terminal_pairing_of_local_mixed H β t ht.le a p x v 1 hv l q b
    haq hqb hA f hfi (fun k hk u r hqu hur hrb hku hkr => ?_)
  · simpa only [max_eq_right (haq.trans hqb)] using h
  · let U := ((u : ℝ) - (a : ℝ)).toNNReal
    let R := ((r : ℝ) - (a : ℝ)).toNNReal
    let htime (q : Level) := ((q : ℝ) - (a : ℝ)).toNNReal
    let Q (v : ℝ≥0) := projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (v : ℝ))
    let Z : VectorDisorderBrownianSample n → ℝ := A.indicator (fun _ => 1)
    have hau := haq.trans hqu
    have har := hau.trans hur
    have hUR : U ≤ R := finiteNativeElapsed_mono a hur
    have hu : (u : ℝ) = (a : ℝ) + (U : ℝ) := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hau)]; ring
    have hr : (r : ℝ) = (a : ℝ) + (R : ℝ) := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr har)]; ring
    have hQ (w : ℝ≥0) (hw : w ≤ R) : (Q w : ℝ) = (a : ℝ) + (w : ℝ) :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one
        ⟨add_nonneg a.property.1 w.coe_nonneg,
          (add_le_add (le_refl (a : ℝ)) (show (w : ℝ) ≤ R from hw)).trans (hr ▸ r.property.2)⟩)
    have hQR : Q R = r := Subtype.ext ((hQ R le_rfl).trans hr.symm)
    have hQU : Q U = u := Subtype.ext ((hQ U hUR).trans hu.symm)
    have htimeQ (w : ℝ≥0) (hw : w ≤ R) : htime (Q w) = w := by
      unfold htime
      rw [hQ w hw, add_sub_cancel_left, Real.toNNReal_coe]
    have hleft : s.q k ≤ (a : ℝ) + (U : ℝ) := by
      rw [← hu]
      have h := (show (nativeSchemeLevel H k : ℝ) ≤ (u : ℝ) from hku)
      rwa [coe_nativeSchemeLevel, min_eq_left hk.le] at h
    have hright : (a : ℝ) + (R : ℝ) < s.q (k+1) := by
      rw [← hr]
      have h := (show (r : ℝ) < (nativeSchemeLevel H (k+1) : ℝ) from hkr)
      rwa [coe_nativeSchemeLevel, min_eq_left (Nat.succ_le_iff.mpr hk)] at h
    have hmA := (finiteNativeElapsedFiltration n a).le q A hA
    have hmZ : Measurable[vectorBrownianFiltration n U] Z :=
      measurable_const.indicator ((finiteNativeElapsedFiltration n a).mono hqu _ hA)
    have hZ (w : VectorDisorderBrownianSample n) : ‖Z w‖ ≤ (1 : ℝ≥0) := by
      by_cases hw : w ∈ A <;> simp [Z, hw]
    have hC := finiteSchemeRestart_cell_event_coordinate_cross_past hn s β t hβ ht a p x k
      (by omega) selected U R hUR hleft hright Z hmZ 1 hZ l
    dsimp only at hC
    rw [show projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (U : ℝ)) = u from hQU,
      show projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (R : ℝ)) = r from hQR] at hC
    have hL :
        (∫ ω in A, (M r ω - M u ω) * (W r ω - W u ω) ∂P) =
          ∫ ω, ((∫ σ, v σ ∂cavityVectorEndpointSpinKernel
              (Paper.parisiSchemeMeasure s) β t ht.le r
              (p, vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le a p x R ω)) -
            ∫ σ, v σ ∂cavityVectorEndpointSpinKernel
              (Paper.parisiSchemeMeasure s) β t ht.le u
              (p, vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le a p x U ω)) *
            (Z ω * disorderVectorBrownianIncrement U R ω l) ∂P := by
      rw [← integral_indicator hmA]
      apply integral_congr_ae
      refine .of_forall fun ω => ?_
      by_cases hw : ω ∈ A <;>
        simp [hw, Z, M, W, nativeRestartSpinPrediction, s, ν, v,
          disorderVectorBrownianIncrement, PiLp.sub_apply, U, R]
    have hR : (∫ ω, (∫ w in Ioc U R, Z ω * f (Q w, ω)
        ∂nonnegativeLebesgueMeasure) ∂P) =
        ∫ z in Ioc u r ×ˢ A, f z ∂((elapsedMeasure a b).prod P) := by
      have hMap := map_native_clock_crop hau hur hrb
      have hmap_int (ω : VectorDisorderBrownianSample n) :
          (∫ w in Ioc U R, f (Q w, ω) ∂nonnegativeLebesgueMeasure) =
            ∫ w in Ioc u r, f (w, ω) ∂elapsedMeasure a b := by
        rw [← hMap]
        exact (integral_map (continuous_projIcc.measurable.comp
          (measurable_const.add NNReal.continuous_coe.measurable)).aemeasurable
          ((hfm.comp measurable_prodMk_right).aestronglyMeasurable)).symm
      simp_rw [integral_const_mul, hmap_int]
      have hI (ω : VectorDisorderBrownianSample n) :
          Z ω * (∫ w in Ioc u r, f (w, ω) ∂elapsedMeasure a b) =
            A.indicator (fun y => ∫ w in Ioc u r, f (w, y) ∂elapsedMeasure a b) ω := by
        by_cases hω : ω ∈ A <;> simp [Z, hω]
      simp_rw [hI, integral_indicator hmA]
      rw [← Measure.prod_restrict]
      exact (integral_prod_symm _ (hfi.mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm
    simp only [max_eq_right hau, max_eq_right har]
    refine hL.trans (hC.trans ?_)
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans hR
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have he : (((Q w : Level) : ℝ) - (a : ℝ)).toNNReal = w := htimeQ w hw.2
    have hc : ((Q w:Level):ℝ) ∈ Ioo (H.q k) (H.q (k+1)) := by
      rw [hQ w hw.2]
      constructor <;> linarith [show (U:ℝ) < w from hw.1, show (w:ℝ) ≤ R from hw.2]
    dsimp only [f,nativeSchemePhysicalMixedScore]
    rw [finiteSchemeRestartPredictableCoefficient_eq_argCell hn H β t hβ ht _ selected _
      k (by omega) (Q w) hc ω l]
    rw [he]

end SKUpper
