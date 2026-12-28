module
public import SKUpper.Assemblies.II.RestartNativeGridProbability
public import SKUpper.Assemblies.II.RestartRawCellCover
public import SKUpper.Assemblies.II.RestartIntervalPairingContinuity
public import SKUpper.Assemblies.II.RestartNativeTerminalCellTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper StochasticCalculus
open scoped ENNReal NNReal Topology

namespace SKUpper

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

theorem nativeGrid_terminal_pairing_of_local_mixed {n : ℕ}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (a : Level) (p : Couplings n × ℝ) (x : Field n)
    (v : Configuration n → ℝ) (B : ℝ) (hB : ∀ σ, ‖v σ‖ ≤ B) (l : Fin n)
    (s b : Level) (has : a ≤ s) (hsb : s ≤ b)
    {A : Set (VectorDisorderBrownianSample n)} (hA : MeasurableSet[nativeElapsedFiltration n a s] A)
    (f : Level × VectorDisorderBrownianSample n → ℝ) :
    let P := vectorDisorderBrownianMeasure n
    let Q := (elapsedMeasure a b).prod P
    let M (q : Level) := nativeGridSpinPrediction μ j β t ht.le a p x v (max a q)
    let W (q : Level) (w : VectorDisorderBrownianSample n) :=
      disorderVectorBrownian (((q : ℝ) - (a : ℝ)).toNNReal) w l
    Integrable f Q →
    (∀ k < vectorDyadicIndex j + 3, ∀ u r : Level, s ≤ u → u ≤ r → r ≤ b →
      nativeGridLevel μ j k ≤ u → r < nativeGridLevel μ j (k+1) →
      (∫ w in A, (M r w - M u w) * (W r w - W u w) ∂P) =
        ∫ z in Ioc u r ×ˢ A, f z ∂Q) →
    (∫ w in A, M b w * (W b w - W s w) ∂P) =
      ∫ z in Ioc s b ×ˢ A, f z ∂Q := by
  intro P Q M W hf hlocal
  let F := nativeElapsedFiltration n a
  let τ (q : Level) := ((q : ℝ) - (a : ℝ)).toNNReal
  have hAm : MeasurableSet A := F.le s A hA
  have h₀ : nativeGridLevel μ j 0 ≤ s := by rw [nativeGridLevel_zero]; exact s.property.1
  have hN : b ≤ nativeGridLevel μ j (vectorDyadicIndex j+3) := by
    rw [nativeGridLevel_last]; exact b.property.2
  obtain ⟨hM, hM₂⟩ := nativeGridSpinPrediction_martingale μ j β t hβ ht a p x v B hB
  have hW := nativeElapsed_wiener_martingale a l
  have hW₂ (q : Level) : MemLp (W q) 2 P :=
    ((isBrownianReal_disorderVectorBrownian_coordinate l).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval (τ q)).memLp_two
  have hQt (r : Level) : Q ({r} ×ˢ (univ : Set (VectorDisorderBrownianSample n))) = 0 := by
    change ((elapsedMeasure a b).prod P) ({r} ×ˢ univ) = 0
    rw [Measure.prod_prod, native_elapsed_clock_singleton_zero, zero_mul]
  apply stitch_open_grid_pairings P Q hAm (M b) W f hf hQt
    (nativeGridLevel μ j) (nativeGridLevel_mono μ j) (vectorDyadicIndex j+3)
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
        (τ z) (τ r) (elapsed_native_time_mono a (show z < r from hzr).le) l
      rw [native_elapsed_time_sub htz (show z < r from hzr).le] at hz
      simpa only [neg_sub_neg, disorderVectorBrownianIncrement, PiLp.sub_apply, W, τ] using hz.symm
    have hT := tendsto_setIntegral_mul_wiener_increment P A (M b) (fun q w => -W q w)
      (hM₂ b) (fun q => (hW₂ q).neg) (𝓝[<] r) r u huv
    simpa only [neg_sub_neg] using hT
  · intro k hk u r hsu hku hur hrb hkr
    exact (terminal_value_cell_pairing_of_mixed hM hW hM₂ hW₂ hur hrb (F.mono hsu A hA)).trans
      (hlocal k hk u r hsu hur hrb hku hkr)

end SKUpper
