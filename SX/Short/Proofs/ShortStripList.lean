module
public import SX.Short.Statements.Strip

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp UpperFlank BudgetScale

noncomputable section

private theorem vm_strictMono {D : Trial} (hg : VarianceClockGeometry D) :
    StrictMono (varianceMap D) := by
  obtain ⟨-, -, -, -, hSM, -⟩ := hg
  exact hSM

private theorem vm_measurable {D : Trial} (hg : VarianceClockGeometry D) :
    Measurable (varianceMap D) := by
  obtain ⟨-, -, -, ⟨e, he⟩, -⟩ := hg
  have hc : (⇑e) = varianceMap D := funext fun q => he q
  rw [← hc]
  exact e.continuous.measurable

private theorem cdfBand_meas (D : Trial) (i : ℕ) : MeasurableSet (cdfBand D i) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  let y := bandValue D.s i
  exact (MeasurableSet.const (y ≤ 1)).inter ((measurableSet_le measurable_const h).inter
    ((measurableSet_lt h measurable_const).union
      ((MeasurableSet.const (1 < 2 * y)).inter (measurableSet_eq_fun h measurable_const))))

private theorem Icc_sub_cdfBand {D : Trial} {i : ℕ} {p u : Level}
    (hp : p ∈ cdfBand D i) (hu : u ∈ cdfBand D i) : Icc p u ⊆ cdfBand D i := by
  intro q hq
  obtain ⟨hv1, hvp, -⟩ := hp
  obtain ⟨-, -, hu2⟩ := hu
  have hpq : cdf D p ≤ cdf D q :=
    Paper.parisiCDF_monotone D.profile.val (by exact_mod_cast hq.1)
  have hqu : cdf D q ≤ cdf D u :=
    Paper.parisiCDF_monotone D.profile.val (by exact_mod_cast hq.2)
  refine ⟨hv1, hvp.trans hpq, Or.inl ?_⟩
  rcases hu2 with h2 | ⟨h2, h1⟩
  · exact lt_of_le_of_lt hqu h2
  · exact lt_of_le_of_lt (hqu.trans h1.le) h2

private theorem freeReal_eq {D : Trial} {i : ℕ} {p u : Level}
    (hsub : Icc p u ⊆ cdfBand D i) :
    (freeMeasure D).real (Icc p u) = ((freeMeasure D).restrict (cdfBand D i)).real (Icc p u) := by
  rw [measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hsub]

private theorem freeReal_le {D : Trial} {i : ℕ} {U : Finset (ℝ × ℝ)} {K H : ℝ}
    (hg : VarianceClockGeometry D)
    (hCoarse : ∀ t ∉ coarseDiscard U, ∀ a b : ℝ, t ∈ Icc a b →
      (((freeMeasure D).restrict (cdfBand D i)).map
        (BandIntervalAxis.coordinate D .scalar)).real (Icc a b) ≤ K*(b-a+H))
    {p u : Level} (hp : p ∈ cdfBand D i) (hu : u ∈ cdfBand D i) (hpu : p ≤ u)
    (hgood : (varianceMap D p : ℝ) ∉ coarseDiscard U) :
    (freeMeasure D).real (Icc p u) ≤ K*((varianceMap D u : ℝ) - (varianceMap D p : ℝ) + H) := by
  have := freeMeasure_finite_reserve D
  have hSM := vm_strictMono hg
  have hvm := vm_measurable hg
  have hθ : Measurable (BandIntervalAxis.coordinate D .scalar) :=
    measurable_subtype_coe.comp hvm
  rw [freeReal_eq (Icc_sub_cdfBand hp hu)]
  have hsub : Icc p u ⊆ (BandIntervalAxis.coordinate D .scalar) ⁻¹'
      Icc (varianceMap D p : ℝ) (varianceMap D u : ℝ) :=
    fun q hq => ⟨by exact_mod_cast hSM.monotone hq.1, by exact_mod_cast hSM.monotone hq.2⟩
  have h1 := measureReal_mono (μ := (freeMeasure D).restrict (cdfBand D i)) hsub
  have h2 : (((freeMeasure D).restrict (cdfBand D i)).map
      (BandIntervalAxis.coordinate D .scalar)).real
        (Icc (varianceMap D p : ℝ) (varianceMap D u : ℝ)) =
      ((freeMeasure D).restrict (cdfBand D i)).real
        ((BandIntervalAxis.coordinate D .scalar) ⁻¹'
          Icc (varianceMap D p : ℝ) (varianceMap D u : ℝ)) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hθ measurableSet_Icc]
  have h3 := hCoarse _ hgood _ _ ⟨le_rfl, by exact_mod_cast hSM.monotone hpu⟩
  linarith

private theorem rankWidth_le_upperShift {r A : ℝ} (hr : 0 < r) (hA : 16 ≤ A) (i : ℕ) :
    rankWidth r A ≤ upperShift r A i := by
  have hA₁ : (1:ℝ) ≤ A := (by norm_num : (1:ℝ) ≤ 16).trans hA
  unfold rankWidth upperShift
  refine (mul_le_mul_of_nonneg_left ?_ hr.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  exact (Real.rpow_le_rpow_of_exponent_le hA₁ (by unfold upperShiftExponent; norm_num)).trans_eq
    (Real.rpow_natCast A _)

public theorem ShortStripList : SKSharp.ShortStripListStatement := by
  unfold SKSharp.ShortStripListStatement SKSharp.ShortStripProbeStatement
  intro T _ D i U ζ _ χ _ x r A d j m hx hr hA hClock hm hχ v K H μ θ l h δ p u P hv1 hζμ hζd hGood hCoarse
  have := freeMeasure_finite_reserve D
  have hμfin : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((freeMeasure D).restrict (cdfBand D i)))
  have hvpos : 0 < v := mul_pos (pow_pos two_pos i) D.floorRange.1
  have hA₀ : 0 < A := by linarith
  have hA₁ : 1 ≤ A := by linarith
  have hlpos : 0 < l := upperRankShift_pos hr hA₀ m
  have hhpos : 0 < h := upperShift_pos hr hA₀ m
  have hHh : H ≤ h := rankWidth_le_upperShift hr hA m
  have hK : 0 ≤ K :=
    mul_nonneg (Real.rpow_nonneg hA₀.le _) (Real.sqrt_nonneg _)
  have hH : 0 ≤ H := mul_nonneg hr.le (Real.rpow_nonneg hA₀.le _)
  have hfD : 0 ≤ fineDensity A v :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA₀.le _)) (Real.sqrt_nonneg _)
  have hPnn : 0 ≤ P := by
    have : P = upperGrowth A j * (2:ℝ)^m := rfl
    rw [this]
    exact mul_nonneg (by unfold upperGrowth; positivity) (by positivity)
  have hvm := vm_measurable hClock
  have hSM := vm_strictMono hClock
  have hθm : Measurable θ := measurable_subtype_coe.comp hvm
  have hpm : Measurable p := (rankMark_measurable ζ l).comp hx
  have hum : Measurable u := (rankMark_measurable ζ (2*l)).comp hx

  have hX : ∀ᵐ z ∂χ, x z ∈ scheduledRanks ζ r A d j :=
    ae_of_ae_map hx.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ:=ζ) r A d j)).filter_mono (ae_mono hχ))
  have hL : 2*l ≤ 2*upperRankShift r A d :=
    mul_le_mul_of_nonneg_left (upperRankShift_mono hr.le hA₀.le hm) (by norm_num)
  have hR1 : ∀ᵐ z ∂χ, x z + l ∈ Ioo 0 (ζ.real univ) :=
    hX.mono fun _ hz => (goodRanks_shift hz).1 _ ⟨hlpos.le, by linarith only [hlpos, hL]⟩
  have hR2 : ∀ᵐ z ∂χ, x z + 2*l ∈ Ioo 0 (ζ.real univ) :=
    hX.mono fun _ hz => (goodRanks_shift hz).1 _ ⟨by linarith only [hlpos], hL⟩
  have hχ' : χ.map x ≤ volume := hχ.trans Measure.restrict_le_self
  have hζS : ∀ᵐ q ∂ζ, q ∈ cdfBand D i :=
    (ae_restrict_mem (μ := freeMeasure D) (cdfBand_meas D i)).filter_mono (ae_mono hζμ)
  have hpζ : χ.map p ≤ ζ := rankMark_list_marginal hx hχ' hR1
  have hpS : ∀ᵐ z ∂χ, p z ∈ cdfBand D i :=
    rankMark_list_ae (A := cdfBand D i) hx hχ' hR1 hζS
  have huS : ∀ᵐ z ∂χ, u z ∈ cdfBand D i :=
    rankMark_list_ae (A := cdfBand D i) hx hχ' hR2 hζS
  have hgood' : ∀ᵐ z ∂χ, θ (p z) ∉ coarseDiscard U :=
    rankMark_list_ae (A := {q : Level | θ q ∉ coarseDiscard U}) hx hχ' hR1 hGood
  have hS := scheduled_stage_ae (ν := μ) (ζ := ζ) (S := U) (i := m) (d := d) (j := j)
    hx hχ hClock hr hA hvpos hv1 hζd hζμ hGood hCoarse hm

  have hmain : ∀ᵐ z ∂χ, h ≤ δ z ∧ δ z ≤ 8*P*l ∧
      (freeMeasure D).real (Icc (p z) (u z)) / δ z ≤ 2*K := by
    filter_upwards [hS, hpS, huS, hgood'] with z hz hpz huz hgz
    have hz0 := hz 0 ⟨le_rfl, div_nonneg hlpos.le (by norm_num)⟩
    dsimp only at hz0
    obtain ⟨h1, h2, -, h4⟩ := hz0
    have h1' : h ≤ fineDensity A v * ((p z : ℝ) - (rankMark ζ 0 (x z) : ℝ)) := h1
    have h2' : h ≤ (varianceMap D (u z) : ℝ) - (varianceMap D (p z) : ℝ) := h2
    have h4' : (varianceMap D (u z) : ℝ) - (varianceMap D (rankMark ζ 0 (x z)) : ℝ) ≤
        8*(upperGrowth A j*(2:ℝ)^m)*l := h4
    have hqlt : (rankMark ζ 0 (x z) : ℝ) ≤ (p z : ℝ) := by
      by_contra hc
      have hc' : (p z : ℝ) - (rankMark ζ 0 (x z) : ℝ) ≤ 0 := by linarith [not_le.mp hc]
      have : fineDensity A v * ((p z : ℝ) - (rankMark ζ 0 (x z) : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfD hc'
      linarith
    have hvq : (varianceMap D (rankMark ζ 0 (x z)) : ℝ) ≤ (varianceMap D (p z) : ℝ) := by
      exact_mod_cast hSM.monotone (Subtype.coe_le_coe.mp hqlt)
    have hδz : δ z = (varianceMap D (u z) : ℝ) - (varianceMap D (p z) : ℝ) := rfl
    have hδpos : 0 < δ z := lt_of_lt_of_le hhpos h2'
    have hlt' : varianceMap D (p z) < varianceMap D (u z) := by
      have : (varianceMap D (p z) : ℝ) < (varianceMap D (u z) : ℝ) := by linarith
      exact_mod_cast this
    have hpu : p z ≤ u z := (hSM.lt_iff_lt.mp hlt').le
    have hmass := freeReal_le hClock hCoarse hpz huz hpu hgz
    have h8 : δ z ≤ 8*P*l := by
      have : P = upperGrowth A j * (2:ℝ)^m := rfl
      rw [this]
      linarith
    have hfin : (freeMeasure D).real (Icc (p z) (u z)) ≤ K*(δ z + H) := by
      rw [hδz]; exact hmass
    have hHδ : H ≤ δ z := le_trans hHh h2'
    have hKle : K*(δ z + H) ≤ K*(2*δ z) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    refine ⟨h2', h8, ?_⟩
    rw [div_le_iff₀ hδpos]
    nlinarith

  have hδm : Measurable δ := by
    have e1 : Measurable (fun z => (varianceMap D (u z) : ℝ)) :=
      measurable_subtype_coe.comp (hvm.comp hum)
    have e2 : Measurable (fun z => (varianceMap D (p z) : ℝ)) :=
      measurable_subtype_coe.comp (hvm.comp hpm)
    exact e1.sub e2
  have hδinv : Integrable (fun z => (δ z)⁻¹) χ := by
    refine Integrable.of_bound hδm.inv.aestronglyMeasurable h⁻¹ ?_
    filter_upwards [hmain] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hhpos.le.trans hz.1))]
    exact inv_anti₀ hhpos hz.1
  have hdom : χ.map (θ ∘ p) ≤ μ.map θ := by
    calc χ.map (θ ∘ p) = (χ.map p).map θ := (Measure.map_map hθm hpm).symm
      _ ≤ ζ.map θ := Measure.map_mono hpζ hθm
      _ ≤ μ.map θ := Measure.map_mono hζμ hθm
  have hRange : ∀ᵐ z ∂χ, (θ ∘ p) z ∈ (coarseDiscard U)ᶜ ∧ h ≤ δ z ∧
      δ z ≤ 16*upperGrowth A j*(2:ℝ)^m*l := by
    filter_upwards [hmain, hgood'] with z hz hgz
    refine ⟨hgz, hz.1, ?_⟩
    have hg : 0 ≤ upperGrowth A j*(2:ℝ)^m*l := by
      have : 0 ≤ upperGrowth A j := by unfold upperGrowth; positivity
      exact mul_nonneg (mul_nonneg this (by positivity)) hlpos.le
    have hP : P = upperGrowth A j * (2:ℝ)^m := rfl
    rw [hP] at hz
    nlinarith [hz.2.1, hg]
  have hdepth : (stripDepth h (16*upperGrowth A j*(2:ℝ)^m*l) : ℝ) ≤
      5+(m:ℝ)+102*Real.log A+12*Real.log ((j:ℝ)+1) :=
    upper_strip_group_count hr hA₁ j m
  refine ⟨hmain, hδinv, ?_⟩
  intro y
  have hθpm : Measurable (θ ∘ p) := hθm.comp hpm
  have hstrip := strip_reciprocal_bound (χ := χ) (μ := μ.map θ) (p := θ ∘ p) (δ := δ)
    (G := (coarseDiscard U)ᶜ) (K := K) (H := H) (h := h)
    (R := 16*upperGrowth A j*(2:ℝ)^m*l) (y := y)
    hθpm hδm hdom hK hH hhpos hHh (fun t ht a b hab => hCoarse t ht a b hab) hRange
  calc (∫ z in stripAt (θ ∘ p) δ y, (δ z)⁻¹ ∂χ)
      ≤ 3*K*(stripDepth h (16*upperGrowth A j*(2:ℝ)^m*l) : ℝ) := hstrip
    _ ≤ 3*K*(5+(m:ℝ)+102*Real.log A+12*Real.log ((j:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left hdepth (by linarith)

end

end SKSharp.Short.Proofs
