module
public import SX.Long.Statements.SpineReadout

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

private theorem cdfBand_measurable_aux (D : SKUpper.Trial) (j : ℕ) :
    MeasurableSet (SKUpper.cdfBand D j) := by
  have hc : Measurable (fun z : SKUpper.Level => SKUpper.cdf D z) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc).inter
    ((measurableSet_lt hc measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hc measurable_const))))

private theorem free_band_le (D : SKUpper.Trial) (j : ℕ) :
    (SKUpper.freeMeasure D).real (SKUpper.cdfBand D j) ≤ 2 * SKUpper.bandValue D.s j := by
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hs0 : 0 < D.s := D.floorRange.1
  have hv : 0 < SKUpper.bandValue D.s j := mul_pos (pow_pos (by norm_num) j) hs0
  have hq : Measurable (SKUpper.freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hb := cdfBand_measurable_aux D j
  have hMap : (volume.restrict (Ioo (0:ℝ) (1 - D.s))).map (SKUpper.freeQuantile D)
      = SKUpper.freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hle : (SKUpper.freeQuantile D ⁻¹' SKUpper.cdfBand D j) ∩ Ioo (0:ℝ) (1 - D.s)
      ⊆ Ioc 0 (2 * SKUpper.bandValue D.s j) := by
    intro w hw
    have hLow := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative
      D.profile.val D.s hs hw.2
    change D.s + w ≤ SKUpper.cdf D (SKUpper.freeQuantile D w) at hLow
    have hHi : SKUpper.cdf D (SKUpper.freeQuantile D w) ≤ 2 * SKUpper.bandValue D.s j := by
      rcases hw.1.2.2 with hh | ⟨hh, heq⟩
      · exact hh.le
      · rw [heq]; exact hh.le
    exact ⟨hw.2.1, by linarith⟩
  rw [measureReal_def, ← hMap, Measure.map_apply hq hb, Measure.restrict_apply (hq hb)]
  calc ((volume : Measure ℝ) (SKUpper.freeQuantile D ⁻¹' SKUpper.cdfBand D j ∩
          Ioo (0:ℝ) (1 - D.s))).toReal
      ≤ (volume (Ioc (0:ℝ) (2 * SKUpper.bandValue D.s j))).toReal :=
        ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          (measure_mono hle)
    _ = 2 * SKUpper.bandValue D.s j := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring

private theorem mass_le (D : SKUpper.Trial) (i : ℕ) (hs0 : 0 < D.s)
    (η : Measure SKUpper.Level) (π : Measure SKSharp.LongList)
    (hearly : π.map Prod.snd ≤ η)
    (hband : η ≤ (SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D i)) :
    π univ ≤ ENNReal.ofReal (2 * SKUpper.bandValue D.s i) ∧
      π univ ≤ ENNReal.ofReal 1 := by
  have := SKUpper.freeMeasure_finite_reserve D
  have hv : 0 < SKUpper.bandValue D.s i := mul_pos (pow_pos (by norm_num) i) hs0
  have hu : π univ = (π.map Prod.snd) univ := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have hchain : π univ ≤ (SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D i) univ := by
    rw [hu]
    exact (hearly univ).trans (hband univ)
  have hres : (SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D i) univ ≤
      ENNReal.ofReal (2 * SKUpper.bandValue D.s i) := by
    rw [Measure.restrict_apply_univ]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)).2
      (free_band_le D i)
  have hres1 : (SKUpper.freeMeasure D).restrict (SKUpper.cdfBand D i) univ ≤
      ENNReal.ofReal 1 := by
    rw [Measure.restrict_apply_univ]
    calc SKUpper.freeMeasure D (SKUpper.cdfBand D i)
        ≤ SKUpper.freeMeasure D univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (1 - D.s) :=
          QuantitativeFollowup.parisiFreeMeasure_univ D.profile.val D.s
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hchain.trans hres, hchain.trans hres1⟩

private theorem good_of_mem (d : SKSharp.Long.Row) (S : Set SKUpper.Level)
    (hS : ∀ q ∈ S, (q ∈ SKUpper.hardNear d.D d.i d.K.far ∧ q ∈ SKUpper.freeSupport d.D ∧
        q ∈ SKUpper.physicalInterior) ∧
      |SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D q) - 1| ≤ d.D.ρ / 4)
    (z : SKSharp.LongList) (h1 : z.1 ∈ S) (h2 : z.2 ∈ S) (hle : z.2 ≤ z.1)
    (hvar : ((SKUpper.varianceMap d.D z.1 : SKUpper.Level) : ℝ) -
      ((SKUpper.varianceMap d.D z.2 : SKUpper.Level) : ℝ) ≤ d.H) :
    SKSharp.Long.Spine.Good d z := by
  obtain ⟨⟨hn1, hf1, hp1⟩, hm1⟩ := hS z.1 h1
  obtain ⟨⟨hn2, hf2, hp2⟩, hm2⟩ := hS z.2 h2
  refine ⟨?_, hle, hvar, ?_⟩
  · have hts : List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1] = [z.2, z.1] := by simp
    show List.Pairwise (· ≤ ·) (List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1]) ∧
      ∀ p ∈ List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1],
        p ∈ Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport d.D
    rw [hts]
    refine ⟨by simp [hle], ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨Subtype.coe_lt_coe.mp hp2.1, Subtype.coe_lt_coe.mp hp2.2⟩, hf2⟩
    · exact ⟨⟨Subtype.coe_lt_coe.mp hp1.1, Subtype.coe_lt_coe.mp hp1.2⟩, hf1⟩
  · intro p hp
    rcases hp with rfl | rfl
    · exact ⟨hn1, hm1⟩
    · exact ⟨hn2, hm2⟩

private theorem diag_good_ae (d : SKSharp.Long.Row) (S : Set SKUpper.Level)
    (hS : ∀ q ∈ S, (q ∈ SKUpper.hardNear d.D d.i d.K.far ∧ q ∈ SKUpper.freeSupport d.D ∧
        q ∈ SKUpper.physicalInterior) ∧
      |SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D q) - 1| ≤ d.D.ρ / 4)
    (hHpos : 0 < d.H) (hηS : ∀ᵐ q ∂d.η, q ∈ S)
    (hear : d.π.map Prod.snd ≤ d.η) :
    ∀ᵐ z ∂(d.π.map SKSharp.Long.diag), SKSharp.Long.Spine.Good d z := by
  have hdiagM : Measurable SKSharp.Long.diag := measurable_snd.prodMk measurable_snd
  obtain ⟨T, hTm, hSsub, hT0⟩ : ∃ T : Set SKUpper.Level,
      MeasurableSet T ∧ Sᶜ ⊆ T ∧ d.η T = 0 :=
    ⟨toMeasurable d.η Sᶜ, measurableSet_toMeasurable _ _, subset_toMeasurable _ _,
      by rw [measure_toMeasurable]; exact ae_iff.1 hηS⟩
  have hEm : MeasurableSet {z : SKSharp.LongList | z.1 = z.2 ∧ z.2 ∉ T} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).inter (measurable_snd hTm.compl)
  have hgood_E : ∀ z ∈ {z : SKSharp.LongList | z.1 = z.2 ∧ z.2 ∉ T},
      SKSharp.Long.Spine.Good d z := by
    rintro z ⟨hz12, hzT⟩
    have hS2 : z.2 ∈ S := by
      by_contra hnS
      exact hzT (hSsub (show z.2 ∈ Sᶜ from hnS))
    have hS1 : z.1 ∈ S := by rw [hz12]; exact hS2
    have hvar : ((SKUpper.varianceMap d.D z.1 : SKUpper.Level) : ℝ) -
        ((SKUpper.varianceMap d.D z.2 : SKUpper.Level) : ℝ) ≤ d.H := by
      rw [hz12, sub_self]; exact hHpos.le
    exact good_of_mem d S hS z hS1 hS2 (le_of_eq hz12.symm) hvar
  have hpT : d.π {w : SKSharp.LongList | w.2 ∈ T} = 0 := by
    have h1 : (d.π.map Prod.snd) T = d.π {w : SKSharp.LongList | w.2 ∈ T} :=
      Measure.map_apply measurable_snd hTm
    rw [← h1]
    exact le_antisymm ((hear T).trans hT0.le) bot_le
  have hnull : (d.π.map SKSharp.Long.diag)
      {z : SKSharp.LongList | z.1 = z.2 ∧ z.2 ∉ T}ᶜ = 0 := by
    rw [Measure.map_apply hdiagM hEm.compl]
    refine measure_mono_null ?_ hpT
    intro w hw
    show w.2 ∈ T
    by_contra hwT
    exact hw ⟨rfl, hwT⟩
  refine ae_iff.2 (measure_mono_null ?_ hnull)
  intro z hz hzE
  exact hz (hgood_E z hzE)

private theorem real_le_of_ennreal {μ : Measure SKSharp.LongList} {b : ℝ} (hb : 0 ≤ b)
    (h : μ univ ≤ ENNReal.ofReal b) : μ.real univ ≤ b := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hb h

private theorem row_data (d : SKSharp.Long.Row) : SKSharp.Long.Spine.Data d := by

  have hN : 0 < d.D.N := d.D.positiveSize
  have hρ0 : 0 < d.D.ρ := d.ht.1
  have hρ1 : d.D.ρ ≤ 1 / 2 := d.geo.time.2.2
  have hs0 : 0 < d.D.s := d.D.floorRange.1
  have hβ1 : 1 < d.D.β := by rw [d.hDB]; exact d.hβ
  have hscale : SKUpper.logSize d.D.N ≤ d.A ∧ d.A ^ (-(501 / 500 : ℝ)) ≤
      SKUpper.bandValue d.D.s d.i ∧ SKUpper.bandValue d.D.s d.i ≤ 1 :=
    d.geo.scales
  have hlog1 : 1 ≤ SKUpper.logSize d.D.N := by
    unfold SKUpper.logSize
    have h2 : (1:ℝ) ≤ 2 + (d.D.N : ℝ) := by
      have := (Nat.cast_nonneg d.D.N : (0:ℝ) ≤ d.D.N)
      linarith
    linarith [Real.log_nonneg h2]
  have hA1 : 1 ≤ d.A := hlog1.trans hscale.1
  have hApos : 0 < d.A := by linarith
  have hr : 0 < SKSharp.radius d.D.N := SKSharp.radius_pos hN
  have hr2 : SKSharp.radius d.D.N ^ 2 = SKUpper.hardStart d.D.N := rfl
  have hhs : 0 < SKUpper.hardStart d.D.N := by rw [← hr2]; exact pow_pos hr 2
  have hrA : SKSharp.radius d.D.N ^ 2 * d.A = d.D.ρ := by
    rw [hr2, mul_comm]
    exact div_mul_cancel₀ _ hhs.ne'

  have hH_eq : d.H = SKSharp.radius d.D.N * d.A ^ (1 / 250 : ℝ) := rfl
  have hB_eq : d.B = SKSharp.radius d.D.N * d.A ^ (49 / 50 : ℝ) := rfl
  have hHpos : 0 < d.H := by
    rw [hH_eq]; exact mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hHB : d.H ≤ d.B := by
    rw [hH_eq, hB_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)) hr.le
  have hsq : (d.A ^ (1 / 250 : ℝ)) ^ 2 ≤ d.A := by
    have e : (d.A ^ (1 / 250 : ℝ)) ^ 2 = d.A ^ (2 / 250 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]
      norm_num
    rw [e]
    calc d.A ^ (2 / 250 : ℝ) ≤ d.A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
      _ = d.A := Real.rpow_one _
  have hH2 : d.H ^ 2 ≤ d.D.ρ := by
    have e : d.H ^ 2 = SKSharp.radius d.D.N ^ 2 * (d.A ^ (1 / 250 : ℝ)) ^ 2 := by
      rw [hH_eq]; ring
    rw [e, ← hrA]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hH1 : d.H ≤ 1 := by nlinarith
  have hM : 0 < d.M := by
    show 0 < (d.D.N : ℝ) * (d.D.β ^ 2 * d.D.ρ)
    exact mul_pos (Nat.cast_pos.mpr hN) (mul_pos (pow_pos (by linarith) 2) hρ0)
  have hv0 : 0 < SKUpper.bandValue d.D.s d.i :=
    mul_pos (pow_pos (by norm_num) _) hs0
  have hv1 : SKUpper.bandValue d.D.s d.i ≤ 1 := hscale.2.2
  have hrest : d.H / d.M ≤ d.restScale := by
    have h1 : 0 ≤ SKUpper.pressureBudget d.D.N * d.A ^ (-(1 / 100 : ℝ)) := by
      apply mul_nonneg
      · unfold SKUpper.pressureBudget; positivity
      · exact Real.rpow_nonneg hApos.le _
    have h2 : 0 ≤ d.B * d.H * SKUpper.integratedVariance d.D d.η := by
      apply mul_nonneg (mul_nonneg (by linarith) hHpos.le)
      unfold SKUpper.integratedVariance
      exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _
    unfold SKSharp.Long.Row.restScale
    linarith

  obtain ⟨S, Qp, W, Cv, j, -, -, -, -, -, hηS, hSprop, -, hAct⟩ := d.geo.generation
  have hS : ∀ q ∈ S, (q ∈ SKUpper.hardNear d.D d.i d.K.far ∧ q ∈ SKUpper.freeSupport d.D ∧
        q ∈ SKUpper.physicalInterior) ∧
      |SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D q) - 1| ≤ d.D.ρ / 4 :=
    fun q hq => ⟨⟨(hSprop q hq).1.1.1, (hSprop q hq).1.1.2, (hSprop q hq).1.2⟩,
      (hSprop q hq).2.2⟩
  have hear : d.π.map Prod.snd ≤ d.η := hAct.earlier
  have hfin : IsFiniteMeasure d.π := hAct.finite
  have hband : d.η ≤ (SKUpper.freeMeasure d.D).restrict (SKUpper.cdfBand d.D d.i) :=
    d.geo.band
  have hmass := mass_le d.D d.i hs0 d.η d.π hear hband
  have hgood_pi : ∀ᵐ z ∂d.π, SKSharp.Long.Spine.Good d z := by
    filter_upwards [hAct.pair] with z hz
    obtain ⟨h0, h1, h2, -, -, -, h6, -, -, -⟩ := hz
    exact good_of_mem d S hS z h1 h2 h0.le h6
  have hgood_diag := diag_good_ae d S hS hHpos hηS hear

  have hdiagM : Measurable SKSharp.Long.diag := measurable_snd.prodMk measurable_snd
  have hdiag_univ : (d.π.map SKSharp.Long.diag) univ = d.π univ := by
    rw [Measure.map_apply hdiagM MeasurableSet.univ, preimage_univ]
  have hfst_diag : (d.π.map SKSharp.Long.diag).map Prod.fst ≤ (2 : ℝ≥0∞) • d.η := by
    rw [Measure.map_map measurable_fst hdiagM]
    have hcomp : (Prod.fst ∘ SKSharp.Long.diag) =
        (Prod.snd : SKSharp.LongList → SKUpper.Level) := rfl
    rw [hcomp]
    refine hear.trans ?_
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have hsnd_diag : (d.π.map SKSharp.Long.diag).map Prod.snd ≤ d.η := by
    rw [Measure.map_map measurable_snd hdiagM]
    exact hear
  have hF : IsFiniteMeasure d.π ∧ d.π.real univ ≤ 1 ∧
      d.π.real univ ≤ 2 * SKUpper.bandValue d.D.s d.i ∧
      d.π.map Prod.fst ≤ (2 : ℝ≥0∞) • d.η ∧ d.π.map Prod.snd ≤ d.η ∧
      ∀ᵐ z ∂d.π, SKSharp.Long.Spine.Good d z :=
    ⟨hfin, real_le_of_ennreal zero_le_one hmass.2,
      real_le_of_ennreal (by linarith) hmass.1, hAct.later, hear, hgood_pi⟩
  have hT : IsFiniteMeasure (d.π.map SKSharp.Long.diag) ∧
      (d.π.map SKSharp.Long.diag).real univ ≤ 1 ∧
      (d.π.map SKSharp.Long.diag).real univ ≤ 2 * SKUpper.bandValue d.D.s d.i ∧
      (d.π.map SKSharp.Long.diag).map Prod.fst ≤ (2 : ℝ≥0∞) • d.η ∧
      (d.π.map SKSharp.Long.diag).map Prod.snd ≤ d.η ∧
      ∀ᵐ z ∂(d.π.map SKSharp.Long.diag), SKSharp.Long.Spine.Good d z :=
    ⟨inferInstance,
      real_le_of_ennreal zero_le_one (by rw [hdiag_univ]; exact hmass.2),
      real_le_of_ennreal (by linarith) (by rw [hdiag_univ]; exact hmass.1),
      hfst_diag, hsnd_diag, hgood_diag⟩
  refine ⟨⟨hHpos, hHB, hH1, hM, hv0, hv1⟩, hrest, ?_⟩
  intro s
  cases s
  · exact hF
  · exact hT

public theorem SpineLaw : SKSharp.Long.Spine.LawStatement := by
  intro _ d
  exact row_data d

end SKSharp.Long.Proofs
