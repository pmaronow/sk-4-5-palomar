module
public import SKUpper.Statements.I.MassSlideTracesParts

@[expose] public section
noncomputable section
open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

public theorem SKUpper.W.K_I_5_4_bbf0dffa756b.main : MassSlideFeasibleCDFStatement := by
  intro D η y hη
  let μ : Paper.ParisiMeasure := D.profile.val
  let root : Measure Level := ENNReal.ofReal D.s • Measure.dirac zeroOverlap
  let ins : Measure Level := η Set.univ • Measure.dirac y
  let τ : Measure Level := root + ((freeMeasure D - η) + ins)
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  haveI : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (parisiFreeMeasure μ D.s)
    infer_instance
  haveI : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  haveI : IsFiniteMeasure root := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  haveI : IsFiniteMeasure ins := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _)]
    exact ENNReal.mul_lt_top (measure_lt_top η Set.univ) (by simp)
  haveI : IsFiniteMeasure (freeMeasure D - η) := by infer_instance
  have hfreeUniv : (freeMeasure D) Set.univ = ENNReal.ofReal (1 - D.s) := by
    change parisiFreeMeasure μ D.s Set.univ = _
    exact parisiFreeMeasure_univ μ D.s
  have hηUniv : η Set.univ ≤ (freeMeasure D) Set.univ := hη Set.univ
  have hηBound : η Set.univ ≤ ENNReal.ofReal (1 - D.s) := by
    rw [← hfreeUniv]
    exact hηUniv
  have hresUniv : (freeMeasure D - η) Set.univ =
      (freeMeasure D) Set.univ - η Set.univ := by
    rw [Measure.sub_apply MeasurableSet.univ hη]
  have hrootUniv : root Set.univ = ENNReal.ofReal D.s := by
    simp [root]
  have hinsUniv : ins Set.univ = η Set.univ := by
    simp [ins]
  have hτUniv : τ Set.univ = 1 := by
    calc
      τ Set.univ = root Set.univ + ((freeMeasure D - η) Set.univ + ins Set.univ) := by
        simp [τ, Measure.add_apply]
      _ = ENNReal.ofReal D.s +
          ((ENNReal.ofReal (1 - D.s) - η Set.univ) + η Set.univ) := by
        rw [hrootUniv, hresUniv, hfreeUniv, hinsUniv]
      _ = ENNReal.ofReal D.s + ENNReal.ofReal (1 - D.s) := by
        rw [tsub_add_cancel_of_le hηBound]
      _ = 1 := by
        rw [← ENNReal.ofReal_add (by exact D.floorRange.1.le)
          (by linarith [D.floorRange.2])]
        norm_num
  have hτprob : IsProbabilityMeasure τ := isProbabilityMeasure_iff.mpr hτUniv
  let ν : Paper.ParisiMeasure := ⟨τ, hτprob⟩
  have hroot0 : root {zeroOverlap} = ENNReal.ofReal D.s := by
    simp [root]
  have hνfloor : ν ∈ scalarFloor D.s := by
    change ENNReal.ofReal D.s ≤ τ {zeroOverlap}
    rw [show τ {zeroOverlap} = root {zeroOverlap} +
        ((freeMeasure D - η) {zeroOverlap} + ins {zeroOverlap}) by
      simp [τ, Measure.add_apply]]
    rw [hroot0]
    exact le_add_of_nonneg_right (by positivity)
  have hslide : ∀ z ∈ Icc (0 : ℝ) 1,
      Paper.parisiCDF ν z = cdf D z + slideVelocity η y z := by
    intro z hz
    let B : Set Level := {q | (q : ℝ) ≤ z}
    have hB : MeasurableSet B := measurable_subtype_coe measurableSet_Iic
    have hzB : zeroOverlap ∈ B := by simp [B, zeroOverlap, hz.1]
    have hrootB : root B = ENNReal.ofReal D.s := by
      simp [root, hzB]
    have hfreeB : (freeMeasure D) B = ENNReal.ofReal (cdf D z - D.s) := by
      change parisiFreeMeasure μ D.s B = _
      exact parisiFreeMeasure_cdf μ D.s z hs D.profile.property hz
    have hfreeBreal : (freeMeasure D).real B = cdf D z - D.s := by
      rw [Measure.real_def, hfreeB, ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr (scalarFloor_cdf_lower D.profile.property hz.1)
    have hresBreal : (freeMeasure D - η).real B =
        (freeMeasure D).real B - η.real B := by
      rw [Measure.real_def, Measure.sub_apply hB hη,
        ENNReal.toReal_sub_of_le (hη B) (measure_ne_top (freeMeasure D) B)]
      rfl
    have hinsBreal : ins.real B =
        (if (y : ℝ) ≤ z then η.real Set.univ else 0) := by
      by_cases hy : (y : ℝ) ≤ z
      · simp [ins, Measure.real_def, B, hy]
      · simp [ins, Measure.real_def, B, hy]
    have hμmeasure : (μ : Measure Level) B = root B + (freeMeasure D) B := by
      have hh := root_add_parisiFreeMeasure μ D.s hs D.profile.property
      simpa [root, freeMeasure] using congrArg (fun m : Measure Level => m B) hh.symm
    have hμcdf : cdf D z = D.s + (freeMeasure D).real B := by
      change ((μ : Measure Level) B).toReal = _
      rw [hμmeasure, ENNReal.toReal_add (by finiteness) (by finiteness), hrootB,
        ENNReal.toReal_ofReal D.floorRange.1.le]
      rfl
    have hνcdf : Paper.parisiCDF ν z =
        D.s + ((freeMeasure D - η).real B + ins.real B) := by
      change (τ B).toReal = _
      rw [show τ B = root B + ((freeMeasure D - η) B + ins B) by
        simp [τ, Measure.add_apply]]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness), hrootB,
        ENNReal.toReal_ofReal D.floorRange.1.le]
      rfl
    rw [hνcdf, hresBreal, hinsBreal, hfreeBreal, hμcdf]
    dsimp [slideVelocity]
    by_cases hy : (y : ℝ) ≤ z <;> ring

  let path : ℝ → Profile D.s := fun ε =>
    if hε : ε ∈ Icc (0 : ℝ) 1 then
      ⟨Paper.parisiMix μ ν ε,
        parisiMix_mem_scalarFloor D.profile.property hνfloor hε⟩
    else D.profile
  refine ⟨path, ?_, ?_⟩
  · apply Subtype.ext
    simp only [path, dite_eq_left (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1),
      Paper.parisiMix_zero]
    rfl
  · intro ε hε z hz
    have hmix := Paper.parisiCDF_mix μ ν ε z hε
    have hslidez := hslide z hz
    have hpathval : path ε = ⟨Paper.parisiMix μ ν ε,
        parisiMix_mem_scalarFloor D.profile.property hνfloor hε⟩ := by
      apply Subtype.ext
      simp only [path, dite_eq_left hε]
    rw [hpathval]
    change Paper.parisiCDF (Paper.parisiMix μ ν ε) z = _
    rw [hmix, hslidez]
    simp only [cdf]
    ring
