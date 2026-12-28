module
public import SKUpper.Statements.IV.ActualCurvatureParts

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace SKUpper

public theorem actualCurvatureRightCurvatureTrace_of_deps :
    ActualCurvatureCurvatureIntervalStatement → ActualCurvatureRightCurvatureTraceStatement := by
  intro hcurv β hβ d hd μ
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have hθ : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  have hA : ContinuousOn (actualScalarCurvatureA d μ) (Icc (0 : ℝ) 1) :=
    FRSB.continuousOn_integral_jetProcess_pow (Real.sqrt d) hθ μ 2 2
  have hB : ContinuousOn (actualScalarCurvatureB d μ) (Icc (0 : ℝ) 1) :=
    FRSB.continuousOn_integral_jetProcess_pow (Real.sqrt d) hθ μ 1 3
  obtain ⟨hint, hinc⟩ := hcurv β hβ d hd μ
  have hphysical (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      actualScalarCurvatureSource d μ t =
        (1 / d) * FRSB.curvatureEvolutionSource (Real.sqrt d) hθ μ μ t := by
    have hD := hint t ht |>.1
    have hC := hint t ht |>.2
    have hactual : actualScalarCurvatureSource d μ t =
        ∫ ω, FRSB.D (Real.sqrt d) μ t ω ^ 2 -
          2 * Paper.parisiCDF μ t * FRSB.C (Real.sqrt d) μ t ω ^ 3
          ∂Paper.canonicalBrownianMeasure := by
      unfold actualScalarCurvatureSource actualScalarCurvatureA actualScalarCurvatureB
      rw [integral_sub hD (hC.const_mul (2 * Paper.parisiCDF μ t)), integral_const_mul]
    rw [FRSB.curvatureEvolutionSource_self_physical (Real.sqrt d) hθ μ ht, hactual]
    rw [Real.sq_sqrt hdpos.le]
    field_simp

  let f : ℝ → ℝ := actualScalarCurvatureSource d μ
  let g : ℝ → ℝ := fun t => (1 / d) *
    FRSB.curvatureEvolutionSource (Real.sqrt d) hθ μ μ t
  have hg : StronglyMeasurable g := by
    exact (measurable_const.mul
      (FRSB.measurable_curvatureEvolutionSource (Real.sqrt d) hθ μ μ)).stronglyMeasurable
  have hEqAE : f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards with t ht
    exact hphysical t ht
  have hsmRestrict : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    hg.aestronglyMeasurable.congr hEqAE.symm

  have hfirst : ∀ p : Paper.Overlap, (p : ℝ) < 1 →
      HasDerivWithinAt (HexagonPaper.scalarVarianceK d μ)
        (d ^ 2 * f p) (Ici (p : ℝ)) p ∧
      actualScalarRightCurvature d μ p = d ^ 2 * f p := by
    intro p hp
    have hpIcc : (p : ℝ) ∈ Icc (0 : ℝ) 1 := p.property
    have hloc : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (p : ℝ)] (p : ℝ) := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      refine ⟨Iio 1, Iio_mem_nhds hp, ?_⟩
      intro t ht
      exact ⟨p.property.1.trans ht.2, ht.1.le⟩
    have hsource : ContinuousWithinAt f (Ici (p : ℝ)) (p : ℝ) := by
      have hAc := (hA.continuousWithinAt hpIcc).mono_of_mem_nhdsWithin hloc
      have hBc := (hB.continuousWithinAt hpIcc).mono_of_mem_nhdsWithin hloc
      change ContinuousWithinAt
        (actualScalarCurvatureA d μ -
          fun t => 2 * Paper.parisiCDF μ t * actualScalarCurvatureB d μ t)
        (Ici (p : ℝ)) (p : ℝ)
      exact hAc.sub ((continuousWithinAt_const.mul
        (FRSB.parisiCDF_continuousWithinAt_right μ (p : ℝ))).mul hBc)
    have hlocIoi : Icc (0 : ℝ) 1 ∈ 𝓝[Ioi (p : ℝ)] (p : ℝ) := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      refine ⟨Iio 1, Iio_mem_nhds hp, ?_⟩
      intro t ht
      exact ⟨p.property.1.trans ht.2.le, ht.1.le⟩
    have hsmIoi := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      hsmRestrict hlocIoi
    have hintD : HasDerivWithinAt
        (fun y => ∫ r in (p : ℝ)..y, f r) (f p) (Ici (p : ℝ)) (p : ℝ) := by
      exact intervalIntegral.integral_hasDerivWithinAt_right (by simp) hsmIoi
        (hsource.mono Ioi_subset_Ici_self)
    have hmodel : HasDerivWithinAt
        (fun y => HexagonPaper.scalarVarianceK d μ (p : ℝ) +
          d ^ 2 * (∫ r in (p : ℝ)..y, f r))
        (d ^ 2 * f p) (Ici (p : ℝ)) (p : ℝ) := by
      simpa using (hintD.const_mul (d ^ 2)).const_add
        (HexagonPaper.scalarVarianceK d μ (p : ℝ))
    have hlocal : (fun y => HexagonPaper.scalarVarianceK d μ y) =ᶠ[
        𝓝[Ici (p : ℝ)] (p : ℝ)]
        (fun y => HexagonPaper.scalarVarianceK d μ (p : ℝ) +
          d ^ 2 * (∫ r in (p : ℝ)..y, f r)) := by
      filter_upwards [hloc, self_mem_nhdsWithin] with y hy hy'
      change (p : ℝ) ≤ y at hy'
      let x : Paper.Overlap := p
      let z : Paper.Overlap := ⟨y, ⟨p.property.1.trans hy', hy.2⟩⟩
      have hxy : x ≤ z := by exact_mod_cast hy'
      have hh := (hinc x z hxy).2
      change HexagonPaper.scalarVarianceK d μ y -
        HexagonPaper.scalarVarianceK d μ (p : ℝ) =
          d ^ 2 * (∫ r in (p : ℝ)..y, actualScalarCurvatureSource d μ r) at hh
      change HexagonPaper.scalarVarianceK d μ y -
        HexagonPaper.scalarVarianceK d μ (p : ℝ) =
          d ^ 2 * (∫ r in (p : ℝ)..y, f r) at hh
      linarith
    have hAt : HexagonPaper.scalarVarianceK d μ (p : ℝ) =
        HexagonPaper.scalarVarianceK d μ (p : ℝ) +
          d ^ 2 * (∫ r in (p : ℝ)..(p : ℝ), f r) := by simp
    have hderiv := hmodel.congr_of_eventuallyEq hlocal hAt
    have hneq : p ≠ (1 : Paper.Overlap) := by
      intro he
      exact (ne_of_lt hp) (congrArg Subtype.val he)
    refine ⟨hderiv, ?_⟩
    unfold actualScalarRightCurvature
    simp only [if_neg hneq]
    exact hderiv.derivWithin (uniqueDiffWithinAt_Ici (p : ℝ))

  refine ⟨hfirst, ?_⟩
  intro hCDF
  have hsourceCont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    change ContinuousOn
      (actualScalarCurvatureA d μ -
        fun t => 2 * Paper.parisiCDF μ t * actualScalarCurvatureB d μ t)
      (Icc (0 : ℝ) 1)
    exact hA.sub ((continuousOn_const.mul hCDF).mul hB)
  have hlocLeft : Icc (0 : ℝ) 1 ∈ 𝓝[Iic (1 : ℝ)] (1 : ℝ) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Ioi 0, Ioi_mem_nhds (by norm_num), ?_⟩
    intro t ht
    exact ⟨ht.1.le, ht.2⟩
  have hsourceLeft : ContinuousWithinAt f (Iic (1 : ℝ)) (1 : ℝ) :=
    (hsourceCont.continuousWithinAt ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin hlocLeft
  have hsmLeft := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hsmRestrict hlocLeft
  have hintLeft : HasDerivWithinAt
      (fun y => ∫ r in y..(1 : ℝ), f r) (-f 1) (Iic (1 : ℝ)) (1 : ℝ) := by
    exact intervalIntegral.integral_hasDerivWithinAt_left (by simp) hsmLeft hsourceLeft
  have hmodelLeft : HasDerivWithinAt
      (fun y => HexagonPaper.scalarVarianceK d μ 1 -
        d ^ 2 * (∫ r in y..(1 : ℝ), f r))
      (d ^ 2 * f 1) (Iic (1 : ℝ)) (1 : ℝ) := by
    simpa [mul_neg] using HasDerivWithinAt.const_sub
      (HexagonPaper.scalarVarianceK d μ 1) (hintLeft.const_mul (d ^ 2))
  have hlocalLeft : (fun y => HexagonPaper.scalarVarianceK d μ y) =ᶠ[
      𝓝[Iic (1 : ℝ)] (1 : ℝ)]
      (fun y => HexagonPaper.scalarVarianceK d μ 1 -
        d ^ 2 * (∫ r in y..(1 : ℝ), f r)) := by
    filter_upwards [hlocLeft, self_mem_nhdsWithin]
      with y hy hy'
    change y ≤ 1 at hy'
    let x : Paper.Overlap := ⟨y, ⟨hy.1, hy.2⟩⟩
    let z : Paper.Overlap := 1
    have hxy : x ≤ z := by exact_mod_cast hy'
    have hh := (hinc x z hxy).2
    change HexagonPaper.scalarVarianceK d μ 1 - HexagonPaper.scalarVarianceK d μ y =
      d ^ 2 * (∫ r in y..(1 : ℝ), actualScalarCurvatureSource d μ r) at hh
    change HexagonPaper.scalarVarianceK d μ 1 - HexagonPaper.scalarVarianceK d μ y =
      d ^ 2 * (∫ r in y..(1 : ℝ), f r) at hh
    linarith
  have hAtLeft : HexagonPaper.scalarVarianceK d μ 1 =
      HexagonPaper.scalarVarianceK d μ 1 -
        d ^ 2 * (∫ r in (1 : ℝ)..(1 : ℝ), f r) := by simp
  have hderivLeft := hmodelLeft.congr_of_eventuallyEq hlocalLeft hAtLeft
  have hrightOne : actualScalarRightCurvature d μ (1 : Paper.Overlap) = d ^ 2 * f 1 := by
    unfold actualScalarRightCurvature
    simp only [if_pos rfl]
    exact hderivLeft.derivWithin (uniqueDiffWithinAt_Iic (1 : ℝ))
  have hpoint : ∀ p : Paper.Overlap,
      actualScalarRightCurvature d μ p = d ^ 2 * f p := by
    intro p
    by_cases hp : (p : ℝ) < 1
    · exact (hfirst p hp).2
    · have heq : p = (1 : Paper.Overlap) := by
        apply Subtype.ext
        exact le_antisymm p.property.2 (le_of_not_gt hp)
      simpa [heq] using hrightOne
  have hmodelCont : Continuous (fun p : Paper.Overlap => d ^ 2 * f p) := by
    have hc : ContinuousOn (fun t => d ^ 2 * f t) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul hsourceCont
    exact continuousOn_iff_continuous_restrict.mp hc
  have hrightCont : Continuous (actualScalarRightCurvature d μ) := by
    have heq : actualScalarRightCurvature d μ = fun p : Paper.Overlap => d ^ 2 * f p :=
      funext hpoint
    rw [heq]
    exact hmodelCont
  refine ⟨hrightCont, ?_, hpoint, ?_⟩
  · simpa [f] using hderivLeft
  intro p hp
  have hpIcc : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 (p : ℝ) :=
    mem_of_superset (Ioo_mem_nhds hp.1 hp.2) Ioo_subset_Icc_self
  have hsm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hsmRestrict hmem
  have hsourceAt : ContinuousAt f (p : ℝ) := hsourceCont.continuousAt hmem
  have hinterval : IntervalIntegrable f volume 0 p := by
    exact (hinc (⟨0, by norm_num⟩ : Paper.Overlap) ⟨p, hpIcc⟩
      (Subtype.mk_le_mk.mpr hp.1.le)).1
  have hintAt : HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, f r)
      (f p) p :=
    intervalIntegral.integral_hasDerivAt_right hinterval hsm hsourceAt
  have hmodelAt : HasDerivAt
      (fun y => HexagonPaper.scalarVarianceK d μ 0 +
        d ^ 2 * (∫ r in (0 : ℝ)..y, f r))
      (d ^ 2 * f p) p := by
    simpa using (hintAt.const_mul (d ^ 2)).const_add
      (HexagonPaper.scalarVarianceK d μ 0)
  have hlocalAt : (fun y => HexagonPaper.scalarVarianceK d μ y) =ᶠ[𝓝 p]
      (fun y => HexagonPaper.scalarVarianceK d μ 0 +
        d ^ 2 * (∫ r in (0 : ℝ)..y, f r)) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with y hy
    let z : Paper.Overlap := ⟨y, ⟨hy.1.le, hy.2.le⟩⟩
    have h0z : (⟨0, by norm_num⟩ : Paper.Overlap) ≤ z :=
      Subtype.mk_le_mk.mpr hy.1.le
    have hh := (hinc (⟨0, by norm_num⟩ : Paper.Overlap) z h0z).2
    dsimp only [z] at hh
    change HexagonPaper.scalarVarianceK d μ y - HexagonPaper.scalarVarianceK d μ 0 =
      d ^ 2 * (∫ r in (0 : ℝ)..y, actualScalarCurvatureSource d μ r) at hh
    change HexagonPaper.scalarVarianceK d μ y - HexagonPaper.scalarVarianceK d μ 0 =
      d ^ 2 * (∫ r in (0 : ℝ)..y, f r) at hh
    linarith
  exact hmodelAt.congr_of_eventuallyEq hlocalAt

end SKUpper
