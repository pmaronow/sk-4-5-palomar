module
public import SKUpper.Statements.I.HardTrialConstructionParts
public import SKUpper.Statements.I.RankSlopeDensity
public import SKUpper.Statements.I.HardTrialGeometry

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

public theorem W.K_4_2_1_0d136c31c457.main :
    HardTrialCenterGeometryStatement → RankSlopeDensityStatement →
      HardTrialFreeLawDensityStatement := by
  intro geometry density D K μ hβ hwindow htrial
  let O := atProfile D μ
  have hgeo := geometry O K hβ hwindow htrial.2.1
  have hr : 0 < rampWeight D.N := Real.rpow_pos_of_pos (by exact_mod_cast D.positiveSize) _
  have hs : 0 < 1 - D.s := by linarith [D.floorRange.2]
  let κ : ℝ := rampWeight D.N / (1 - D.s)
  have hκ : 0 < κ := div_pos hr hs
  have hB : 0 < 2 * (1 - D.s) / rampWeight D.N := div_pos (by positivity) hr
  have hsD : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hmap : rankImage D (Ioo 0 (1 - D.s)) = freeMeasure D := by
    change ((freeRanks D.s).restrict (Ioo 0 (1 - D.s))).map (freeQuantile D) = freeMeasure D
    rw [freeRanks, Measure.restrict_restrict measurableSet_Ioo]
    simpa [freeQuantile, freeMeasure, Set.inter_self] using
      (QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s)
  have hdom := density D (hardCenter O) (Ioo 0 (1 - D.s)) κ htrial.2.2
    measurableSet_Ioo hκ (by simpa [κ, O, atProfile] using hgeo.2.2.1)
    Set.univ MeasurableSet.univ (by simp [rankImage]) (rankImage D (Ioo 0 (1 - D.s))) le_rfl
  have hcoeff : 2 / κ = 2 * (1 - D.s) / rampWeight D.N := by
    dsimp [κ]
    field_simp
  have hfree : freeMeasure D ≤
      ENNReal.ofReal (2 * (1 - D.s) / rampWeight D.N) • levelLength := by
    rw [hmap, hcoeff, Measure.restrict_univ] at hdom
    simpa using hdom
  have hlength_singleton (q : Level) : levelLength {q} = 0 := by
    rw [levelLength, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp
  have hzero (q : Level) : freeMeasure D {q} = 0 := by
    have hh := hfree {q}
    have hh' : freeMeasure D {q} ≤ 0 := by
      simpa [Measure.smul_apply, hlength_singleton q] using hh
    exact le_antisymm hh' bot_le
  have hcdf0 : cdf D 0 = D.s := by
    let q0 : Level := ⟨0, by norm_num⟩
    have hS0 : {q : Level | (q : ℝ) ≤ 0} = {q0} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        apply Subtype.ext
        exact le_antisymm h q.property.1
      · rintro rfl
        norm_num
    have h := QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s 0 hsD
      D.profile.property (by norm_num)
    change (freeMeasure D).real {q | (q : ℝ) ≤ 0} = _ at h
    rw [hS0, Measure.real, hzero q0, ENNReal.toReal_zero] at h
    have hh : 0 = cdf D 0 - D.s := by simpa [cdf] using h
    linarith
  have hinc : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a ≤ b →
      cdf D b - cdf D a ≤ 2 * (1 - D.s) / rampWeight D.N * (b - a) := by
    intro a b ha hb hab
    let Sa : Set Level := {q | (q : ℝ) ≤ a}
    let Sb : Set Level := {q | (q : ℝ) ≤ b}
    let A : Set Level := {q | a < (q : ℝ) ∧ (q : ℝ) ≤ b}
    have hA : A = Sb \ Sa := by
      ext q
      simp only [A, Sa, Sb, Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₂, not_le.mpr h₁⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨lt_of_not_ge h₂, h₁⟩
    have hsub : Sa ⊆ Sb := by
      intro q hq
      exact hq.trans hab
    have hfinite : IsFiniteMeasure (freeMeasure D) := by
      dsimp [freeMeasure]
      infer_instance
    letI := hfinite
    have hdiff : (freeMeasure D).real (Sb \ Sa) =
        (freeMeasure D).real Sb - (freeMeasure D).real Sa :=
      measureReal_sdiff hsub (by measurability) (measure_ne_top _ _)
    have hfa := QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s a hsD
      D.profile.property ha
    have hfb := QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s b hsD
      D.profile.property hb
    have hfa' : (freeMeasure D).real Sa = cdf D a - D.s := by
      simpa [Sa, freeMeasure, cdf] using hfa
    have hfb' : (freeMeasure D).real Sb = cdf D b - D.s := by
      simpa [Sb, freeMeasure, cdf] using hfb
    have hcalc : (freeMeasure D).real A = cdf D b - cdf D a := by
      rw [hA, hdiff, hfb', hfa']
      ring
    have hlen : levelLength A ≤ ENNReal.ofReal (b - a) := by
      rw [levelLength, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
      calc
        volume ((fun q : Level => (q : ℝ)) '' A) ≤ volume (Ioc a b) := by
          apply measure_mono
          rintro x ⟨q, hq, rfl⟩
          exact hq
        _ = ENNReal.ofReal (b - a) := by rw [Real.volume_Ioc]
    have hmeasure : freeMeasure D A ≤ ENNReal.ofReal
        ((2 * (1 - D.s) / rampWeight D.N) * (b - a)) := by
      calc
        freeMeasure D A ≤ (ENNReal.ofReal (2 * (1 - D.s) / rampWeight D.N) • levelLength) A := hfree A
        _ = ENNReal.ofReal (2 * (1 - D.s) / rampWeight D.N) * levelLength A := by simp
        _ ≤ ENNReal.ofReal (2 * (1 - D.s) / rampWeight D.N) * ENNReal.ofReal (b - a) :=
          by gcongr
        _ = ENNReal.ofReal ((2 * (1 - D.s) / rampWeight D.N) * (b - a)) :=
          (ENNReal.ofReal_mul hB.le).symm
    have hmeasureReal : (freeMeasure D).real A ≤
        (2 * (1 - D.s) / rampWeight D.N) * (b - a) := by
      calc
        (freeMeasure D).real A = (freeMeasure D A).toReal := rfl
        _ ≤ (ENNReal.ofReal ((2 * (1 - D.s) / rampWeight D.N) * (b - a))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
        _ = (2 * (1 - D.s) / rampWeight D.N) * (b - a) :=
          ENNReal.toReal_ofReal (mul_nonneg hB.le (sub_nonneg.mpr hab))
    rw [← hcalc]
    exact hmeasureReal
  have hLipReal : ∀ x y : ℝ, x ∈ Icc 0 1 → y ∈ Icc 0 1 →
      |cdf D x - cdf D y| ≤ (2 * (1 - D.s) / rampWeight D.N) * |x - y| := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · have hmono : cdf D x ≤ cdf D y := by
        exact Paper.parisiCDF_monotone D.profile.val hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
      have hh := hinc x y hx hy hxy
      linarith
    · have hmono : cdf D y ≤ cdf D x := by
        exact Paper.parisiCDF_monotone D.profile.val hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hinc y x hy hx hyx
  have hLip : LipschitzOnWith (Real.toNNReal (2 * (1 - D.s) / rampWeight D.N))
      (cdf D) (Icc 0 1) := by
    intro x hx y hy
    simp only [edist_dist, Real.dist_eq]
    calc
      ENNReal.ofReal |cdf D x - cdf D y| ≤
          ENNReal.ofReal ((2 * (1 - D.s) / rampWeight D.N) * |x - y|) :=
        ENNReal.ofReal_le_ofReal (hLipReal x y hx hy)
      _ = ENNReal.ofReal (2 * (1 - D.s) / rampWeight D.N) * ENNReal.ofReal |x - y| :=
        ENNReal.ofReal_mul hB.le
      _ = (Real.toNNReal (2 * (1 - D.s) / rampWeight D.N) : ℝ≥0∞) *
          ENNReal.ofReal |x - y| := by rfl
  refine ⟨hfree, hzero, hcdf0, hLip.continuousOn, hinc⟩

end SKUpper
