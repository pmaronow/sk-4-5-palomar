module
public import SKUpper.Statements.I.MiddleTrialConstruction
public import SKUpper.Statements.I.RankSlopeDensity

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper.W.K_4_4_2_5a259e1efb50

theorem main : SKUpper.MiddleCenterGeometryStatement →
    SKUpper.RankSlopeDensityStatement → SKUpper.MiddleTrialFreeLawDensityStatement := by
  intro geometry density D K μ hβ hwindow hOrd hPen
  let O := SKUpper.atProfile D μ
  have hgeom := geometry O K hβ hwindow hOrd
  have hOs : O.s = D.s := rfl
  have hON : O.N = D.N := rfl
  let E : Set ℝ := Ioo 0 (1 - D.s)
  let κ : ℝ := rampWeight D.N / (1 - D.s)
  have hs : 0 < 1 - D.s := by
    have hs' := D.floorRange.2
    linarith
  have hramp : 0 < rampWeight D.N := by
    unfold rampWeight
    have hN : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast D.positiveSize
    exact Real.rpow_pos_of_pos hN _
  have hκ : 0 < κ := by
    dsimp [κ]
    exact div_pos hramp hs
  have hκeq : κ = rampWeight D.N / (1 - D.s) := rfl
  have hslope : RankSlope (middleCenter O) E κ := by
    simpa [E, κ, hOs, hON] using hgeom.2.2
  have hImage : rankImage D E = freeMeasure D := by
    simpa [E, rankImage, freeRanks, freeMeasure, freeQuantile] using
      (QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s)
  have hnull : rankImage D E (univᶜ) = 0 := by
    simp [rankImage]
  have hη : freeMeasure D ≤ rankImage D E := by rw [hImage]
  have hdom0 := density D (middleCenter O) E κ hPen measurableSet_Ioo hκ hslope
    univ MeasurableSet.univ hnull (freeMeasure D) hη
  have hcoeff : (2 : ℝ) / κ = 2 * (1 - D.s) / rampWeight D.N := by
    dsimp [κ]
    field_simp
  have hdom : freeMeasure D ≤
      ENNReal.ofReal (2 * (1 - D.s) / rampWeight D.N) • levelLength := by
    simpa [hcoeff] using hdom0
  have hB : 0 < 2 * (1 - D.s) / rampWeight D.N := by positivity
  let B : ℝ := 2 * (1 - D.s) / rampWeight D.N
  have hBpos : 0 < B := by simpa [B] using hB
  have hfinite : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hfiniteSet (A : Set Level) : freeMeasure D A ≠ ∞ :=
    ne_of_lt ((measure_mono (subset_univ A)).trans_lt hfinite.measure_univ_lt_top)
  have hcdf : ∀ x ∈ Icc (0 : ℝ) 1,
      (freeMeasure D).real {q : Level | (q : ℝ) ≤ x} = cdf D x - D.s := by
    intro x hx
    have hs01 : D.s ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact D.floorRange.1.le
      · linarith [D.floorRange.2]
    simpa [freeMeasure, cdf] using
      (QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s x
        hs01 D.profile.property hx)
  have hzero : ∀ q : Level, freeMeasure D {q} = 0 := by
    intro q
    have h := hdom {q}
    have hlen : levelLength {q} = 0 := by
      change (volume : Measure (Set.Icc (0 : ℝ) 1)) {q} = 0
      exact measure_singleton q
    simpa [hlen] using h
  have hset0 : ({q : Level | (q : ℝ) ≤ 0}) = ({(0 : Level)} : Set Level) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hq
      apply Subtype.ext
      exact le_antisymm hq q.property.1
    · rintro rfl
      simp
  have hcdf0 : cdf D 0 = D.s := by
    have h := hcdf 0 ⟨le_rfl, by norm_num⟩
    have hrealzero : (freeMeasure D).real {(0 : Level)} = 0 := by
      change (freeMeasure D {(0 : Level)}).toReal = 0
      rw [hzero 0]
      rfl
    rw [hset0, hrealzero] at h
    linarith
  have hmono : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      a ≤ b → cdf D a ≤ cdf D b := by
    intro a b ha hb hab
    have hsub : {q : Level | (q : ℝ) ≤ a} ⊆ {q : Level | (q : ℝ) ≤ b} := by
      intro q hq
      exact le_trans hq hab
    have hmeasure := measureReal_mono (μ := freeMeasure D) hsub (hfiniteSet _)
    rw [hcdf a ha, hcdf b hb] at hmeasure
    linarith
  have hinc : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      a ≤ b → cdf D b - cdf D a ≤ B * (b - a) := by
    intro a b ha hb hab
    let qa : Level := ⟨a, ha⟩
    let qb : Level := ⟨b, hb⟩
    have hsub : {q : Level | (q : ℝ) ≤ a} ⊆ {q : Level | (q : ℝ) ≤ b} := by
      intro q hq
      exact le_trans hq hab
    have hsset : ({q : Level | (q : ℝ) ≤ b} \ {q : Level | (q : ℝ) ≤ a}) = Ioc qa qb := by
      ext q
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨hqb, hqa⟩
        exact ⟨lt_of_not_ge hqa, hqb⟩
      · rintro ⟨hqa, hqb⟩
        exact ⟨hqb, not_le_of_gt hqa⟩
    have hmeas : MeasurableSet {q : Level | (q : ℝ) ≤ a} :=
      measurableSet_le measurable_subtype_coe measurable_const
    have hrealEq : (freeMeasure D).real (Ioc qa qb) = cdf D b - cdf D a := by
      rw [← hsset, measureReal_sdiff (μ := freeMeasure D) hsub hmeas (hfiniteSet _)]
      rw [hcdf b hb, hcdf a ha]
      ring
    have hmeasure := hdom (Ioc qa qb)
    have hrealBound : (freeMeasure D).real (Ioc qa qb) ≤ B * (b - a) := by
      have hlen : levelLength (Ioc qa qb) = ENNReal.ofReal (b - a) := by
        change (volume : Measure (Set.Icc (0 : ℝ) 1)) (Ioc qa qb) = _
        exact unitInterval.volume_Ioc qa qb
      have hupperNe : ((ENNReal.ofReal B • levelLength) (Ioc qa qb)) ≠ ∞ := by
        rw [Measure.smul_apply, smul_eq_mul, hlen]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hreal := ENNReal.toReal_mono hupperNe hmeasure
      have hupper : ((ENNReal.ofReal B • levelLength) (Ioc qa qb)).toReal ≤
          B * (b - a) := by
        rw [Measure.smul_apply, smul_eq_mul, hlen]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBpos.le,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        exact le_rfl
      exact le_trans (by simpa only [Measure.real] using hreal) hupper
    rw [hrealEq] at hrealBound
    exact hrealBound
  have hlip : LipschitzOnWith (Real.toNNReal B) (cdf D) (Icc (0 : ℝ) 1) := by
    apply (lipschitzOnWith_iff_dist_le_mul).2
    intro a ha b hb
    rcases le_total a b with hab | hba
    · have hmon := hmono a b ha hb hab
      have hbound := hinc a b ha hb hab
      rw [Real.dist_eq]
      rw [Real.dist_eq]
      rw [abs_sub_comm (cdf D a) (cdf D b), abs_of_nonneg (sub_nonneg.mpr hmon)]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      simpa [Real.toNNReal_of_nonneg hBpos.le] using hbound
    · have hmon := hmono b a hb ha hba
      have hbound := hinc b a hb ha hba
      rw [Real.dist_eq, Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr hmon)]
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      simpa [Real.toNNReal_of_nonneg hBpos.le] using hbound
  refine ⟨?_, hzero, hcdf0, hlip.continuousOn, ?_⟩
  · simpa [B] using hdom
  · intro a b ha hb hab
    exact hinc a b ha hb hab

end SKUpper.W.K_4_4_2_5a259e1efb50
