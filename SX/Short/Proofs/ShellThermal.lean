module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup

private theorem measurable_cdf_level (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem measurableSet_band (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have hm := measurable_cdf_level D
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hm).inter
    ((measurableSet_lt hm measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hm measurable_const))))

private theorem band_lower {D : Trial} {i : ℕ} {q : Level} (hq : q ∈ cdfBand D i) :
    bandValue D.s i ≤ cdf D q := by
  have h : bandValue D.s i ≤ 1 ∧ bandValue D.s i ≤ cdf D q ∧
      (cdf D q < 2 * bandValue D.s i ∨ (1 < 2 * bandValue D.s i ∧ cdf D q = 1)) := hq
  exact h.2.1

private theorem div_band_le {B L M v w : ℝ} (hB : 0 ≤ B) (hM : 0 < M) (hv : 0 < v)
    (hvw : v ≤ w) : B * L ^ 2 / (M * w ^ 2) ≤ B * L ^ 2 / (M * v ^ 2) :=
  div_le_div_of_nonneg_left (mul_nonneg hB (sq_nonneg L)) (mul_pos hM (pow_pos hv 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvw 2) hM.le)

private theorem band_integral_bound {D : Trial} {i : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hM : 0 < clockMass D.N D.β D.ρ) (hv : 0 < bandValue D.s i) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    [IsFiniteMeasure (freeMeasure D)]
    (hpt : ∀ q ∈ (freeMeasure D).support, physicalThermalSquare D q ≤
      B * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * cdf D q ^ 2)) :
    ∫ q, physicalThermalSquare D q ∂((freeMeasure D).restrict (cdfBand D i)) ≤
      ((freeMeasure D).restrict (cdfBand D i)).real univ *
        (B * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * bandValue D.s i ^ 2)) := by
  have hint := SKSharp.Energy.physicalThermalSquare_integrable D hN hρ
    ((freeMeasure D).restrict (cdfBand D i))
  have hae : ∀ᵐ q ∂((freeMeasure D).restrict (cdfBand D i)), physicalThermalSquare D q ≤
      B * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * bandValue D.s i ^ 2) := by
    filter_upwards [ae_restrict_of_ae (s := cdfBand D i)
        (Measure.support_mem_ae (μ := freeMeasure D)),
      ae_restrict_mem (measurableSet_band D i)] with q h1 h2
    exact (hpt q h1).trans (div_band_le hB hM hv (band_lower h2))
  have hcon := integral_mono_ae hint
    (integrable_const (B * logSize D.N ^ 2 / (clockMass D.N D.β D.ρ * bandValue D.s i ^ 2))) hae
  rw [integral_const, smul_eq_mul] at hcon
  exact hcon

private theorem arith_bound {B L R M v b k c m : ℝ} (hB : 0 ≤ B) (hM : 0 < M) (hv : 0 < v)
    (hR : 0 < R) (hb : 1 ≤ b) (hMv : M * v = b / R ^ 3) (hk : 2 * B ≤ k)
    (hc : c = B * L ^ 2 / (M * v ^ 2)) (hm : m ≤ 2 * v) (hc0 : 0 ≤ c) :
    m * c ≤ k * L ^ 2 * R ^ 3 := by
  have hM0 : M ≠ 0 := hM.ne'
  have hv0 : v ≠ 0 := hv.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  have h1 : m * c ≤ 2 * v * c := mul_le_mul_of_nonneg_right hm hc0
  have hsq : b = M * v * R ^ 3 := by
    rw [hMv]
    field_simp
  have hEq : 2 * v * c = 2 * B * L ^ 2 * R ^ 3 / b := by
    rw [hc, hsq]
    field_simp
  have hnn : 0 ≤ 2 * B * L ^ 2 * R ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg L)) (pow_pos hR 3).le
  have h2 : 2 * B * L ^ 2 * R ^ 3 / b ≤ 2 * B * L ^ 2 * R ^ 3 :=
    div_le_self hnn hb
  have h3 : 2 * B * L ^ 2 * R ^ 3 ≤ k * L ^ 2 * R ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (mul_nonneg (sq_nonneg L) (pow_pos hR 3).le)]
  linarith

public theorem ShellThermal : SKSharp.Shell.ShellThermalStatement := by
  unfold SKSharp.Shell.ShellThermalStatement SKSharp.Shell.Step
  intro s j
  obtain ⟨B, hB, hBnd⟩ := SKSharp.native.thermal.2 s.β (by linarith [s.beta])
  refine Filter.eventually_atTop.2 ⟨⌈2 * B⌉₊, fun k hk => Filter.Eventually.of_forall fun n => ?_⟩
  intro x _ _ hb
  have hbase : SKSharp.Shell.Base x := hb
  obtain ⟨hN, _, hρ, _⟩ := hbase.trial
  have hTemp : x.D.β = s.β := hbase.temp
  have hk2 : 2 * B ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
  have : IsFiniteMeasure (freeMeasure x.D) := parisiFreeMeasure_finite _ _
  have hβpos : 0 < x.D.β := by linarith [hbase.beta]
  have hNpos : (0 : ℝ) < (x.D.N : ℝ) := by exact_mod_cast (show 0 < x.D.N by omega)
  have hM : 0 < clockMass x.D.N x.D.β x.D.ρ := by
    show (0 : ℝ) < (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ)
    exact mul_pos hNpos (mul_pos (pow_pos hβpos 2) hρ)
  have hpt : ∀ q ∈ (freeMeasure x.D).support, physicalThermalSquare x.D q ≤
      B * logSize x.D.N ^ 2 / (clockMass x.D.N x.D.β x.D.ρ * cdf x.D q ^ 2) :=
    fun q hq => (le_add_of_nonneg_left (SKSharp.Thermal.native_longitudinal_nonneg x.D q)).trans
      ((hBnd x.D hTemp hbase.trial).1 q hq)
  have hkey := band_integral_bound (D := x.D) (i := x.i) hB.le hM hbase.pos hN hρ hpt
  have hfinal := arith_bound (B := B) (L := logSize x.D.N) (R := x.radiusV) (M := x.M)
    (v := x.v) (b := s.β ^ 2) (k := (k : ℝ))
    (c := B * logSize x.D.N ^ 2 / (clockMass x.D.N x.D.β x.D.ρ * bandValue x.D.s x.i ^ 2))
    (m := ((freeMeasure x.D).restrict (cdfBand x.D x.i)).real univ)
    hB.le hM hbase.pos (hbase.rad.1) (by nlinarith [s.beta]) hbase.scale hk2 rfl hbase.mass
    (div_nonneg (mul_nonneg hB.le (sq_nonneg _)) (mul_nonneg hM.le (sq_nonneg _)))
  have habs : ∀ z, |physicalThermalSquare x.D z| = physicalThermalSquare x.D z :=
    fun z => abs_of_nonneg (SKSharp.Energy.physicalThermalSquare_mem x.D z).1
  apply And.intro
  · exact SKSharp.Energy.physicalThermalSquare_integrable x.D hN hρ
      ((freeMeasure x.D).restrict (cdfBand x.D x.i))
  · show ∫ z, |physicalThermalSquare x.D z| ∂((freeMeasure x.D).restrict (cdfBand x.D x.i)) ≤ _
    simp only [habs]
    exact hkey.trans hfinal

end SKSharp.Short.Proofs
