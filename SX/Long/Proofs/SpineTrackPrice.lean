module
public import SX.Long.Statements.SpineThermal

namespace SKSharp.Long.Proofs

open MeasureTheory

private theorem amgm_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U h : Ω → ℝ} (hU : Integrable (fun ω => U ω ^ 2) μ) (hh : Integrable (fun ω => h ω ^ 2) μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hU2 : ∫ ω, U ω ^ 2 ∂μ ≤ a ^ 2) (hh2 : ∫ ω, h ω ^ 2 ∂μ ≤ b ^ 2) :
    |∫ ω, U ω * h ω ∂μ| ≤ a * b := by
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = b / a := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact div_pos hb ha
  have hl' : l ≠ 0 := hl0.ne'
  have pt : ∀ ω, ‖U ω * h ω‖ ≤ l / 2 * U ω ^ 2 + 1 / (2 * l) * h ω ^ 2 := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (U ω), ← sq_abs (h ω)]
    have key : (l * |U ω| - |h ω|) ^ 2 / (2 * l)
        = l / 2 * |U ω| ^ 2 - |U ω| * |h ω| + 1 / (2 * l) * |h ω| ^ 2 := by
      field_simp
      ring
    have hnn : 0 ≤ (l * |U ω| - |h ω|) ^ 2 / (2 * l) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hg : Integrable (fun ω => l / 2 * U ω ^ 2 + 1 / (2 * l) * h ω ^ 2) μ :=
    (hU.const_mul _).add (hh.const_mul _)
  have hint : ‖∫ ω, U ω * h ω ∂μ‖ ≤ ∫ ω, (l / 2 * U ω ^ 2 + 1 / (2 * l) * h ω ^ 2) ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _) hg
        (Filter.Eventually.of_forall pt))
  have hval : ∫ ω, (l / 2 * U ω ^ 2 + 1 / (2 * l) * h ω ^ 2) ∂μ
      = l / 2 * ∫ ω, U ω ^ 2 ∂μ + 1 / (2 * l) * ∫ ω, h ω ^ 2 ∂μ := by
    rw [integral_add (hU.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul]
  have hfin : l / 2 * ∫ ω, U ω ^ 2 ∂μ + 1 / (2 * l) * ∫ ω, h ω ^ 2 ∂μ
      ≤ l / 2 * a ^ 2 + 1 / (2 * l) * b ^ 2 := by
    have h1 : 0 ≤ l / 2 := by linarith
    have h2 : 0 ≤ 1 / (2 * l) := div_nonneg zero_le_one (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_left hU2 h1) (mul_le_mul_of_nonneg_left hh2 h2)
  have hfinal : l / 2 * a ^ 2 + 1 / (2 * l) * b ^ 2 = a * b := by
    rw [hl]
    field_simp
    ring
  rw [Real.norm_eq_abs] at hint
  linarith

public theorem SpineTrackPrice : SKSharp.Long.Spine.TrackPriceStatement := by
  intro d t hd ht16 hE e he c f hc hcb hf hTrack
  obtain ⟨hτi, hτb, hEn⟩ := hE
  have ht0 : 0 < t := by linarith
  have hMpos : 0 < d.M := hd.pos.2.2.2.1
  have hS : 0 < Real.sqrt d.M := Real.sqrt_pos.2 hMpos
  have hνfin : IsFiniteMeasure (SKUpper.freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s
  obtain ⟨Ω, _, μ, path, U, hμ, hpath, hUm, hUi, hUe, hae⟩ := hTrack
  have : IsFiniteMeasure μ := inferInstance
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hρ : 0 < d.D.ρ := d.ht.1
  have hJ : Measurable (fun p : SKUpper.Level × SKUpper.Sample d.D =>
      SKUpper.centeredSelf d.D p.1 p.2) :=
    SKSharp.Moving.fluctuation_measurable_physical hN hρ
  have hbd : ∀ (y : SKUpper.Level) (ω : SKUpper.Sample d.D),
      |SKUpper.centeredSelf d.D y ω| ≤ 1 :=
    fun y ω => SKSharp.Moving.fluctuation_bound d.D y ω

  obtain ⟨k, hk⟩ : ∃ k : SKUpper.Level → ℝ, ∀ y, k y = max (min t (c y)) (-t) :=
    ⟨_, fun _ => rfl⟩
  have hkm : Measurable k := by
    have : k = fun y => max (min t (c y)) (-t) := funext hk
    rw [this]
    exact (measurable_const.min hc).max measurable_const
  have hkb : ∀ y, |k y| ≤ t := by
    intro y
    rw [hk]
    exact abs_le.2 ⟨le_max_right _ _, max_le (min_le_left _ _) (by linarith)⟩
  have hkeq : ∀ᵐ y ∂(SKUpper.freeMeasure d.D), k y = c y := by
    filter_upwards [hcb] with y hy
    have h := abs_le.1 hy
    rw [hk, min_eq_right h.2, max_eq_left h.1]
  have hU1 : Integrable U μ :=
    ((memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).2 hUi).integrable one_le_two
  have hPm : Measurable (fun p : SKUpper.Level × Ω => (p.1, path p.2)) :=
    measurable_fst.prodMk (hpath.measurable.comp measurable_snd)
  have hGm := hJ.comp hPm
  have hFm := (hUm.comp measurable_snd).mul hGm
  have hAm : Measurable (fun y : SKUpper.Level =>
      ∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ) :=
    (hFm.stronglyMeasurable.integral_prod_right).measurable
  have hAbd : ∀ y, ‖∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ‖ ≤ ∫ ω, ‖U ω‖ ∂μ := by
    intro y
    refine norm_integral_le_of_norm_le hU1.norm (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs]
    exact hbd y (path ω)
  have hkA : Integrable (fun y => k y * ∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ)
      (SKUpper.freeMeasure d.D) := by
    refine Integrable.of_bound (hkm.mul hAm).aestronglyMeasurable (t * ∫ ω, ‖U ω‖ ∂μ)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hkb y) (hAbd y) (norm_nonneg _) ht0.le

  have hRb : ∀ᵐ y ∂(SKUpper.freeMeasure d.D),
      ‖f y - k y * ∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ‖ ≤
        t * e * SKSharp.Long.Spine.tau d y := by
    filter_upwards [hae, hcb, hkeq] with y hy hcy hky
    rw [Real.norm_eq_abs, hky]
    have hτ0 : (0:ℝ) ≤ SKSharp.Long.Spine.tau d y := Real.sqrt_nonneg _
    exact hy.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcy he) hτ0)

  have hdisc : ‖∫ y, (f y - k y * ∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ)
      ∂(SKUpper.freeMeasure d.D)‖ ≤ e * (t ^ 2 / Real.sqrt d.M) := by
    calc _ ≤ ∫ y, t * e * SKSharp.Long.Spine.tau d y ∂(SKUpper.freeMeasure d.D) :=
          norm_integral_le_of_norm_le (hτi.const_mul (t * e)) hRb
      _ = t * e * ∫ y, SKSharp.Long.Spine.tau d y ∂(SKUpper.freeMeasure d.D) :=
          integral_const_mul _ _
      _ ≤ t * e * (t / Real.sqrt d.M) := mul_le_mul_of_nonneg_left hτb (mul_nonneg ht0.le he)
      _ = e * (t ^ 2 / Real.sqrt d.M) := by ring

  have hswap : ∫ y, k y * (∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ)
      ∂(SKUpper.freeMeasure d.D)
      = ∫ ω, U ω * (∫ y, k y * SKUpper.centeredSelf d.D y (path ω) ∂(SKUpper.freeMeasure d.D)) ∂μ :=
    SKSharp.Heat.integral_weighted_pair_swap_bound (B := t) (C := 1) k U
      (fun y ω => SKUpper.centeredSelf d.D y (path ω)) hkm hU1 hGm
      (fun y => by rw [Real.norm_eq_abs]; exact hkb y)
      (fun y ω => by rw [Real.norm_eq_abs]; exact hbd y (path ω))

  have hkb' : ∀ᵐ y ∂(SKUpper.freeMeasure d.D), |k y| ≤ t := Filter.Eventually.of_forall hkb
  obtain ⟨hgi₀, hgb⟩ := hEn k hkm hkb'
  have hgi : Integrable (fun ω =>
      (∫ y, k y * SKUpper.centeredSelf d.D y ω ∂(SKUpper.freeMeasure d.D)) ^ 2)
      (SKUpper.physicalLaw d.D) := hgi₀
  have hhi : Integrable (fun ω =>
      (∫ y, k y * SKUpper.centeredSelf d.D y (path ω) ∂(SKUpper.freeMeasure d.D)) ^ 2) μ :=
    hpath.integrable_comp_of_integrable hgi
  have hMsq : (t ^ 2 / Real.sqrt d.M) ^ 2 = t ^ 4 / d.M := by
    rw [div_pow, Real.sq_sqrt hMpos.le]
    ring
  have hhb : ∫ ω, (∫ y, k y * SKUpper.centeredSelf d.D y (path ω) ∂(SKUpper.freeMeasure d.D)) ^ 2 ∂μ
      ≤ (t ^ 2 / Real.sqrt d.M) ^ 2 := by
    have hm' : AEStronglyMeasurable (fun ω =>
        (∫ y, k y * SKUpper.centeredSelf d.D y ω ∂(SKUpper.freeMeasure d.D)) ^ 2)
        (Measure.map path μ) := by
      rw [hpath.map_eq]
      exact hgi.aestronglyMeasurable
    have hmap := integral_map hpath.measurable.aemeasurable hm'
    rw [hpath.map_eq] at hmap
    rw [hMsq]
    exact le_trans (le_of_eq hmap.symm) hgb
  have hBpos : 0 < t ^ 2 / Real.sqrt d.M := div_pos (pow_pos ht0 2) hS

  have hret : |∫ ω, U ω * (∫ y, k y * SKUpper.centeredSelf d.D y (path ω)
      ∂(SKUpper.freeMeasure d.D)) ∂μ| ≤ e * (t ^ 2 / Real.sqrt d.M) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (2 * (t ^ 2 / Real.sqrt d.M)) := div_pos hε (by linarith)
    have hea : ∫ ω, U ω ^ 2 ∂μ ≤ (e + ε / (2 * (t ^ 2 / Real.sqrt d.M))) ^ 2 :=
      hUe.trans (pow_le_pow_left₀ he (by linarith) 2)
    have key := amgm_pair (μ := μ) (U := U)
      (h := fun ω => ∫ y, k y * SKUpper.centeredSelf d.D y (path ω) ∂(SKUpper.freeMeasure d.D))
      hUi hhi (a := e + ε / (2 * (t ^ 2 / Real.sqrt d.M))) (b := t ^ 2 / Real.sqrt d.M)
      (by linarith) hBpos hea hhb
    have hδB : ε / (2 * (t ^ 2 / Real.sqrt d.M)) * (t ^ 2 / Real.sqrt d.M) = ε / 2 := by
      field_simp
    have hexp : (e + ε / (2 * (t ^ 2 / Real.sqrt d.M))) * (t ^ 2 / Real.sqrt d.M)
        = e * (t ^ 2 / Real.sqrt d.M) + ε / (2 * (t ^ 2 / Real.sqrt d.M)) * (t ^ 2 / Real.sqrt d.M) := by
      ring
    linarith

  have hsplit : ∫ y, f y ∂(SKUpper.freeMeasure d.D) =
      (∫ y, (f y - k y * ∫ ω, U ω * SKUpper.centeredSelf d.D y (path ω) ∂μ)
        ∂(SKUpper.freeMeasure d.D))
      + ∫ ω, U ω * (∫ y, k y * SKUpper.centeredSelf d.D y (path ω) ∂(SKUpper.freeMeasure d.D)) ∂μ := by
    rw [← hswap]
    have := integral_sub hf hkA
    linarith
  rw [hsplit]
  have h1 := hdisc
  rw [Real.norm_eq_abs] at h1
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ e * (t ^ 2 / Real.sqrt d.M) + e * (t ^ 2 / Real.sqrt d.M) := add_le_add h1 hret
    _ = 2 * t ^ 2 * e / Real.sqrt d.M := by ring

end SKSharp.Long.Proofs
