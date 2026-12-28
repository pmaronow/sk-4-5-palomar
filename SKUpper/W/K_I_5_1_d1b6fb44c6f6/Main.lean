module
public import SKUpper.Statements.I.MassSlideTracesParts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace SKUpper

public theorem massSlideTracesLeftSlideTrace_of_deps :
    SKUpper.MassSlideTracesLeftSlideTraceStatement := by
  intro s C hs hC x a v hx ha hv hav
  have hL : 0 < 1 - s := by
    have hs' := hs.2
    linarith
  by_cases ha0 : a = 0
  · have hv0 : v = 0 := by
      have ha_nonneg := ha.1
      rw [ha0] at ha_nonneg
      linarith
    simpa [ha0, hv0] using
      (hasDerivWithinAt_const (x := (0 : ℝ)) (s := Icc (0 : ℝ) 1)
        (c := ∫ w in (0 : ℝ)..(1 - s), 2 * (x - C w)) :
        HasDerivWithinAt
          (fun _ : ℝ => ∫ w in (0 : ℝ)..(1 - s), 2 * (x - C w))
          0 (Icc (0 : ℝ) 1) 0)
  · have haPos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    let L : ℝ := 1 - s
    let f : ℝ → ℝ := fun w => 2 * (x - C w)
    have haL : a ≤ L := by simpa [L] using ha.2
    have hmono : MonotoneOn C (Ioo 0 a) :=
      hC.2.1.mono fun w hw => ⟨hw.1, hw.2.trans_le haL⟩
    have hnonempty : (Ioo 0 a).Nonempty := by
      refine ⟨a / 2, ?_⟩
      constructor <;> linarith
    have hbounded : BddAbove (C '' Ioo 0 a) := by
      refine ⟨1, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      have hwL : w ∈ Ioo 0 L := ⟨hw.1, hw.2.trans_le haL⟩
      exact (hC.2.2 w hwL).2
    have hCleft : Tendsto C (𝓝[<] a) (𝓝 (sSup (C '' Ioo 0 a))) :=
      hmono.tendsto_nhdsWithin_Ioo_left hnonempty hbounded
    have hzero : pure a ⊓ ae volume = ⊥ := by
      rw [inf_eq_bot_iff]
      refine ⟨{a}, by simp, {w : ℝ | w ≠ a}, ?_, ?_⟩
      · change ∀ᵐ w : ℝ ∂volume, w ≠ a
        exact volume.ae_ne a
      · ext w
        simp
    have hfilter : (𝓝[≤] a ⊓ ae volume) ≤ 𝓝[<] a := by
      have hdecomp : Iic a = Iio a ∪ {a} := by
        ext w
        simp [le_iff_lt_or_eq]
      calc
        𝓝[Iic a] a ⊓ ae volume =
            (𝓝[Iio a] a ⊔ pure a) ⊓ ae volume := by
              rw [hdecomp, nhdsWithin_union, nhdsWithin_singleton]
        _ = (𝓝[Iio a] a ⊓ ae volume) ⊔ (pure a ⊓ ae volume) := by
              exact inf_sup_right _ _ _
        _ = 𝓝[Iio a] a ⊓ ae volume := by rw [hzero, sup_bot_eq]
        _ ≤ 𝓝[Iio a] a := inf_le_left
    have hlim : Tendsto f (𝓝[<] a ⊓ ae volume)
        (𝓝 (2 * (x - sSup (C '' Ioo 0 a)))) := by
      have hfun : Continuous (fun z : ℝ => 2 * (x - z)) :=
        continuous_const.mul (continuous_const.sub continuous_id)
      have h := (hfun.tendsto (sSup (C '' Ioo 0 a))).comp
        (hCleft.mono_left
          (inf_le_left : 𝓝[<] a ⊓ ae volume ≤ 𝓝[<] a))
      simpa [f, Function.comp_def] using h
    have hfilterFTC : (𝓝[≤] a ⊓ ae volume) ≤ (𝓝[<] a ⊓ ae volume) :=
      le_inf hfilter inf_le_right
    have hlimFTC : Tendsto f (𝓝[≤] a ⊓ ae volume)
        (𝓝 (2 * (x - sSup (C '' Ioo 0 a)))) := hlim.mono_left hfilterFTC
    have hf_meas : Measurable f := by
      dsimp [f]
      exact measurable_const.mul (measurable_const.sub hC.1)
    have hf_int_open : IntegrableOn f (Ioo a L) volume := by
      apply Measure.integrableOn_of_bounded
        (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_lt_top.ne)
        hf_meas.aestronglyMeasurable (M := 2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hw0 : w ∈ Ioo 0 L := ⟨lt_of_le_of_lt ha.1 hw.1, hw.2⟩
      have hCw := hC.2.2 w hw0
      have hx0 := hx.1
      have hx1 := hx.2
      have hC0 := hCw.1
      have hC1 := hCw.2
      have habs : |x - C w| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith
      dsimp [f]
      calc
        |2 * (x - C w)| = 2 * |x - C w| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 := by nlinarith
    have hf_int : IntervalIntegrable f volume a L :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le haL).2 hf_int_open
    have htrace : centerLeftTrace s C a = sSup (C '' Ioo 0 a) := by
      simp [centerLeftTrace, haPos]
    have hG : HasDerivWithinAt
        (fun u => ∫ w in u..L, f w)
        (-(2 * (x - sSup (C '' Ioo 0 a)))) (Iic a) a := by
      exact intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_left hf_int
        hf_meas.aestronglyMeasurable.stronglyMeasurableAtFilter hlimFTC
    have hlin : HasDerivWithinAt (fun ε => a + ε * v) v (Icc (0 : ℝ) 1) 0 := by
      have hlin' : HasDerivAt (fun ε : ℝ => a + ε * v) v 0 := by
        simpa [add_comm, mul_comm] using
          (((hasDerivAt_id (0 : ℝ)).mul_const v).add_const a)
      exact hlin'.hasDerivWithinAt
    have hmaps : MapsTo (fun ε => a + ε * v) (Icc (0 : ℝ) 1) (Iic a) := by
      intro ε hε
      simp only [mem_Iic]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.1 hv]
    have hcomp := HasDerivWithinAt.comp_of_eq (0 : ℝ) hG hlin hmaps (by simp)
    simpa [Function.comp_def, f, htrace] using hcomp

end SKUpper

end
