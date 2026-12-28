module
public import SKUpper.Statements.I.MassSlideTracesParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval
namespace SKUpper

private theorem massSlideRightTraceTendsto
    (s : ℝ) (C : ℝ → ℝ) (a : ℝ)
    (hC : IsCenter s C)
    (ha : 0 ≤ a) (hab : a < 1 - s) :
    Tendsto C (𝓝[>] a) (𝓝 (centerRightTrace s C a)) := by
  rcases hC with ⟨hmeas, hmono, hval⟩
  have hsub : Ioo a (1 - s) ⊆ Ioo 0 (1 - s) := by
    intro w hw
    exact ⟨lt_of_le_of_lt ha hw.1, hw.2⟩
  have hmono' : MonotoneOn C (Ioo a (1 - s)) := hmono.mono hsub
  have hnonempty : (Ioo a (1 - s)).Nonempty := by
    refine ⟨(a + (1 - s)) / 2, ?_⟩
    constructor <;> linarith
  have hbounded : BddBelow (C '' Ioo a (1 - s)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact (hval w (hsub hw)).1
  have ht := hmono'.tendsto_nhdsWithin_Ioo_right hnonempty hbounded
  simpa [centerRightTrace, hab] using ht

public theorem massSlideTracesRightSlideTrace_of_deps :
    MassSlideTracesRightSlideTraceStatement := by
  intro s C hs hC x a v hx ha hv hav
  by_cases hv0 : v = 0
  · subst v
    have heq : (fun ε : ℝ => ∫ w in (a + ε * (0 : ℝ))..(1 - s),
        2 * (x - C w)) = fun _ => ∫ w in a..(1 - s), 2 * (x - C w) := by
      funext ε
      simp
    rw [heq]
    simpa using (hasDerivWithinAt_const (c := ∫ w in a..(1 - s), 2 * (x - C w))
      (s := Icc (0 : ℝ) 1) (x := 0) :
      HasDerivWithinAt (fun _ : ℝ => ∫ w in a..(1 - s), 2 * (x - C w))
        0 (Icc (0 : ℝ) 1) 0)
  · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have ha0 : 0 ≤ a := ha.1
    have hab : a < 1 - s := by linarith
    let f : ℝ → ℝ := fun w => 2 * (x - C w)
    let g : ℝ → ℝ := fun w => 2 * (x - max 0 (min 1 (C w)))
    have hCmeas : Measurable C := hC.1
    have hfg : EqOn f g (Ioo a (1 - s)) := by
      intro w hw
      have hw' : w ∈ Ioo 0 (1 - s) :=
        ⟨lt_of_le_of_lt ha0 hw.1, hw.2⟩
      have hc := hC.2.2 w hw'
      simp [f, g, max_eq_right hc.1, min_eq_right hc.2]
    have hgmeas : Measurable g := by
      dsimp [g]
      exact measurable_const.mul
        (measurable_const.sub (measurable_const.max (measurable_const.min hCmeas)))
    have hgint : IntervalIntegrable g volume a (1 - s) := by
      rw [intervalIntegrable_iff, uIoc_of_le (le_of_lt hab)]
      apply Measure.integrableOn_of_bounded (M := 2) measure_Ioc_lt_top.ne
        hgmeas.aestronglyMeasurable
      filter_upwards [] with w
      have hclamp : max 0 (min 1 (C w)) ∈ Icc (0 : ℝ) 1 := by
        simp
      have hx' : x ∈ Icc (0 : ℝ) 1 := hx
      have hdiff : |x - max 0 (min 1 (C w))| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx'.1, hx'.2, hclamp.1, hclamp.2]
      dsimp [g]
      calc
        |2 * (x - max 0 (min 1 (C w)))| = 2 * |x - max 0 (min 1 (C w))| := by
          rw [abs_mul]
          norm_num
        _ ≤ 2 := by nlinarith
    have hfint : IntervalIntegrable f volume a (1 - s) := by
      apply (intervalIntegrable_congr_uIoo (μ := volume) (a := a) (b := 1 - s) ?_).mpr hgint
      intro w hw
      have hw' : w ∈ Ioo a (1 - s) := by
        simpa [uIoo_of_le (le_of_lt hab)] using hw
      exact hfg hw'
    have hfmeas : StronglyMeasurable f := by
      exact (measurable_const.mul (measurable_const.sub hCmeas)).stronglyMeasurable
    have hfAt : StronglyMeasurableAtFilter f (𝓝[Ioi a] a) :=
      hfmeas.stronglyMeasurableAtFilter
    have htrace : Tendsto C (𝓝[Ioi a] a) (𝓝 (centerRightTrace s C a)) := by
      exact massSlideRightTraceTendsto s C a hC ha0 hab
    have hlim : Tendsto f (𝓝[Ioi a] a ⊓ ae volume)
        (𝓝 (2 * (x - centerRightTrace s C a))) := by
      have hc := htrace.mono_left
        (inf_le_left : 𝓝[Ioi a] a ⊓ ae volume ≤ 𝓝[Ioi a] a)
      simpa [f] using (tendsto_const_nhds.sub hc).const_mul 2
    have hderivLower :
        HasDerivWithinAt (fun u => ∫ w in u..(1 - s), f w)
          (-(2 * (x - centerRightTrace s C a))) (Ici a) a := by
      exact intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_left
        hfint hfAt hlim
    let h : ℝ → ℝ := fun ε => a + ε * v
    have hderivH : HasDerivWithinAt h v (Icc (0 : ℝ) 1) 0 := by
      have h' : HasDerivAt (fun ε : ℝ => a + ε * v) v 0 := by
        simpa using (hasDerivAt_id 0).mul_const v |>.const_add a
      simpa [h] using h'.hasDerivWithinAt
    have hmaps : MapsTo h (Icc (0 : ℝ) 1) (Ici a) := by
      intro ε hε
      rw [mem_Ici]
      dsimp [h]
      nlinarith [mul_nonneg hε.1 hv]
    have hcomp := hderivLower.comp_of_eq 0 hderivH hmaps (by simp [h])
    have hresult : HasDerivWithinAt
        (fun ε => ∫ w in (a + ε * v)..(1 - s), f w)
        (-(2 * (x - centerRightTrace s C a)) * v) (Icc (0 : ℝ) 1) 0 := by
      change HasDerivWithinAt
        ((fun u => ∫ w in u..(1 - s), f w) ∘ h)
        (-(2 * (x - centerRightTrace s C a)) * v) (Icc (0 : ℝ) 1) 0
      exact hcomp
    simpa [f, centerRightTrace, hab] using hresult

end SKUpper
