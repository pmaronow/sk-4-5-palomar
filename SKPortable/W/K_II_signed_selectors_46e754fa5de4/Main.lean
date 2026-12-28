module

public import SKPortable.SignedRectangles
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SKPortable.W.K_II_signed_selectors_46e754fa5de4

theorem main : SKPortable.SelectedDensityVariationSumStatement := by
  classical
  intro α β _ _ μ n m b A p B hb hp hB hA hdisj henv
  let f : Fin n → α → ℝ≥0∞ := fun i x => ‖b i x‖ₑ
  have hf_meas (i : Fin n) : AEMeasurable (f i) μ := by
    exact (hb i).aestronglyMeasurable.enorm
  have henv' : ∀ᵐ x ∂μ, (∑ i, f i x) ≤ B x := by
    simpa only [f, Real.enorm_eq_ofReal_abs] using henv
  have hlocal (i : Fin n) :
      (∑ j, (μ.withDensity (f i)).restrict (A i j)) ≤ μ.withDensity (f i) := by
    calc
      (∑ j, (μ.withDensity (f i)).restrict (A i j)) =
          (μ.withDensity (f i)).restrict (⋃ j, A i j) := by
        symm
        rw [← Measure.sum_fintype]
        exact Measure.restrict_iUnion (hdisj i) (fun j => hA i j)
      _ ≤ μ.withDensity (f i) :=
        by simpa only [Measure.restrict_univ] using
          (Measure.restrict_mono (Set.subset_univ _) (μ := μ.withDensity (f i)) le_rfl)
  have hsrc₁ :
      (∑ i, ∑ j, (μ.withDensity (f i)).restrict (A i j)) ≤
        ∑ i, μ.withDensity (f i) := by
    refine Measure.le_iff.2 fun s hs => ?_
    simp only [Measure.finsetSum_apply Finset.univ _ s]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [Measure.finsetSum_apply Finset.univ _ s] using
      (Measure.le_iff.1 (hlocal i)) s hs
  have hdens_sum :
      (∑ i, μ.withDensity (f i)) = μ.withDensity (fun x => ∑ i, f i x) := by
    apply Measure.ext
    intro s hs
    simp only [Measure.finsetSum_apply Finset.univ _ s, withDensity_apply _ hs]
    exact (lintegral_finsetSum' Finset.univ
      (fun i hi => (hf_meas i).mono_measure Measure.restrict_le_self)).symm
  have hsrc :
      (∑ i, ∑ j, (μ.withDensity (f i)).restrict (A i j)) ≤ μ.withDensity B := by
    calc
      (∑ i, ∑ j, (μ.withDensity (f i)).restrict (A i j))
          ≤ ∑ i, μ.withDensity (f i) := hsrc₁
      _ = μ.withDensity (fun x => ∑ i, f i x) := hdens_sum
      _ ≤ μ.withDensity B := withDensity_mono henv'
  have hterm (i : Fin n) (j : Fin m) :
      (((μ.withDensityᵥ (b i)).restrict (A i j)).map p).variation ≤
        ((μ.withDensity (f i)).restrict (A i j)).map p := by
    calc
      (((μ.withDensityᵥ (b i)).restrict (A i j)).map p).variation
          ≤ ((μ.withDensityᵥ (b i)).restrict (A i j)).variation.map p :=
            VectorMeasure.variation_map_le
      _ = ((μ.withDensity (f i)).restrict (A i j)).map p := by
        rw [VectorMeasure.variation_restrict (hA i j), Measure.variation_withDensityᵥ (hb i)]
  have hsum :
      (∑ i, ∑ j, (((μ.withDensityᵥ (b i)).restrict (A i j)).map p).variation) ≤
        ∑ i, ∑ j, ((μ.withDensity (f i)).restrict (A i j)).map p := by
    apply Measure.le_iff.2
    intro s hs
    simp only [Measure.finsetSum_apply Finset.univ _ s]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact Measure.le_iff.1 (hterm i j) s hs
  calc
    (∑ i, ∑ j, (((μ.withDensityᵥ (b i)).restrict (A i j)).map p).variation)
        ≤ ∑ i, ∑ j, ((μ.withDensity (f i)).restrict (A i j)).map p := hsum
    _ = ((∑ i, ∑ j, (μ.withDensity (f i)).restrict (A i j)).map p) := by
      symm
      rw [Measure.map_finset_sum (s := Finset.univ) hp.aemeasurable]
      congr 1
      funext i
      exact Measure.map_finset_sum (s := Finset.univ) hp.aemeasurable
    _ ≤ (μ.withDensity B).map p := Measure.map_mono hsrc hp

end SKPortable.W.K_II_signed_selectors_46e754fa5de4
