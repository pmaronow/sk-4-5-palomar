module

public import SKPortable.SignedRectangles
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SKPortable.W.K_II_signed_reverse_selectors_d641c089fe1f

theorem main : SKPortable.ReverseSelectorProductVariationStatement := by
  classical
  intro α ρ β _ _ _ μ hμ rank hrank n m b w p hb hp hw hint hbound
  let q : α × ρ → β := p ∘ Prod.fst
  have hq : Measurable q := hp.comp measurable_fst
  let d : Fin n → Fin m → α × ρ → ℝ≥0∞ := fun i j z => ‖b i z.1 * w i j z‖ₑ
  let a : Fin n → α → ℝ≥0∞ := fun i x => ‖b i x‖ₑ
  have hd (i : Fin n) (j : Fin m) : AEMeasurable (d i j) (μ.prod rank) := by
    exact (hint i j).enorm.aemeasurable
  have hvar (i : Fin n) (j : Fin m) :
      (((μ.prod rank).withDensityᵥ (fun z => b i z.1 * w i j z)).map q).variation ≤
        ((μ.prod rank).withDensity (d i j)).map q := by
    calc
      _ ≤ (((μ.prod rank).withDensityᵥ (fun z => b i z.1 * w i j z)).variation).map q :=
        VectorMeasure.variation_map_le
      _ = ((μ.prod rank).withDensity (d i j)).map q := by
        rw [Measure.variation_withDensityᵥ (hint i j)]
  have hparent (i : Fin n) :
      (∑ j, ((μ.prod rank).withDensity (d i j)).map q) ≤
        (μ.withDensity (a i)).map p := by
    apply Measure.le_iff.2
    intro s hs
    have hu : MeasurableSet (p ⁻¹' s) := hp hs
    have hv : MeasurableSet (q ⁻¹' s) := hq hs
    have hEval :
        (∑ j, ((μ.prod rank).withDensity (d i j)).map q) s =
          ∑ j, ∫⁻ z in q ⁻¹' s, d i j z ∂μ.prod rank := by
      rw [Measure.finsetSum_apply Finset.univ (fun j =>
        ((μ.prod rank).withDensity (d i j)).map q) s]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Measure.map_apply hq hs, withDensity_apply _ hv]
    have hRhs :
        ((μ.withDensity (a i)).map p) s = ∫⁻ x in p ⁻¹' s, a i x ∂μ := by
      rw [Measure.map_apply hp hs, withDensity_apply _ hu]
    rw [hEval, hRhs]
    have hset : q ⁻¹' s = (p ⁻¹' s) ×ˢ (Set.univ : Set ρ) := by
      ext z
      simp [q]
    rw [hset]
    have hfub (j : Fin m) :
        ∫⁻ z in (p ⁻¹' s) ×ˢ (Set.univ : Set ρ), d i j z ∂μ.prod rank =
          ∫⁻ x in p ⁻¹' s, ∫⁻ r, d i j (x, r) ∂rank ∂μ := by
      rw [setLIntegral_prod (d i j) ((hd i j).mono_measure Measure.restrict_le_self)]
      simp
    have hsum :
        (∑ j, ∫⁻ x in p ⁻¹' s, ∫⁻ r, d i j (x, r) ∂rank ∂μ) =
          ∫⁻ x in p ⁻¹' s, (∑ j, ∫⁻ r, d i j (x, r) ∂rank) ∂μ := by
      rw [lintegral_finsetSum' (μ := μ.restrict (p ⁻¹' s))
        (Finset.univ : Finset (Fin m))]
      · intro j hj
        exact ((hd i j).lintegral_prod_right').mono_measure Measure.restrict_le_self
    calc
      (∑ j, ∫⁻ z in (p ⁻¹' s) ×ˢ (Set.univ : Set ρ), d i j z ∂μ.prod rank) =
          ∑ j, ∫⁻ x in p ⁻¹' s, ∫⁻ r, d i j (x, r) ∂rank ∂μ := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hfub j
      _ = ∫⁻ x in p ⁻¹' s, (∑ j, ∫⁻ r, d i j (x, r) ∂rank) ∂μ := hsum
      _ ≤ ∫⁻ x in p ⁻¹' s, a i x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (hbound i)] with x hx
        dsimp [d, a] at *
        have hweights :
            (∑ j, ∫⁻ r, ‖w i j (x, r)‖ₑ ∂rank) ≤ 1 := by
          simpa only [← Real.norm_eq_abs, ofReal_norm] using hx
        have hpoint (j : Fin m) (r : ρ) :
            ‖b i x * w i j (x, r)‖ₑ = ‖b i x‖ₑ * ‖w i j (x, r)‖ₑ := by
          simp only [← ofReal_norm, Real.norm_eq_abs, abs_mul,
            ENNReal.ofReal_mul (abs_nonneg _)]
        have hfactor (j : Fin m) :
            ∫⁻ r, ‖b i x * w i j (x, r)‖ₑ ∂rank =
              ‖b i x‖ₑ * ∫⁻ r, ‖w i j (x, r)‖ₑ ∂rank := by
          calc
            _ = ∫⁻ r, ‖b i x‖ₑ * ‖w i j (x, r)‖ₑ ∂rank := by
              apply lintegral_congr
              exact hpoint j
            _ = _ := lintegral_const_mul'' _
              (((hw i j).comp (by fun_prop : Measurable fun r : ρ => (x, r))).aemeasurable.enorm)
        calc
          (∑ j, ∫⁻ r, ‖b i x * w i j (x, r)‖ₑ ∂rank) =
              ∑ j, ‖b i x‖ₑ * ∫⁻ r, ‖w i j (x, r)‖ₑ ∂rank := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hfactor j
          _ = ‖b i x‖ₑ * ∑ j, ∫⁻ r, ‖w i j (x, r)‖ₑ ∂rank := by
            rw [← Finset.mul_sum]
          _ ≤ ‖b i x‖ₑ * 1 := by gcongr
          _ = ‖b i x‖ₑ := by simp
  calc
    (∑ i, ∑ j,
        (((μ.prod rank).withDensityᵥ (fun z => b i z.1 * w i j z)).map q).variation) ≤
      ∑ i, ∑ j, ((μ.prod rank).withDensity (d i j)).map q := by
        gcongr with i j
        exact hvar i j
    _ ≤ ∑ i, (μ.withDensity (a i)).map p :=
      Finset.sum_le_sum fun i _ => hparent i
    _ = (∑ i, SKPortable.absoluteDensity μ (b i)).map p := by
      rw [Measure.map_finset_sum' hp.aemeasurable]
      apply Finset.sum_congr rfl
      intro i hi
      have heq : μ.withDensity (a i) = SKPortable.absoluteDensity μ (b i) := by
        have hfun : a i = fun x => ENNReal.ofReal |b i x| := by
          funext x
          dsimp [a]
          simp only [← Real.norm_eq_abs, ofReal_norm]
        simp [SKPortable.absoluteDensity, hfun]
      exact congrArg (fun ν : Measure α => ν.map p) heq

end SKPortable.W.K_II_signed_reverse_selectors_d641c089fe1f
