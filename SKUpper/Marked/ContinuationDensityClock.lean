module
public import SKUpper.Marked.ContinuationAnalytic
public import QuantitativePaper.VectorBrownianFiltration
public import QuantitativePaper.VectorBrownianIncrements

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SKUpper

open FourPapersCommon QuantitativePaper

def retimedBrownianPast {m : ℕ} (r : Fin m → ℝ≥0) (w : VectorBrownianSample m) :
    Fin m → ℝ≥0 → ℝ :=
  fun i s => Paper.canonicalBrownian (min s (r i)) (w i)

def retimedBrownianIncrement {m : ℕ} (r t : Fin m → ℝ≥0) (w : VectorBrownianSample m) :
    Fin m → ℝ :=
  fun i => Paper.canonicalBrownian (t i) (w i) - Paper.canonicalBrownian (r i) (w i)

def retimedBrownianFresh {m : ℕ} (r t : Fin m → ℝ≥0) (w : VectorBrownianSample m) :
    Fin m → ℝ :=
  fun i => Paper.canonicalBrownian (t i - r i) (w i)

@[fun_prop] theorem measurable_retimedBrownianPast {m : ℕ} (r : Fin m → ℝ≥0) :
    Measurable (retimedBrownianPast r) :=
  Measurable.of_eval fun i => Measurable.of_eval fun _s =>
    (Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)

@[fun_prop] theorem measurable_retimedBrownianIncrement {m : ℕ} (r t : Fin m → ℝ≥0) :
    Measurable (retimedBrownianIncrement r t) :=
  Measurable.of_eval fun i =>
    ((Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)).comp
      (measurable_pi_apply i)

@[fun_prop] theorem measurable_retimedBrownianFresh {m : ℕ} (r t : Fin m → ℝ≥0) :
    Measurable (retimedBrownianFresh r t) :=
  Measurable.of_eval fun i =>
    (Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i)

theorem indepFun_retimedBrownianPast_increment {m : ℕ} (r t : Fin m → ℝ≥0)
    (hrt : r ≤ t) :
    IndepFun (retimedBrownianPast r) (retimedBrownianIncrement r t) (vectorBrownianMeasure m) := by
  apply IndepFun.symm
  unfold vectorBrownianMeasure retimedBrownianPast retimedBrownianIncrement
  apply indepFun_finiteProduct
    (fun _ : Fin m => Paper.canonicalBrownianMeasure)
    (fun i w => Paper.canonicalBrownian (t i) w - Paper.canonicalBrownian (r i) w)
    (fun i w s => Paper.canonicalBrownian (min s (r i)) w)
  · intro i
    exact (Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)
  · intro i
    exact Measurable.of_eval fun _s => Paper.measurable_canonicalBrownian _
  · intro i
    let f : (Iic (r i) → ℝ) → ℝ≥0 → ℝ := fun y s => y ⟨min s (r i), min_le_right _ _⟩
    have hf : Measurable f := Measurable.of_eval fun s => measurable_pi_apply _
    exact (indep_scalarBrownian_increment_past (r i) (t i) (hrt i)).comp measurable_id hf

theorem map_retimedBrownianIncrement_eq_fresh {m : ℕ} (r t : Fin m → ℝ≥0)
    (hrt : r ≤ t) :
    (vectorBrownianMeasure m).map (retimedBrownianIncrement r t) =
      (vectorBrownianMeasure m).map (retimedBrownianFresh r t) := by
  unfold vectorBrownianMeasure retimedBrownianIncrement retimedBrownianFresh
  rw [Measure.pi_map_pi (f := fun i w => Paper.canonicalBrownian (t i) w - Paper.canonicalBrownian (r i) w) (fun i => ((Paper.measurable_canonicalBrownian (t i)).sub
      (Paper.measurable_canonicalBrownian (r i))).aemeasurable),
    Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (t i - r i)).aemeasurable)]
  congr with i
  have h₁ := (FRSB.hasLaw_scaledBrownian_increment 1 (r i) (t i) (hrt i)).map_eq
  have h₂ := (FRSB.hasLaw_scaledBrownian 1 (t i-r i)).map_eq
  simp only [one_mul, one_pow, Real.toNNReal_coe] at h₁ h₂
  rw [h₁, h₂]
  congr 1

theorem lintegral_retimedBrownian_step {m : ℕ} (r t : Fin m → ℝ≥0) (hrt : r ≤ t)
    (F : (Fin m → ℝ≥0 → ℝ) × (Fin m → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (retimedBrownianPast r w, retimedBrownianIncrement r t w) ∂vectorBrownianMeasure m) =
      ∫⁻ p, ∫⁻ w, F (p,retimedBrownianFresh r t w) ∂vectorBrownianMeasure m
        ∂(vectorBrownianMeasure m).map (retimedBrownianPast r) := by
  let P := vectorBrownianMeasure m
  have hp := measurable_retimedBrownianPast r
  have hi := measurable_retimedBrownianIncrement r t
  have hf := measurable_retimedBrownianFresh r t
  let _ : IsProbabilityMeasure (P.map (retimedBrownianPast r)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (P.map (retimedBrownianFresh r t)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [← lintegral_map hF (hp.prodMk hi),
    (indepFun_retimedBrownianPast_increment r t hrt).map_prod_eq_prod_map_map
      hp.aemeasurable hi.aemeasurable, map_retimedBrownianIncrement_eq_fresh r t hrt,
    lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro p
  exact lintegral_map (hF.comp (measurable_const.prodMk measurable_id)) hf

end SKUpper
