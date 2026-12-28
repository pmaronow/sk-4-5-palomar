module
public import ShortThermalForkAlgebra
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

private theorem prod_twoMarked (a b : Fin 5) (hab : a ≠ b) (f : Fin 5 → ℝ) :
    (∏ k, if k = a ∨ k = b then f k else 1) = f a * f b := by
  rw [← Finset.prod_filter, show (Finset.univ : Finset (Fin 5)).filter (fun k => k = a ∨ k = b) =
      {a,b} by ext k; simp, Finset.prod_pair hab]

omit [MeasurableSingletonClass S] [Finite S] in
theorem forkProduct_monomial (P : Fin 5 → Measure (S × S)) [∀ k, IsProbabilityMeasure (P k)]
    (e s : S → ℝ) (a b c d : Fin 5) (hab : a ≠ b) (hcd : c ≠ d)
    (m n : ℝ) (R : Fin 5 → ℝ)
    (he : ∀ k, (∫ w, e w.2 ∂P k) = m) (hs : ∀ k, (∫ w, s w.1 ∂P k) = n)
    (hR : ∀ k, (∫ w, e w.2*s w.1 ∂P k) = m*n+R k) :
    (∫ z : Fin 5 → S × S, e (z a).2 * e (z b).2 * (s (z c).1 * s (z d).1) ∂Measure.pi P) =
      ∏ k, if k=a ∨ k=b then (if k=c ∨ k=d then m*n+R k else m) else (if k=c ∨ k=d then n else 1) := by
  let f (k : Fin 5) (w : S × S) :=
    (if k=a ∨ k=b then e w.2 else 1) * (if k=c ∨ k=d then s w.1 else 1)
  calc
    _ = ∫ z : Fin 5 → S × S, ∏ k, f k (z k) ∂Measure.pi P := by
      apply integral_congr_ae
      filter_upwards with z
      unfold f
      rw [Finset.prod_mul_distrib, prod_twoMarked a b hab, prod_twoMarked c d hcd]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod f]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases h₁ : k=a ∨ k=b <;> by_cases h₂ : k=c ∨ k=d
      · simpa only [f, h₁,h₂,ite_true] using hR k
      · simpa only [f, h₁,h₂,ite_true,ite_false,mul_one] using he k
      · simpa only [f, h₁,h₂,ite_true,ite_false,one_mul] using hs k
      · simp only [f,h₁,h₂,ite_false,one_mul,integral_const,probReal_univ,smul_eq_mul]

omit [MeasurableSingletonClass S] [Finite S] in
theorem forkProduct_twoMarginals (P : Fin 5 → Measure (S × S)) [∀ k, IsProbabilityMeasure (P k)]
    (s : S → ℝ) {c d : Fin 5} (hcd : c ≠ d) (n : ℝ)
    (hs : ∀ k, (∫ w, s w.1 ∂P k) = n) :
    (∫ z : Fin 5 → S × S, s (z c).1 * s (z d).1 ∂Measure.pi P) = n*n := by
  let f (k : Fin 5) (w : S × S) := if k=c ∨ k=d then s w.1 else 1
  calc
    _ = ∫ z : Fin 5 → S × S, ∏ k, f k (z k) ∂Measure.pi P := by
      apply integral_congr_ae
      filter_upwards with z
      exact (prod_twoMarked c d hcd (fun k => s (z k).1)).symm
    _ = ∏ k, if k=c ∨ k=d then n else 1 := by
      rw [integral_fintype_prod_eq_prod f]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k=c ∨ k=d
      · simpa only [f, hk, ite_true] using hs k
      · simp only [f,hk,ite_false,integral_const,probReal_univ,smul_eq_mul]
        norm_num
    _ = _ := prod_twoMarked c d hcd (fun _ => n)

set_option maxHeartbeats 1100000 in

theorem forkProduct_coordinateResponse (P : Fin 5 → Measure (S × S)) [∀ k, IsProbabilityMeasure (P k)]
    (e s : S → ℝ) (a b : Fin 5) (hab : a ≠ b) (m n g : ℝ) (R : Fin 5 → ℝ)
    (he : ∀ k, (∫ w, e w.2 ∂P k) = m) (hs : ∀ k, (∫ w, s w.1 ∂P k) = n)
    (hR : ∀ k, (∫ w, e w.2*s w.1 ∂P k) = m*n+R k) :
    (∫ z : Fin 5 → S × S, (e (z a).2*e (z b).2-g) *
      ((s (z 0).1-s (z 3).1)*s (z 2).1) ∂Measure.pi P) =
      (m*n+(if (2:Fin 5)=a ∨ (2:Fin 5)=b then R 2 else 0)) *
        ((if (0:Fin 5)=a ∨ (0:Fin 5)=b then R 0 else 0) -
          (if (3:Fin 5)=a ∨ (3:Fin 5)=b then R 3 else 0)) := by
  let Q := Measure.pi P
  let U (z : Fin 5 → S × S) := e (z a).2*e (z b).2
  let F₀ (z : Fin 5 → S × S) := s (z 0).1*s (z 2).1
  let F₃ (z : Fin 5 → S × S) := s (z 3).1*s (z 2).1
  have h₀ : (∫ z, F₀ z ∂Q) = n*n := forkProduct_twoMarginals P s (by decide) n hs
  have h₃ : (∫ z, F₃ z ∂Q) = n*n := forkProduct_twoMarginals P s (by decide) n hs
  have k₀ := forkProduct_monomial P e s a b 0 2 hab (by decide) m n R he hs hR
  have k₃ := forkProduct_monomial P e s a b 3 2 hab (by decide) m n R he hs hR
  change (∫ z, U z*F₀ z ∂Q) = _ at k₀
  change (∫ z, U z*F₃ z ∂Q) = _ at k₃
  have changeForm :
      (∫ z : Fin 5 → S × S, (e (z a).2*e (z b).2-g) *
        ((s (z 0).1-s (z 3).1)*s (z 2).1) ∂Q) =
      ∫ z, (U z-g)*(F₀ z-F₃ z) ∂Q :=
    integral_congr_ae (.of_forall fun z => by unfold U F₀ F₃; ring)
  rw [changeForm]
  have decomp (z : Fin 5 → S × S) : (U z-g)*(F₀ z-F₃ z) =
      U z * F₀ z - U z * F₃ z - g * (F₀ z - F₃ z) := by ring
  simp_rw [decomp]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite, h₀,h₃,sub_self,mul_zero,sub_zero,k₀,k₃]
  fin_cases a <;> fin_cases b
  all_goals try contradiction
  all_goals (simp [Fin.prod_univ_succ]; ring)

end
end SKSharp.Thermal
