module
public import SKUpper.Route.Marked.SingleSeparateCurrentGrouping

@[expose] public section
noncomputable section
open scoped BigOperators

namespace SKUpper.Route

private theorem prod_replace_factor {ι : Type} [DecidableEq ι] (C : Finset ι) (i : ι) (hi : i ∈ C)
    (e : ι → ℝ) (x : ℝ) :
    (∏ j ∈ C, if i = j then x else e j) = (∏ j ∈ C.erase i, e j) * x := by
  calc
    _ = (∏ j ∈ C.erase i, if i = j then x else e j) * (if i = i then x else e i) :=
      (Finset.prod_erase_mul _ _ hi).symm
    _ = _ := by
      rw [ite_eq_left rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      exact ite_eq_right (Finset.ne_of_mem_erase hj).symm

theorem currentChildWeight_eq_replacedFactors {ι : Type} [DecidableEq ι]
    (C : Finset ι) (e : ι → ℝ) (m f₀ f₁ : ℝ) (s t : Option ι)
    (hs : ∀ i, s = some i → i ∈ C) (ht : ∀ i, t = some i → i ∈ C)
    (different : s = none ∨ s ≠ t)
    (emptyLeft : s = none → f₀ = 1) (emptyRight : t = none → f₁ = 1) :
    (∏ i ∈ C, if s = some i then f₀ else if t = some i then f₁ else e i) *
      ((if s = none then m else 1) * (if t = none then m else 1)) =
      currentChildWeight C e m s t * f₀ * f₁ := by
  cases s with
  | none =>
    have f₀one := emptyLeft rfl
    cases t with
    | none => simp [currentChildWeight, f₀one, emptyRight rfl, pow_two, mul_comm]
    | some j =>
      simp only [show ∀ k : ι, none ≠ some k from fun k => (Option.some_ne_none k).symm,ite_false, Option.some.injEq, ite_true, Option.some_ne_none,
        currentChildWeight, f₀one, mul_one]
      rw [prod_replace_factor C j (ht j rfl) e f₁]
      ring
  | some i =>
    cases t with
    | none =>
      simp only [show ∀ k : ι, none ≠ some k from fun k => (Option.some_ne_none k).symm,ite_false, Option.some.injEq, ite_true, Option.some_ne_none,
        currentChildWeight, emptyRight rfl, one_mul, mul_one]
      rw [prod_replace_factor C i (hs i rfl) e f₀]
      ring
    | some j =>
      have ne : i ≠ j := fun hij =>
        (different.resolve_left (Option.some_ne_none i)) (congrArg some hij)
      simp only [Option.some.injEq, Option.some_ne_none, ite_false, mul_one, currentChildWeight]
      rw [prod_replace_factor C i (hs i rfl) (fun k => if j = k then f₁ else e k) f₀]
      rw [prod_replace_factor (C.erase i) j (Finset.mem_erase.mpr ⟨ne.symm, ht j rfl⟩) e f₁]
      ring

end SKUpper.Route
