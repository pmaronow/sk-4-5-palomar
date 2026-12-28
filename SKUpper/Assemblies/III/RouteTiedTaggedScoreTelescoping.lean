module
public import SKUpper.Definitions.Addresses

public section
noncomputable section

open scoped Classical BigOperators

namespace SKUpper.Route

private theorem sum_grouped_vertex {ι : Type*} {v : ℕ} (s : Finset ι)
    (owner : ι → Fin (v+1)) (value : Fin (v+1) → ℝ) :
    (∑ a ∈ s, value (owner a)) = ∑ i, ((s.filter (fun a => owner a = i)).card : ℝ) * value i := by
  have grouped := Finset.sum_fiberwise_eq_sum_filter s Finset.univ owner (fun a => value (owner a))
  simp only [Finset.mem_univ, Finset.filter_true] at grouped
  rw [← grouped]
  apply Finset.sum_congr rfl
  intro i _
  have each : (∑ a ∈ s.filter (fun a => owner a = i), value (owner a)) =
      ∑ _a ∈ s.filter (fun a => owner a = i), value i := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [each, Finset.sum_const, nsmul_eq_mul]

theorem taggedTreeScore_telescopes {v k : ℕ} (T : MarkedSkeleton v k)
    (field edgeRank : Fin (v+1) → ℝ) (spin : Fin k → ℝ) :
    (∑ i, if i ≠ 0 then field i - field (T.parent i) - edgeRank i else 0) +
      (∑ a, (spin a - field (T.terminal a))) + field 0 =
    (∑ a, spin a) -
      (∑ i, ((outgoingCount T i : ℝ) - 1) * field i) -
      (∑ i, if i ≠ 0 then edgeRank i else 0) := by
  let s := Finset.univ.filter (fun i : Fin (v+1) => i ≠ 0)
  have parent : (∑ i, if i ≠ 0 then field (T.parent i) else 0) =
      ∑ i, ((Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card : ℝ) * field i := by
    rw [← Finset.sum_filter]
    change (∑ i ∈ s, field (T.parent i)) = _
    rw [sum_grouped_vertex s T.parent field]
    simp only [s, Finset.filter_filter]
  have terminal : (∑ a, field (T.terminal a)) =
      ∑ i, ((Finset.univ.filter (fun a => T.terminal a = i)).card : ℝ) * field i :=
    sum_grouped_vertex Finset.univ T.terminal field
  have top : (∑ i, if i ≠ 0 then field i else 0) + field 0 = ∑ i, field i := by
    rw [← Finset.sum_filter]
    have hs : (Finset.univ.filter fun i : Fin (v+1) => i ≠ 0) = Finset.univ.erase 0 := by
      ext i
      simp
    rw [hs, Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  have edges : (∑ i, if i ≠ 0 then field i - field (T.parent i) - edgeRank i else 0) =
      (∑ i, if i ≠ 0 then field i else 0) -
        (∑ i, if i ≠ 0 then field (T.parent i) else 0) -
        (∑ i, if i ≠ 0 then edgeRank i else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0 <;> simp [hi]
  rw [edges, Finset.sum_sub_distrib, parent, terminal]
  simp only [outgoingCount, Nat.cast_add, sub_mul, add_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [top]

end SKUpper.Route
