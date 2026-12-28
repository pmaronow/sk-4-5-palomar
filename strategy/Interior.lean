module
public import Tiles

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp

theorem interior_card {β L η : ℝ} {J : Core β} {m : ℕ} {t : Fin m → ℝ}
    (d : Tiling J t L) (hη : 0 < η) (hsmall : 4096*η < J.c-J.a) :
    32*(Finset.univ.filter (fun i => ¬ Icc (t i) (t i+L) ⊆
      Icc (J.a+2*η) (J.c-2*η))).card < m := by
  let bad : Finset (Fin m) := Finset.univ.filter (fun i => ¬ Icc (t i) (t i+L) ⊆
    Icc (J.a+2*η) (J.c-2*η))
  let start (i : Fin m) := if t i < J.a+2*η then t i-L else t i+L
  let flank (i : Fin m) := Ioc (start i) (start i+L)
  have hL := d.length
  have contained (i : Fin m) : flank i ⊆ Ioc (t i-L) (t i+2*L) := by
    by_cases hi : t i < J.a+2*η
    · simp only [flank, start, ite_eq_left hi]
      exact Ioc_subset_Ioc le_rfl (by linarith)
    · simp only [flank, start, ite_eq_right hi]
      exact Ioc_subset_Ioc (by linarith) (by linarith)
  have separated : PairwiseDisjoint (↑bad : Set (Fin m)) flank := by
    intro i _ j _ hij
    exact (d.separate hij).mono (contained i) (contained j)
  have covered : (⋃ i ∈ bad, flank i) ⊆
      Ioc J.a (J.a+2*η) ∪ Ioc (J.c-2*η) J.c := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    have hleft := (d.inside i (left_mem_Icc.mpr (by linarith))).1
    have hright := (d.inside i (right_mem_Icc.mpr (by linarith))).2
    by_cases hl : t i < J.a+2*η
    · left
      simp only [flank, start, ite_eq_left hl] at hx
      exact Ioc_subset_Ioc hleft (by linarith) hx
    · right
      have hr : J.c-2*η < t i+L := by
        by_contra! h
        exact (Finset.mem_filter.mp hi).2 (Icc_subset_Icc (le_of_not_gt hl) h)
      simp only [flank, start, ite_eq_right hl] at hx
      exact Ioc_subset_Ioc hr.le (by linarith) hx
  have pieces : volume.real (⋃ i ∈ bad, flank i) = (bad.card : ℝ)*L := by
    rw [measureReal_biUnion_finset separated (fun _ _ => measurableSet_Ioc)
      (fun _ _ => by simp [flank, Real.volume_Ioc])]
    simp [flank, Real.volume_real_Ioc, max_eq_left hL.le]
  have mass := measureReal_mono (μ := volume) covered
    (measure_union_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have strips := measureReal_union_le (μ := volume) (Ioc J.a (J.a+2*η)) (Ioc (J.c-2*η) J.c)
  rw [pieces] at mass
  rw [Real.volume_real_Ioc_of_le (by linarith), Real.volume_real_Ioc_of_le (by linarith)] at strips
  change 32*bad.card < m
  have count : (32:ℝ)*(bad.card:ℝ) < m := by
    apply (mul_lt_mul_iff_of_pos_right hL).mp
    rw [mul_assoc]
    linarith [d.cover]
  exact_mod_cast count

end SKSharp
