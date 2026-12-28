module
public import SX.Errors.Statements.Run

public section
open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.CompactTree Scalar

theorem errInside_of_support (h : ErrInsideSupportStatement) : ErrInsideStatement := by
  intro D p hw X u v x hu hv P hp hP C hc f hf
  let _ := hw.mass
  let Z := C * errWeight D p P.length
  have hz : 0 ≤ Z := mul_nonneg hc (hw.nonneg _)
  let g := fun U => if |f U| ≤ Z then f U else 0
  have he : chooseChildren (errWeights D) x p P f = chooseChildren (errWeights D) x p P g := by
    apply h X _ p u v x hu hv P hp
    intro U hU hL
    exact (ite_eq_left (show |f U| ≤ Z by unfold Z; rw [← hL]; exact hf U hU)).symm
  have hg (U : CompactForest X) (_ : U.size ≤ P.size+2) : ‖g U‖ ≤ Z := by
    unfold g
    split_ifs with H
    · exact (Real.norm_eq_abs _).trans_le H
    · simpa only [norm_zero] using hz
  rw [he, ← Real.norm_eq_abs]
  refine (CompactForest.choose_bound _ hw.bound hz x p P g hg).trans
    (mul_le_mul_of_nonneg_right ?_ hz)
  have hh : (P.size:ℝ) ≤ 10 := by exact_mod_cast hP
  nlinarith only [sq_nonneg ((P.size:ℝ)), pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2]

theorem errRootStep_of_parts (inside : ErrInsideStatement) (birth : ErrBirthStatement) :
    ErrRootStepStatement := by
  intro D p hw X u v x hu hv P hp hP C hc f hf
  have hi := inside D p hw X u v x hu hv P hp hP C hc (fun U => f (.fork p U)) hf
  obtain ⟨hn, hb⟩ := birth D p hw X u v x hu hv P hp hP
  let a := (errWeights D).left p - (P.length:ℝ)*(errWeights D).right p
  have ht : |a * f (.fork p (.cons (twig x) P))| ≤ 11*(C * errWeight D p P.length) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hf _ hn) (abs_nonneg a)).trans ?_
    rw [mul_left_comm, mul_left_comm (11:ℝ)]
    exact mul_le_mul_of_nonneg_left hb hc
  rw [choose, Ioo_self, Measure.restrict_empty, integral_zero_measure, sub_zero]
  refine (abs_add_le _ _).trans ((add_le_add hi ht).trans ?_)
  rw [← add_mul, mul_assoc (512:ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hc (hw.nonneg _))

theorem errRootRun_of_step (step : ErrRootStepStatement) : ErrRootRunStatement := by
  intro D p hw X u v xs
  induction xs with
  | nil =>
    intro _ P hp hP C _ f hf
    simpa only [run, List.length_nil, pow_zero, one_mul] using
      hf P hp (by simpa using hP) (by simp)
  | cons x xs ih =>
    intro hx P hp hP C hc f hf
    have h := hx x List.mem_cons_self
    rw [List.length_cons] at hP
    rw [run, List.length_cons, pow_succ', mul_assoc (512:ℝ)]
    refine step D p hw X u v x h.1 h.2 P hp (by omega) _ (by positivity) _ ?_
    intro U hu
    refine ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) U hu.1
      (by have := hu.2.2; omega) C hc f ?_
    intro V hv hV hL
    apply hf V hv hV
    rw [hL, hu.2.1, Multiset.add_cons, ← Multiset.cons_coe, Multiset.cons_add]

end
end SKSharp
