module
public import LowerDoob
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Finset Set

namespace SKSharp.LowerShiftGrid
noncomputable section

theorem integral_cells {f : ℝ → ℝ} (hf : ∀ x y, IntervalIntegrable f volume x y) (a u : ℝ) (n : ℕ) :
    (∫ x in a..a+(n:ℝ)*u, f x) =
      ∫ θ in (0:ℝ)..u, ∑ i ∈ range n, f (a+θ+(i:ℝ)*u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : IntervalIntegrable f volume a (a+(n:ℝ)*u) := hf _ _
    have hB : IntervalIntegrable f volume (a+(n:ℝ)*u) (a+(n:ℝ)*u+u) := hf _ _
    have hShift (i : ℕ) : IntervalIntegrable (fun θ => f (a+θ+(i:ℝ)*u)) volume 0 u := by
      simp_rw [add_comm a (_:ℝ),add_assoc]
      exact (IntervalIntegrable.comp_add_right_iff).mpr (hf _ _)
    have hC : IntervalIntegrable (fun θ => ∑ i ∈ range n, f (a+θ+(i:ℝ)*u)) volume 0 u := by
      have hs := IntervalIntegrable.sum (range n)
        (f := fun i θ => f (a+θ+(i:ℝ)*u)) (fun i _ => hShift i)
      convert hs using 1
      funext θ
      rw [Finset.sum_apply]
    have hD := hShift n
    have hT : (∫ θ in (0:ℝ)..u, f (a+θ+(n:ℝ)*u)) =
        ∫ x in a+(n:ℝ)*u..a+(n:ℝ)*u+u, f x := by
      convert intervalIntegral.integral_comp_add_right f (a+(n:ℝ)*u) (a := (0:ℝ)) (b := u) using 1 <;>
        first | congr 1; funext x; congr 1; ring | ring_nf
    have he : a + ((n+1:ℕ):ℝ)*u = a+(n:ℝ)*u+u := by push_cast; ring
    rw [he,← intervalIntegral.integral_add_adjacent_intervals hA hB,ih,← hT]
    simp_rw [sum_range_succ]
    exact (intervalIntegral.integral_add hC hD).symm

theorem interval_le_phase {f : ℝ → ℝ} (hf : ∀ x y, IntervalIntegrable f volume x y) (h₀ : ∀ x, 0 ≤ f x)
    {a h u : ℝ} (hh : 0 ≤ h) (n : ℕ) (hn : h ≤ (n:ℝ)*u) :
    (∫ x in a..a+h, f x) ≤ ∫ θ in (0:ℝ)..u, ∑ i ∈ range n, f (a+θ+(i:ℝ)*u) := by
  rw [← integral_cells hf a u n]
  exact intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right hh)
    (add_le_add_right hn _) (.of_forall h₀) (hf _ _)

end
end SKSharp.LowerShiftGrid
