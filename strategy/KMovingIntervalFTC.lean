module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval Topology

namespace SKSharp.Scalar
noncomputable section

theorem intervalIntegral_eq_sub_off_finset {a b : ℝ} (hab : a ≤ b)
    (F U : ℝ → ℝ) (S : Finset ℝ) (hF : ContinuousOn F (Icc a b))
    (hU : IntervalIntegrable U volume a b)
    (hderiv : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt F (U x) x) :
    ∫ x in a..b, U x = F b-F a := by
  classical
  induction S using Finset.induction generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF
      (fun x hx => hderiv x hx (Finset.notMem_empty _)) hU
  | @insert p S hp ih =>
    by_cases h : p ∈ Ioo a b
    · have hI₁ : Icc a p ⊆ Icc a b := Icc_subset_Icc_right h.2.le
      have hI₂ : Icc p b ⊆ Icc a b := Icc_subset_Icc_left h.1.le
      have hU₁ : IntervalIntegrable U volume a p := hU.mono_set (by simpa only [uIcc_of_le hab,uIcc_of_le h.1.le] using hI₁)
      have hU₂ : IntervalIntegrable U volume p b := hU.mono_set (by simpa only [uIcc_of_le hab,uIcc_of_le h.2.le] using hI₂)
      have h₁ := ih h.1.le (hF.mono hI₁) hU₁ (fun x hx hxS =>
        hderiv x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,hxS]))
      have h₂ := ih h.2.le (hF.mono hI₂) hU₂ (fun x hx hxS =>
        hderiv x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',hxS]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hU₁ hU₂,h₁,h₂]
      ring
    · exact ih hab hF hU (fun x hx hxS =>
        hderiv x hx (by simp only [Finset.mem_insert,not_or]; exact ⟨fun he => h (he ▸ hx),hxS⟩))

theorem intervalIntegral_eq_sub_grid_limit {K : Type} {l : Filter K} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ℝ} (hab : a ≤ b) (F U : K → ℝ → ℝ) (S : K → Finset ℝ)
    (f u : ℝ → ℝ) (hF : ∀ k, ContinuousOn (F k) (Icc a b))
    (hU : ∀ k, IntervalIntegrable (U k) volume a b)
    (hderiv : ∀ k, ∀ x ∈ Ioo a b, x ∉ S k → HasDerivAt (F k) (U k x) x)
    (ha : Tendsto (fun k => F k a) l (𝓝 (f a))) (hb : Tendsto (fun k => F k b) l (𝓝 (f b)))
    {C : ℝ} (hC : ∀ k, ∀ᵐ x ∂volume.restrict (Ioc a b), ‖U k x‖ ≤ C)
    (hlim : ∀ᵐ x ∂volume.restrict (Ioc a b), Tendsto (fun k => U k x) l (𝓝 (u x))) :
    ∫ x in a..b, u x = f b-f a := by
  have hsame (k : K) : (∫ x in a..b,U k x) = F k b-F k a :=
    intervalIntegral_eq_sub_off_finset hab (F k) (U k) (S k) (hF k) (hU k) (hderiv k)
  have hI : Tendsto (fun k => ∫ x in a..b,U k x) l (𝓝 (∫ x in a..b,u x)) := by
    simp only [intervalIntegral.integral_of_le hab]
    have hM : ∀ k, AEStronglyMeasurable (U k) (volume.restrict (Ioc a b)) :=
      fun k => (hU k).1.aestronglyMeasurable
    exact tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => C)
      (.of_forall hM) (.of_forall hC) (integrable_const C) hlim
  exact tendsto_nhds_unique hI (by simpa only [hsame] using hb.sub ha)

end
end SKSharp.Scalar
