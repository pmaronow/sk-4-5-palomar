module
public import Packing

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Packing
noncomputable section

theorem failure_energy (g : ℝ → ℝ) {l L r a c η z : ℝ}
    (hg : Monotone g) (hc : ContinuousOn g (Icc a c))
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 < L)
    (hl : l ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hbuffer : z ∈ Icc (a+η) (c-η)) (hη : Real.sqrt (3*r) ≤ η)
    (hfailure : 2*r*Real.sqrt (1+distance l L z/r) < |g z-z|) :
    r^3/4 ≤ ∫ y in Ioc a c, weight l L r y * (g y-y)^2 := by
  let u (y : ℝ) := 1+distance l L y/r
  let d := r*Real.sqrt (u z)
  let k := 1/(4*(u z*Real.sqrt (u z))) * d^2
  let E (y : ℝ) := weight l L r y * (g y-y)^2
  have hdist_z : distance l L z ≤ 1 :=
    max_le zero_le_one (max_le (by linarith [hl.2,hz.1]) (by linarith [hl.1,hz.2]))
  have hdist_le (y : ℝ) : distance l L y ≤ distance l L z + |y-z| := by
    have hleft : l-z ≤ distance l L z := (le_max_left _ _).trans (le_max_right _ _)
    have hright : z-(l+L) ≤ distance l L z := (le_max_right _ _).trans (le_max_right _ _)
    exact max_le (add_nonneg (distance_nonneg l L z) (abs_nonneg _))
      (max_le (by linarith [neg_abs_le (y-z)]) (by linarith [le_abs_self (y-z)]))
  have hu₁ (y : ℝ) : 1 ≤ u y :=
    le_add_of_nonneg_right (div_nonneg (distance_nonneg l L y) hr.le)
  have hu (y : ℝ) : 0 < u y := zero_lt_one.trans_le (hu₁ y)
  have hs (y : ℝ) : 0 < Real.sqrt (u y) := Real.sqrt_pos.2 (hu y)
  have hd : 0 < d := mul_pos hr (hs z)
  have hd_div : d/r = Real.sqrt (u z) := by
    dsimp [d]
    field_simp
  have hd_sq : d^2 = r*(r + distance l L z) := by
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt (hu z).le]
    dsimp [u]
    field_simp
  have hd_le : d ≤ η := by
    refine (Real.le_sqrt_of_sq_le ?_).trans hη
    rw [hd_sq]
    simpa only [mul_comm r 3] using
      mul_le_mul_of_nonneg_left (show r + distance l L z ≤ 3 by linarith) hr.le
  have hweight (y : ℝ) (hy : |y-z| ≤ d) : 1/(4*(u z*Real.sqrt (u z))) ≤ weight l L r y := by
    have hu_le : u y ≤ 2*u z := by
      have hdiv := div_le_div_of_nonneg_right
        ((hdist_le y).trans (add_le_add_right hy _)) hr.le
      rw [add_div, hd_div] at hdiv
      have hs_le := Real.sqrt_le_self_iff.mpr (Or.inr (hu₁ z))
      dsimp [u] at hdiv hs_le ⊢
      linarith
    have hs_le : Real.sqrt (u y) ≤ 2*Real.sqrt (u z) := by
      refine (Real.sqrt_le_sqrt (hu_le.trans ?_)).trans_eq (Real.sqrt_sq (by positivity))
      rw [mul_pow, Real.sq_sqrt (hu z).le]
      nlinarith only [(hu z).le]
    have hden := mul_le_mul hu_le hs_le (hs y).le (mul_nonneg zero_le_two (hu z).le)
    change 1/(4*(u z*Real.sqrt (u z))) ≤ 1/(u y*Real.sqrt (u y))
    apply one_div_le_one_div_of_le (mul_pos (hu y) (hs y))
    simpa only [show 2*u z*(2*Real.sqrt (u z)) = 4*(u z*Real.sqrt (u z)) by ring] using hden
  have hE_nonneg (y : ℝ) : 0 ≤ E y := mul_nonneg (weight_pos hr l L y).le (sq_nonneg _)
  have hE_cont : ContinuousOn E (Icc a c) :=
    (weight_continuous l L r hr).continuousOn.mul ((hc.sub continuous_id.continuousOn).pow 2)
  have hE_int : IntegrableOn E (Ioc a c) volume :=
    (hE_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hkeq : d*k = r^3/4 := by
    calc
      d*k = r^3 * (Real.sqrt (u z))^2 / (4*u z) := by
        dsimp [d,k]
        field_simp [(hu z).ne', (hs z).ne']
      _ = r^3/4 := by
        rw [Real.sq_sqrt (hu z).le]
        field_simp [(hu z).ne']
  have hintegrate (s t : ℝ) (hst : s ≤ t) (has : a ≤ s) (htc : t ≤ c)
      (hwidth : t-s = d)
      (hlocal : ∀ y ∈ Icc s t, |y-z| ≤ d ∧ d ≤ |g y-y|) :
      r^3/4 ≤ ∫ y in Ioc a c, E y := by
    have hset : Ioc s t ⊆ Ioc a c := Ioc_subset_Ioc has htc
    have hk_int : IntegrableOn (fun _ : ℝ => k) (Ioc s t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp intervalIntegrable_const
    have hmono := setIntegral_mono_on hk_int (hE_int.mono_set hset) measurableSet_Ioc
      (fun y hy => show k ≤ E y from by
        obtain ⟨hclose,hgap⟩ := hlocal y (Ioc_subset_Icc_self hy)
        have hsq := pow_le_pow_left₀ hd.le hgap 2
        rw [sq_abs] at hsq
        exact mul_le_mul (hweight y hclose) hsq (sq_nonneg _) (weight_pos hr l L y).le)
    have hk_integral : (∫ _ in Ioc s t, k) = r^3/4 := by
      rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_const,
        smul_eq_mul, hwidth, hkeq]
    rw [hk_integral] at hmono
    exact hmono.trans (setIntegral_mono_set hE_int (.of_forall hE_nonneg) hset.eventuallySubset)
  have hgap : 2*d < |g z-z| := by simpa only [d,u,mul_assoc] using hfailure
  change r^3/4 ≤ ∫ y in Ioc a c, E y
  by_cases hp : 0 ≤ g z-z
  · rw [abs_of_nonneg hp] at hgap
    refine hintegrate z (z+d) (by linarith) (by linarith [hbuffer.1])
      (by linarith [hbuffer.2]) (by ring) (fun y hy => ⟨?_,?_⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2]
    · linarith [hg hy.1, hy.2, le_abs_self (g y-y)]
  · rw [abs_of_nonpos (le_of_not_ge hp)] at hgap
    refine hintegrate (z-d) z (by linarith) (by linarith [hbuffer.1])
      (by linarith [hbuffer.2]) (by ring) (fun y hy => ⟨?_,?_⟩)
    · rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
      linarith [hy.1]
    · linarith [hg hy.2, hy.1, neg_abs_le (g y-y)]

end
end SKSharp.Packing
