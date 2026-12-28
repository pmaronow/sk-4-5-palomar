module
public import LowerFlankControl

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

theorem bootstrap_selfOverlap {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hsmall : 6*t^32 ≤ v) (p : ℕ) (hp : 1 ≤ p)
    (F : FlankControl D v (t^32) (t^29) (ENNReal.ofReal (t^(32*p)))) (q : Level) :
    let B := max 5 (2/v)
    (∫ ω, (‖x D q ω‖^2)^p ∂law D) ≤ (2*B*max (q:ℝ) (t^32)/t^3)^p := by
  let P := law D
  let h := t^32
  let B := max 5 (2/v)
  let u := max (q:ℝ) h
  let H := B*u/t^3
  have hB : 5 ≤ B := le_max_left _ _
  have hB' : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 5).trans hB
  have hU : 0 ≤ u := q.prop.1.trans (le_max_left _ _)
  have hUh : h ≤ u := le_max_right _ _
  have hH : h ≤ H := by
    apply (le_div_iff₀ (pow_pos ht 3)).mpr
    exact (mul_le_of_le_one_right (pow_nonneg ht.le 32) (pow_le_one₀ ht.le ht₁)).trans
      (hUh.trans (le_mul_of_one_le_left hU hB'))
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hTail : P.real {ω | H < ‖x D q ω‖^2} ≤ t^(32*p) := by
    by_cases hq : (q:ℝ) ≤ v-3*h
    · have hle : (q:ℝ)+3*h+t^29 ≤ H := by
        apply (le_div_iff₀ (pow_pos ht 3)).mpr
        rw [add_mul]
        have hpow : t^29*t^3 = h := by rw [← pow_add]
        rw [hpow]
        calc
          _ ≤ ((q:ℝ)+3*h)+h := by
            have hnon : 0 ≤ (q:ℝ)+3*h := add_nonneg q.prop.1 (by dsimp [h]; positivity)
            exact add_le_add (mul_le_of_le_one_right hnon (pow_le_one₀ ht.le ht₁)) le_rfl
          _ ≤ 5*u := by linarith only [le_max_left (q:ℝ) h,hUh]
          _ ≤ _ := mul_le_mul_of_nonneg_right hB hU
      have hs := (measure_mono (fun ω hw => lt_of_le_of_lt hle hw :
        {ω : Point D | H < ‖x D q ω‖^2} ⊆ {ω | (q:ℝ)+3*h+t^29 < ‖x D q ω‖^2})).trans
        (later_selfOverlap_tail hN hβ hρ F (pow_nonneg ht.le 32) q hq)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
        (ENNReal.toReal_ofReal (pow_nonneg ht.le _))
    · have h₁ : 1 ≤ H := by
        have hvq : v/2 ≤ u := (by linarith only [lt_of_not_ge hq,hsmall] : v/2 ≤ (q:ℝ)).trans
          (le_max_left _ _)
        apply (le_div_iff₀ (pow_pos ht 3)).mpr
        rw [one_mul]
        calc
          _ ≤ 1 := pow_le_one₀ ht.le ht₁
          _ = (2/v)*(v/2) := by field_simp
          _ ≤ _ := mul_le_mul (le_max_right _ _) hvq (half_pos hv).le (zero_le_one.trans hB')
      have hs : {ω : Point D | H < ‖x D q ω‖^2} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hw =>
        (not_lt.mpr ((pow_le_one₀ (norm_nonneg _) (meanNorm D q ω)).trans h₁)) hw
      rw [hs,measureReal_empty]
      positivity
  have hPow : H^p+t^(32*p) ≤ (2*H)^p := by
    rw [pow_mul t 32 p,mul_pow]
    have h₁ := pow_le_pow_left₀ (pow_nonneg ht.le 32) hH p
    have h₂ : (2:ℝ) ≤ 2^p := by simpa only [pow_one] using
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hp)
    calc
      _ ≤ 2*H^p := by linarith only [h₁]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg ((pow_nonneg ht.le 32).trans hH) _)
  have hBnd (ω : Point D) : ‖x D q ω‖^2 ∈ Icc 0 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (meanNorm D q ω)⟩
  have h := LowerTruncation.bounded_power_le_of_tail ((xMeas hN hρ q).norm.pow_const 2)
    hBnd ((pow_nonneg ht.le 32).trans hH) hTail p
  refine h.trans (hPow.trans_eq ?_)
  change (2*(B*u/t^3))^p = (2*B*u/t^3)^p
  congr 1
  ring

theorem bootstrap_realPath {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v t d : ℝ} (hv : 0 < v) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hsmall : 6*t^32 ≤ v) (hhd : t^32 ≤ d) (hd : d+t^32 ≤ 1) (p : ℕ) (hp : 1 ≤ p)
    (F : FlankControl D v (t^32) (t^29) (ENNReal.ofReal (t^(32*p))))
    (z : ℝ) (hz : z ∈ Icc 0 (d+t^32)) :
    let B := max 5 (2/v)
    (∫ ω, (‖realPath D z ω‖^2)^p ∂law D) ≤ (4*B*d/t^3)^p := by
  let B := max 5 (2/v)
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 5).trans (le_max_left _ _)
  let a : Level := ⟨z,⟨hz.1,hz.2.trans hd⟩⟩
  have ha : realPath D z = x D a := by
    unfold realPath
    rw [projIcc_of_mem zero_le_one a.prop]
  rw [ha]
  change (∫ ω, (‖x D a ω‖^2)^p ∂law D) ≤ (4*B*d/t^3)^p
  refine (bootstrap_selfOverlap hN hβ hρ hv ht ht₁ hsmall p hp F a).trans ?_
  have hu : max (a:ℝ) (t^32) ≤ 2*d := max_le
    (by change z ≤ 2*d; linarith only [hz.2,hhd])
    (by linarith only [pow_nonneg ht.le 32,hhd])
  have hn : 0 ≤ 2*B*max (a:ℝ) (t^32)/t^3 := by positivity
  apply pow_le_pow_left₀ hn
  apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le 3)
  nlinarith only [mul_nonneg hB (sub_nonneg.mpr hu)]

end
end SKSharp.Path
