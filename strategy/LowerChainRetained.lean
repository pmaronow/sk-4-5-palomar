module
public import LowerChain
public import Separation

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

theorem cellDistance_le_abs {l L x z : ℝ} (hx : x ∈ Icc l (l+L)) :
    Packing.distance l L z ≤ |z-x| := by
  unfold Packing.distance
  exact max_le (abs_nonneg _) (max_le
    ((sub_le_sub_right hx.1 z).trans (neg_sub z x ▸ neg_le_abs (z-x)))
    ((sub_le_sub_left hx.2 z).trans (le_abs_self _)))

theorem retained_buffer_oscillation {β L r η u W : ℝ} {J : Core β} {D : Trial}
    {n : ℕ} {l : Fin n → ℝ} {i : Fin n} {x : ℝ}
    (d : Tiling J l L) (hρ : 0 < D.ρ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hη : Real.sqrt (3*r) ≤ η) (hi : i ∈ retainedSet D J l L r η)
    (hx : x ∈ Icc (l i) (l i+L)) (hW : r ≤ W)
    (hbuf : Icc (u-2*W) (u+2*W) ⊆ Icc (J.a+η) (J.c-η))
    (hDist : |u-x|+2*W ≤ 4096*(W^2/r)) :
    expectedSelfOverlap D (projIcc 0 1 zero_le_one (u+2*W)) -
      expectedSelfOverlap D (projIcc 0 1 zero_le_one (u-2*W)) ≤ 264*W := by
  have hW₀ : 0 < W := hr.trans_le hW
  have hb : u-2*W ≤ u+2*W := by linarith only [hW₀]
  have hDis (z : ℝ) (hz : z ∈ Icc (u-2*W) (u+2*W)) :
      Packing.distance (l i) L z ≤ 4096*(W^2/r) := by
    have hZu : |z-u| ≤ 2*W := by rw [abs_le]; constructor <;> linarith only [hz.1,hz.2]
    exact ((cellDistance_le_abs hx).trans (abs_sub_le z u x)).trans
      ((add_le_add hZu le_rfl).trans (by linarith only [hDist]))
  have hbound (z : ℝ) (hz : z ∈ Icc (u-2*W) (u+2*W)) :
      |realMean D D.profile z-z| ≤ 130*W := by
    have h := retained_multiscale d hρ hr hr₁ hη hi (hbuf hz)
    have hD : 1+Packing.distance (l i) L z/r ≤ (65*(W/r))^2 := by
      have hm : 1 ≤ W/r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hW)
      have hp : 1 ≤ (W/r)^2 := one_le_pow₀ hm
      calc
        _ ≤ 1+4096*(W^2/r)/r :=
          add_le_add le_rfl (div_le_div_of_nonneg_right (hDis z hz) hr.le)
        _ = 1+4096*(W/r)^2 := by ring
        _ ≤ _ := by nlinarith only [hp]
    have hr' : Real.sqrt (1+Packing.distance (l i) L z/r) ≤ 65*(W/r) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hD⟩
    exact h.trans ((mul_le_mul_of_nonneg_left hr' (by positivity)).trans_eq (by field_simp; ring))
  have hl := abs_le.mp (hbound (u-2*W) (left_mem_Icc.mpr hb))
  have hu := abs_le.mp (hbound (u+2*W) (right_mem_Icc.mpr hb))
  change realMean D D.profile (u+2*W)-realMean D D.profile (u-2*W) ≤ _
  linarith only [hl.1,hu.2]

theorem initial_distance {r x : ℝ} (hr : 0 < r) :
    |x-x|+2*r ≤ 4096*(r^2/r) := by
  rw [sub_self,abs_zero,zero_add,pow_two,mul_div_cancel_right₀ r hr.ne']
  linarith only [hr]

theorem stage_distance {r x u : ℝ} (hr : 0 < r) (j : ℕ)
    (hu : u ∈ Icc x (x+2*LowerFork.shift r j)) :
    |u-x|+2*LowerFork.width r j ≤ 4096*(LowerFork.width r j^2/r) := by
  let a : ℝ := 2^(16*(j+1)^2)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hh : LowerFork.shift r j = 1024*r*a^2 := by
    unfold LowerFork.shift a
    rw [← pow_mul]
    congr 2
    omega
  have hw : LowerFork.width r j = r*a := rfl
  have he : (r*a)^2/r = r*a^2 := by field_simp
  rw [hw,he,abs_of_nonneg (sub_nonneg.mpr hu.1)]
  have h := hu.2
  rw [hh] at h
  nlinarith only [h,mul_nonneg (mul_nonneg hr.le (le_trans zero_le_one ha))
    (sub_nonneg.mpr ha),mul_nonneg hr.le (sq_nonneg a)]

theorem stage_width_ge {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r ≤ LowerFork.width r j :=
  le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))

theorem retained_chain {D : Trial} {β L r η u W C K : ℝ} {J : Core β}
    {n : ℕ} {l : Fin n → ℝ} {i : Fin n} {x : ℝ}
    (d : Tiling J l L) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (hρ : 0 < D.ρ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hη : Real.sqrt (3*r) ≤ η)
    (hi : i ∈ retainedSet D J l L r η) (hx : x ∈ Icc (l i) (l i+L)) (hW : r ≤ W)
    (hbuf : Icc (u-2*W) (u+2*W) ⊆ Icc (J.a+η) (J.c-η))
    (hDist : |u-x|+2*W ≤ 4096*(W^2/r))
    (hC : 0 ≤ C) (hK : 0 ≤ K) (F : WindowSupply D (u-2*W) (u+2*W) C K) :
    ∃ c : Flank.Chain D W 264, Geometry c u C K := by
  have hW₀ := hr.trans_le hW
  have hb : u-2*W ≤ u+2*W := by linarith only [hW₀]
  have hη₀ := (Real.sqrt_nonneg _).trans hη
  have h₀ : 0 ≤ u-2*W := by linarith only [(hbuf (left_mem_Icc.mpr hb)).1,J.start,hη₀]
  have h₁ : u+2*W ≤ 1 := by linarith only [(hbuf (right_mem_Icc.mpr hb)).2,J.interior,J.top.2,hη₀]
  exact chain_of_buffer hN hβ hρ hW₀ hC hK h₀ h₁ F
    (retained_buffer_oscillation d hρ hr hr₁ hη hi hx hW hbuf hDist)

end
end SKSharp.LowerChain
