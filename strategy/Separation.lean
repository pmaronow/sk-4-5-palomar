module
public import Multiscale

@[expose] public section

open Set SKUpper
open scoped Classical
namespace SKSharp.LowerFork
noncomputable section

def shift (r : ℝ) (j : ℕ) : ℝ := 1024*r*2^(32*(j+1)^2)

def width (r : ℝ) (j : ℕ) : ℝ := r*2^(16*(j+1)^2)

theorem retained_separation {β L r η : ℝ} {J : Core β} {D : Trial} {m : ℕ} {t : Fin m → ℝ}
    (d : Tiling J t L) (hρ : 0 < D.ρ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hη : Real.sqrt (3*r) ≤ η) {i : Fin m} (hi : i ∈ retainedSet D J t L r η)
    {x : ℝ} (hx : x ∈ Icc (t i) (t i+L)) (j : ℕ) (hshift : 2*shift r j ≤ η) :
    let h := shift r j
    let w := width r j
    let Δ := clock D D.profile (x+2*h) - clock D D.profile (x+h)
    h/2 ≤ Δ ∧ |blend D * w / Δ| ≤ 2 / 2^(16*(j+1)^2) ∧
      ∀ z ∈ Icc x (x+2*h), |realMean D D.profile z-z| ≤ 100*w := by
  let h := shift r j
  let w := width r j
  let a : ℝ := 2^(16*(j+1)^2)
  let Δ := clock D D.profile (x+2*h) - clock D D.profile (x+h)
  change h/2 ≤ Δ ∧ |blend D * w / Δ| ≤ 2/a ∧
    ∀ z ∈ Icc x (x+2*h), |realMean D D.profile z-z| ≤ 100*w
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  have ha2 : 1 ≤ a^2 := one_le_pow₀ ha
  have hh : 0 < h := by unfold h shift; positivity
  have hw : 0 < w := mul_pos hr ha'
  have hform : h = 1024*r*a^2 := by
    unfold h shift a
    rw [← pow_mul]
    congr 2
    ring
  have hη' := (Real.sqrt_nonneg _).trans hη
  have hx' : x ∈ Icc (J.a+2*η) (J.c-2*η) :=
    (Finset.mem_filter.mp hi).2.1 hx
  have hmean (z : ℝ) (hz : z ∈ Icc x (x+2*h)) : |realMean D D.profile z-z| ≤ 100*w := by
    have hbuf : z ∈ Icc (J.a+η) (J.c-η) :=
      ⟨by linarith only [hz.1,hx'.1,hη'],by linarith only [hz.2,hx'.2,hshift]⟩
    have hdist : Packing.distance (t i) L z ≤ 2*h := by
      unfold Packing.distance
      exact max_le (by positivity)
        (max_le (by linarith only [hz.1,hx.1,hh]) (by linarith only [hz.2,hx.2]))
    have hrad : 1+Packing.distance (t i) L z/r ≤ 2500*a^2 := calc
      _ ≤ 1+(2*h)/r := add_le_add le_rfl (div_le_div_of_nonneg_right hdist hr.le)
      _ = 1+2048*a^2 := by
        rw [hform]
        field_simp
        ring
      _ ≤ _ := by linarith only [ha2]
    have hroot : Real.sqrt (1+Packing.distance (t i) L z/r) ≤ 50*a := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, hrad.trans_eq (by ring)⟩
    exact (retained_multiscale d hρ hr hr₁ hη hi hbuf).trans
      ((mul_le_mul_of_nonneg_left hroot (by positivity)).trans_eq (by
        change 2*r*(50*a) = 100*(r*a)
        ring))
  have hclock (z : ℝ) (hz : z ∈ Icc x (x+2*h)) : |clock D D.profile z-z| ≤ 100*w := by
    rw [clock,add_sub_cancel_left,abs_mul,abs_of_nonneg (blendRange D hρ).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (blendRange D hρ).2.le).trans (hmean z hz)
  have hright := abs_le.mp (hclock (x+2*h) ⟨by linarith,le_rfl⟩)
  have hleft := abs_le.mp (hclock (x+h) ⟨by linarith,by linarith⟩)
  have hgap : Δ ≥ h-200*w := by unfold Δ; linarith only [hright.1,hleft.2]
  have hm : 200*w ≤ h/2 := by
    rw [hform]
    change 200*(r*a) ≤ (1024*r*a^2)/2
    nlinarith only [mul_nonneg (mul_nonneg hr.le ha'.le) (sub_nonneg.mpr ha),
      mul_nonneg hr.le ha'.le]
  have hsep : h/2 ≤ Δ := by linarith only [hgap,hm]
  have hΔ := (by positivity : 0 < h/2).trans_le hsep
  have hcoef : a*w ≤ Δ := by
    calc
      _ ≤ h/2 := by
        rw [hform]
        change a*(r*a) ≤ (1024*r*a^2)/2
        nlinarith only [mul_nonneg hr.le (sq_nonneg a)]
      _ ≤ _ := hsep
  refine ⟨hsep,?_,hmean⟩
  rw [abs_div,abs_mul,abs_of_nonneg (blendRange D hρ).1,abs_of_pos hw,abs_of_pos hΔ]
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left hw.le (blendRange D hρ).2.le)
    hΔ.le).trans ?_
  apply (div_le_div_iff₀ hΔ ha').mpr
  linarith only [hcoef,hΔ]

end
end SKSharp.LowerFork
