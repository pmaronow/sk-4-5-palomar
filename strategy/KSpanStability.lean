module
public import KTrialStability
public import Separation

@[expose] public section

open MeasureTheory Set SKUpper HexagonPaper
open scoped Classical

namespace SKSharp
noncomputable section

open Scalar

variable {β R r K v : ℝ} {D : Trial} {J : Core β}

theorem TrialScalarControl.curvature_span (h : TrialScalarControl D J R r K v)
    (hK : 0 ≤ K) {a b H : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ Icc J.a J.c)
    (ha : clock D D.profile a ∈ Icc J.a J.c) (hb : clock D D.profile b ∈ Icc J.a J.c)
    (hmean : ∀ z ∈ Icc a b, |realMean D D.profile z-z| ≤ H)
    {u : ℝ} (hu : u ∈ Icc (clock D D.profile a) (clock D D.profile b)) :
    |curvature (scalarSpeed D) (imageProfile D) u| ≤ K*(R+H) := by
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc hab (clockCont D D.profile).continuousOn hu
  exact (h.curvature_core z (hi hz) ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hmean z hz) R) hK)

theorem multiplier_sub_le_of_curvature_le (hβ : 1 < β) (hβD : D.β = β) (hn : 2 ≤ D.N)
    {a b H : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (hbound : ∀ u ∈ Icc a b, |curvature (scalarSpeed D) (imageProfile D) u| ≤ H) :
    |imageMultiplier D b - imageMultiplier D a| ≤ H*(b-a) := by
  have hspeed := speedBounds D hn
  rw [hβD] at hspeed
  obtain ⟨_,heq⟩ := (actualCurvatureCurvatureInterval β hβ (scalarSpeed D) hspeed
    (imageProfile D)).2 ⟨a,ha⟩ ⟨b,hb⟩ hab
  change imageMultiplier D b - imageMultiplier D a = (scalarSpeed D)^2*
    (∫ u in a..b, actualScalarCurvatureSource (scalarSpeed D) (imageProfile D) u) at heq
  rw [heq,← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H) ?_).trans_eq ?_
  · intro u hu
    rw [uIoc_of_le hab] at hu
    rw [Real.norm_eq_abs]
    exact hbound u (Ioc_subset_Icc_self hu)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]

theorem TrialScalarControl.multiplier_span (h : TrialScalarControl D J R r K v)
    (hβ : 1 < β) (hβD : D.β = β) (hn : 2 ≤ D.N) (hK : 0 ≤ K)
    {a b H : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ Icc J.a J.c)
    (ha : clock D D.profile a ∈ Icc J.a J.c) (hb : clock D D.profile b ∈ Icc J.a J.c)
    (hmean : ∀ z ∈ Icc a b, |realMean D D.profile z-z| ≤ H)
    {u : ℝ} (hu : u ∈ Icc (clock D D.profile a) (clock D D.profile b)) :
    |imageMultiplier D u - imageMultiplier D (clock D D.profile a)| ≤
      K*(R+H)*(u-clock D D.profile a) := by
  have hcore : Icc J.a J.c ⊆ Icc (0:ℝ) 1 := J.inside.trans Ioo_subset_Icc_self
  have hru : u ∈ Icc J.a J.c := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  exact multiplier_sub_le_of_curvature_le hβ hβD hn (hcore ha) (hcore hru) hu.1
    (fun y hy => h.curvature_span hK hab hi ha hb hmean ⟨hy.1,hy.2.trans hu.2⟩)

namespace LowerFork

theorem retained_scalar_span {L η : ℝ} {m : ℕ} {t : Fin m → ℝ}
    (d : Tiling J t L) (h : TrialScalarControl D J R r K v)
    (hβ : 1 < β) (hβD : D.β = β) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ) (hK : 0 ≤ K)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hR : R ≤ r)
    (hη : Real.sqrt (3*r) ≤ η) {i : Fin m} (hi : i ∈ retainedSet D J t L r η)
    {x : ℝ} (hx : x ∈ Icc (t i) (t i+L)) (j : ℕ) (hshift : 2*shift r j ≤ η) :
    ∀ u ∈ Icc (clock D D.profile x) (clock D D.profile (x+2*shift r j)),
      |curvature (scalarSpeed D) (imageProfile D) u| ≤ 101*K*width r j ∧
      |imageMultiplier D u - imageMultiplier D (clock D D.profile x)| ≤
        303*K*width r j*shift r j := by
  let s := shift r j
  let w := width r j
  let a : ℝ := 2^(16*(j+1)^2)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha0 := zero_lt_one.trans_le ha
  have hs : 0 < s := by unfold s shift; positivity
  have hw : 0 < w := mul_pos hr ha0
  have hwr : r ≤ w := le_mul_of_one_le_right hr.le ha
  have hform : s = 1024*r*a^2 := by
    unfold s shift a
    rw [← pow_mul]
    congr 2
    ring
  have hwidth : 200*w ≤ s := by
    rw [hform]
    change 200*(r*a) ≤ 1024*r*a^2
    nlinarith only [mul_nonneg hr.le ha0.le,
      mul_nonneg (mul_nonneg hr.le ha0.le) (sub_nonneg.mpr ha)]
  have hmargin : 100*w ≤ η := by linarith only [hwidth,hshift,hs]
  have hη0 := (Real.sqrt_nonneg _).trans hη
  have hx' : x ∈ Icc (J.a+2*η) (J.c-2*η) := (Finset.mem_filter.mp hi).2.1 hx
  have hmean := (retained_separation d hρ hr hr₁ hη hi hx j hshift).2.2
  have hxc : x ≤ x+2*s := by linarith only [hs]
  have hp : ∀ z ∈ Icc x (x+2*s), z ∈ Icc (J.a+η) (J.c-η) := by
    intro z hz
    exact ⟨by linarith only [hx'.1,hz.1,hη0],by linarith only [hx'.2,hz.2,hshift]⟩
  have hclock (z : ℝ) (hz : z ∈ Icc x (x+2*s)) : |clock D D.profile z-z| ≤ 100*w :=
    (clock_sub_le D hρ z).trans (hmean z hz)
  have hcore (z : ℝ) (hz : z ∈ Icc x (x+2*s)) : clock D D.profile z ∈ Icc J.a J.c := by
    have hh := abs_le.mp (hclock z hz)
    exact ⟨by linarith only [(hp z hz).1,hh.1,hmargin],
      by linarith only [(hp z hz).2,hh.2,hmargin]⟩
  have hspan : Icc x (x+2*s) ⊆ Icc J.a J.c := fun z hz =>
    ⟨by linarith only [(hp z hz).1,hη0],by linarith only [(hp z hz).2,hη0]⟩
  have hleft := hcore x (left_mem_Icc.mpr hxc)
  have hright := hcore (x+2*s) (right_mem_Icc.mpr hxc)
  have hgap : clock D D.profile (x+2*s) - clock D D.profile x ≤ 3*s := by
    have hl := (abs_le.mp (hclock x (left_mem_Icc.mpr hxc))).1
    have hr' := (abs_le.mp (hclock (x+2*s) (right_mem_Icc.mpr hxc))).2
    linarith only [hl,hr',hwidth]
  have hconst : K*(R+100*w) ≤ 101*K*w := by
    calc
      _ ≤ K*(w+100*w) := mul_le_mul_of_nonneg_left (add_le_add_left (hR.trans hwr) _) hK
      _ = _ := by ring
  intro u hu
  have hcu := h.curvature_span hK hxc hspan hleft hright hmean hu
  have hmu := h.multiplier_span hβ hβD hn hK hxc hspan hleft hright hmean hu
  refine ⟨hcu.trans hconst,hmu.trans ?_⟩
  refine (mul_le_mul hconst (show u-clock D D.profile x ≤ 3*s by linarith only [hu.2,hgap])
    (sub_nonneg.mpr hu.1) (by positivity)).trans_eq ?_
  ring

end LowerFork

end
end SKSharp
