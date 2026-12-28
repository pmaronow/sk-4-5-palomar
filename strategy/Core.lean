module
public import Mathlib
public import FRSB.FullSupport
public import FRSB.SupportMomentSmooth
public import QuantitativeFollowup.ScalarRootDensityMeasure

@[expose] public section

open MeasureTheory Set FRSB QuantitativeFollowup
namespace SKSharp
noncomputable section

def equilibrium (β : ℝ) := Paper.parisiCDF (parisiMinimizer β 0)

def smoothPart (β : ℝ) := momentQuotient β (parisiMinimizer β 0)

def density (β q : ℝ) := parisiSmoothDensity β (parisiMinimizer β 0) q

structure Core (β : ℝ) where
  q : ℝ
  a : ℝ
  c : ℝ
  k : ℝ
  H : ℝ
  top : q ∈ Ioo (0:ℝ) 1
  support : parisiSupport (parisiMinimizer β 0) = Icc 0 q
  start : 0 < a
  width : a < c
  interior : c < q
  positive : 0 < k
  bound : 0 < H
  lower : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y → k*(y-x) ≤ equilibrium β y - equilibrium β x
  mass : 0 < equilibrium β a
  lip : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |equilibrium β y - equilibrium β x| ≤ H*|y-x|
  taylor : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y →
    |equilibrium β y - (equilibrium β x + density β q x*(y-x))| ≤ H*(y-x)^2

variable {β q x y : ℝ}

theorem secantDensity (hβ : 0 < β) (hq : q ∈ Ioo (0:ℝ) 1)
    (hs : parisiSupport (parisiMinimizer β 0) = Icc 0 q)
    (hx : 0 ≤ x) (hy : y ≤ q) (hxy : x < y) :
    ∃ z ∈ Ioo x y, smoothPart β y - smoothPart β x = density β q z * (y-x) := by
  have hc := (moments_contDiffOn_on_support_interval β hβ.ne' _
    (isParisiMinimizer_selected β 0) q hq.1 hq.2.le hs).2
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope (smoothPart β) (density β q) hxy
    (hc.continuousOn.mono (Icc_subset_Icc hx hy)) (by
      intro t ht
      have hlt := hx.trans_lt ht.1
      have hgt := ht.2.trans_le hy
      exact (smoothCDFDensity_hasDerivWithinAt _ _ hc t ⟨hlt.le,hgt.le⟩).hasDerivAt
        (Icc_mem_nhds hlt hgt))
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hxy).ne').mp h).symm⟩

theorem hasCore (hβ : 1 < β) : Nonempty (Core β) := by
  have hb := zero_lt_one.trans hβ
  obtain ⟨q,hq,hs⟩ := selected_minimizer_full_support β hβ
  have hmin := isParisiMinimizer_selected β 0
  obtain ⟨z,T,hz,hT,hZ⟩ := scalar_minimizer_cdf_linear_lower β hb _ hmin q hq hs
  have h₀ : 0 < density β q 0 :=
    pos_of_mul_pos_right (hz.trans_le (scalar_root_density_ge_linear_slope β hb _ hmin
      q hq hs z T hT hZ)) hb.le
  obtain ⟨A,hA⟩ := (moments_contDiffOn_on_support_interval β hb.ne' _ hmin q hq.1
    hq.2.le hs).2.exists_lipschitzOnWith (by simp) (convex_Icc 0 q) isCompact_Icc
  obtain ⟨B,hB⟩ := (parisiSmoothDensity_regular_of_support_interval β hb.ne' _ hmin q hq.1
    hq.2.le hs).1.exists_lipschitzOnWith (by simp) (convex_Icc 0 q) isCompact_Icc
  let k := density β q 0 / 2
  let H := 1+(A:ℝ)+(B:ℝ)
  let c := min T (k/H)
  let a := c/2
  have hk : 0 < k := half_pos h₀
  have hH : 0 < H := by unfold H; positivity
  have hc : 0 < c := lt_min hT.1 (div_pos hk hH)
  have hcT : c ≤ T := min_le_left _ _
  have hcq := hcT.trans_lt hT.2
  have ha : 0 < a := half_pos hc
  have hac : a < c := half_lt_self hc
  have hJ : Icc a c ⊆ Ico (0:ℝ) q := fun _ ht => ⟨ha.le.trans ht.1,ht.2.trans_lt hcq⟩
  have hu := hJ.trans Ico_subset_Icc_self
  have he (t : ℝ) (ht : t ∈ Icc a c) : equilibrium β t = smoothPart β t :=
    parisiCDF_eq_momentQuotient_on_support_interval β hb.ne' _ hmin q hq.1 hq.2.le hs t (hJ ht)
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) q) (y : ℝ) (hy : y ∈ Icc (0:ℝ) q) (hxy : x ≤ y) :
      |density β q y - density β q x| ≤ H*(y-x) := by
    have h := hB.dist_le_mul y hy x hx
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (sub_nonneg.mpr hxy))
  have hm (t : ℝ) (ht : t ∈ Icc a c) : k ≤ density β q t := by
    have ht' := hu ht
    have h := hd 0 ⟨le_rfl,hq.1.le⟩ t ht' ht'.1
    have ht₀ := (le_div_iff₀ hH).mp (ht.2.trans (min_le_right T (k/H)))
    unfold k at *
    linarith only [(abs_le.mp h).1,ht₀]
  refine ⟨⟨q,a,c,k,H,hq,hs,ha,hac,hcq,hk,hH,?_,?_,?_,?_⟩⟩
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hlt
    · simp
    obtain ⟨t,ht,h⟩ := secantDensity hb hq hs (hu hx).1 (hu hy).2 hlt
    rw [he _ hx,he _ hy,h]
    exact mul_le_mul_of_nonneg_right (hm t ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩)
      (sub_nonneg.mpr hlt.le)
  · exact pos_of_mul_pos_right ((mul_pos hz ha).trans_le
      (hZ a ⟨ha.le,hac.le.trans hcT⟩)) hb.le
  · intro x hx y hy
    rw [he _ hx,he _ hy]
    have h := hA.dist_le_mul y (hu hy) x (hu hx)
    rw [Real.dist_eq,Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by unfold H; linarith [(B.property)]) (abs_nonneg _))
  · intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hlt
    · simp
    obtain ⟨t,ht,h⟩ := secantDensity hb hq hs (hu hx).1 (hu hy).2 hlt
    have hd' := hd x (hu hx) t ⟨(hu hx).1.trans ht.1.le,ht.2.le.trans (hu hy).2⟩ ht.1.le
    rw [he _ hx,he _ hy,← sub_sub,h,← sub_mul,abs_mul,abs_of_pos (sub_pos.mpr hlt),sq,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd'.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub ht.2.le le_rfl) hH.le)) (sub_nonneg.mpr hlt.le)

end
end SKSharp
