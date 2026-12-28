module
public import Inverse
public import LocalAffine
public import Retained

@[expose] public section

open MeasureTheory Set SKUpper HexagonPaper QuantitativeFollowup
namespace SKSharp
noncomputable section

def scalarError (D : Trial) (x : ℝ) :=
  scalarVarianceGamma (scalarSpeed D) (imageProfile D) x - x

def scalarSlope (D : Trial) (x : ℝ) :=
  scalarVarianceK (scalarSpeed D) (imageProfile D) x - 1

def clockError (D : Trial) (x : ℝ) :=
  realMean D D.profile x -
    scalarVarianceGamma (scalarSpeed D) (imageProfile D) (clock D D.profile x)

open Scalar

variable {β d l L r K : ℝ} {μ : Paper.ParisiMeasure} {D : Trial}

theorem curvatureControl (hβ : 1 < β) (hd : d ∈ Icc (β^2/2) (β^2))
    (hc : ContinuousOn (Paper.parisiCDF μ) (Icc (0:ℝ) 1))
    (hL : 0 < L) (hi : halo l L ⊆ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hk : 0 < K)
    (ha : ∃ a b : ℝ, ∀ u ∈ halo l L, |curvature d μ u - (a+b*(u-l))| ≤ K*r)
    (c : ℝ) (u : ℝ) (hu : u ∈ halo l L) :
    |curvature d μ u| ≤ 300000*(1+K)*(r+
      (∫ x in l..l+L, |scalarVarianceGamma d μ x-x+c|)/L^3) := by
  obtain ⟨a,b,he⟩ := ha
  have hcell := (halo_central l hL).trans hi
  obtain ⟨dg,df,hint⟩ := derivatives hβ hd μ
    (fun t ht => hc.continuousAt (Icc_mem_nhds (hcell ht).1 (hcell ht).2))
    hL hcell c
  have h := affineInverse _ _ _ (a := L^2*a) (b := L^2*(b*L))
    (R := L^2*(K*r)) (by positivity) dg df hint (by
      intro x hx
      have ht := he _ (halo_central l hL (segment hL.le hx))
      rw [add_sub_cancel_left] at ht
      change |L^2*curvature d μ (l+L*x) - (L^2*a + L^2*(b*L)*x)| ≤ _
      rw [mul_assoc (L^2) (b*L),mul_assoc b L,← mul_add,← mul_sub,abs_mul,abs_of_pos
        (pow_pos hL 2)]
      exact mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  let Z := ∫ x in (0:ℝ)..1, |response d μ l L c x|
  have hz : 0 ≤ Z := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => abs_nonneg _)
  have ht : (∫ x in l..l+L, |scalarVarianceGamma d μ x-x+c|) = L*Z :=
    cellChange hL (fun x => scalarVarianceGamma d μ x-x+c)
  rw [ht,show L*Z/L^3=Z/L^2 by field_simp]
  rw [abs_mul,abs_mul (L^2),abs_of_pos (pow_pos hL 2),abs_mul b L,abs_of_pos hL] at h
  have hd' : |u-l| ≤ 2*L := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
  have hb : |b*(u-l)| ≤ |b| *(2*L) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hd' (abs_nonneg _)
  have hsmall : |curvature d μ u| ≤ K*r + (|a|+|b| *(2*L)) :=
    (abs_sub_abs_le_abs_sub (curvature d μ u) (a+b*(u-l))).trans (he u hu) |>
      fun hx => (sub_le_iff_le_add.mp hx).trans
        (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl hb)))
  change L^2*|a|+L^2*(|b| *L) ≤ 100000*(Z+L^2*(K*r)) at h
  apply le_of_mul_le_mul_left _ (pow_pos hL 2)
  rw [mul_left_comm (L^2) (300000*(1+K)),mul_add (L^2) r,
    mul_div_cancel₀ _ (pow_pos hL 2).ne']
  linarith only [h,mul_le_mul_of_nonneg_left hsmall (sq_nonneg L),
    show 0 ≤ K*Z by positivity,show 0 ≤ |a| *L^2 by positivity,
    show 0 ≤ L^2*r by positivity,show 0 ≤ L^2*K*r by positivity,hz]

theorem residualControl (D : Trial) (hn : 2 ≤ D.N) (hr : 0 < r) (hρ : D.ρ = r^2)
    {x : ℝ} (hx : |realMean D D.profile x-x| ≤ r) :
    |scalarError D (clock D D.profile x) + clockError D x| ≤ 2*r^3 := by
  have ht : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hd := (speedBounds D hn).1
  have hb := D.positiveBeta
  have hs : 0 < scalarSpeed D := lt_of_lt_of_le (by positivity) hd
  have hm : 1-blend D ≤ 2*r^2 := by
    rw [blend,sub_div' hs.ne',div_le_iff₀ hs]
    have he : scalarSpeed D - incidentVariance D = D.β^2 * r^2 := by
      unfold scalarSpeed fieldSpeed
      rw [hρ]
      ring
    rw [one_mul,he]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg r)]
  rw [scalarError,clockError,show ∀ u v w : ℝ, u-v+(w-u) = w-v from fun _ _ _ => by ring]
  rw [clock,show ∀ u : ℝ, u - (x+blend D*(u-x)) = (1-blend D)*(u-x) from
    fun _ => by ring,abs_mul,abs_of_pos (sub_pos.mpr (blendRange D ht).2)]
  exact (mul_le_mul hm hx (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end SKSharp
