module
public import CurvatureControl
public import LowerSharp
public import Prepared

@[expose] public section

open MeasureTheory Set SKUpper HexagonPaper QuantitativeFollowup
namespace SKSharp
noncomputable section

open Scalar

variable {β l L r K H : ℝ} {D : Trial}

theorem cellRegularity (hβ : 1 < β) (hb : D.β = β)
    (hn : 2 ≤ D.N) (hρ : D.ρ = r^2) (hr : 0 < r) (hk : 2 ≤ K)
    (hh : 0 < H) (hK : 300000*(1+H) ≤ K) (hL : 24*K^2*r ≤ L)
    (hi : halo l L ⊆ Ioo (0:ℝ) 1)
    (hc : ContinuousOn (Paper.parisiCDF (imageProfile D)) (Icc (0:ℝ) 1))
    (hg : ∀ x ∈ Icc l (l+L), |realMean D D.profile x-x| ≤ r)
    (ha : ∃ a b : ℝ, ∀ u ∈ halo l L,
      |curvature (scalarSpeed D) (imageProfile D) u - (a+b*(u-l))| ≤ H*r)
    (c : ℝ) :
    ContinuousOn (clockError D) (Icc l (l+L)) ∧
    CellDerivativeBounds (scalarError D) (scalarSlope D) (clock D D.profile) l L r K
      (K*(r+cellAbs l L (fun x => scalarError D x+c)/L^3)) ∧
    ∀ x ∈ Icc l (l+L), |scalarError D (clock D D.profile x)+clockError D x| ≤ K*r^3 := by
  have ht : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hk' : 0 < K := by linarith
  have htube : K*r ≤ L/2 := by
    have : 2*K ≤ 24*K^2 := by nlinarith
    linarith only [hL,mul_le_mul_of_nonneg_right this hr.le]
  have hlo : 0 < L := lt_of_lt_of_le (by positivity) hL
  let I := Icc (l-K*r) (l+L+K*r)
  have hsub : I ⊆ halo l L := Icc_subset_Icc (by linarith) (by linarith)
  have hdy (x : ℝ) (hx : x ∈ Icc l (l+L)) : |clock D D.profile x-x| ≤ K*r := by
    rw [clock,add_sub_cancel_left,abs_mul,abs_of_nonneg (blendRange D ht).1]
    exact mul_le_mul ((blendRange D ht).2.le.trans (by linarith)) (hg x hx)
      (abs_nonneg _) hk'.le
  have hmap : MapsTo (clock D D.profile) (Icc l (l+L)) I := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hdy x hx)
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hd := speedBounds D hn
  rw [hb] at hd
  have hg' := (actualCurvatureActualSpeedJets β hβ _ hd (imageProfile D)).2.2.2.2
  have hgam (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (scalarVarianceGamma (scalarSpeed D) (imageProfile D))
        (scalarVarianceK (scalarSpeed D) (imageProfile D) x) x :=
    (hg' x (Ioo_subset_Icc_self (hi (hsub hx)))).2.hasDerivAt
      (Icc_mem_nhds (hi (hsub hx)).1 (hi (hsub hx)).2)
  have hcur := ((actualCurvatureRightCurvatureTrace_of_deps actualCurvatureCurvatureInterval
    β hβ _ hd (imageProfile D)).2 hc).2.2.2
  refine ⟨?_,⟨hdy,?_,?_⟩,?_⟩
  · have hcont : Continuous (realMean D D.profile) :=
      continuous_vectorMeanOverlapReal D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    have hc' : ContinuousOn (scalarVarianceGamma (scalarSpeed D) (imageProfile D)) I :=
      fun x hx => (hgam x hx).continuousAt.continuousWithinAt
    exact hcont.continuousOn.sub (hc'.comp (clockCont _ _).continuousOn hmap)
  · intro x hx
    exact (hgam x hx).sub (hasDerivAt_id' x)
  · intro x hx y hy
    have hder (z : ℝ) (hz : z ∈ I) :
        HasDerivWithinAt (scalarSlope D) (curvature (scalarSpeed D) (imageProfile D) z) I z :=
      ((hcur _ (hi (hsub hz))).sub_const 1).hasDerivWithinAt
    have hbound (z : ℝ) (hz : z ∈ I) :
        ‖curvature (scalarSpeed D) (imageProfile D) z‖ ≤
        K*(r+cellAbs l L (fun x => scalarError D x+c)/L^3) := by
      rw [Real.norm_eq_abs]
      have h0 := cellAbs_nonneg (l := l) hlo.le (fun x => scalarError D x+c)
      exact (curvatureControl hβ hd hc hlo hi hr hh ha c z (hsub hz)).trans
        (mul_le_mul_of_nonneg_right hK (by positivity))
    simpa only [Real.norm_eq_abs] using
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hx hy
  · intro x hx
    exact (residualControl D hn hr hρ (hg x hx)).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))

end
end SKSharp
