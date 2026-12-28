module
public import SX.Short.Statements.Mask
public import UEarlyHeightParts
public import UClippedPhysical
public import UCoarsePrice
public import UShortMeanLists
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper

private theorem clip_rho_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.D.ρ := by
  have hO : x.D.ρ = x.ρ := x.time.2.2.1
  have hρ0 : 0 ≤ x.D.ρ := by
    rw [hO]
    exact le_trans (sq_nonneg _) x.hρ
  rcases hρ0.lt_or_eq with h | h
  · exact h
  · have hA : (16:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
    rw [← h, zero_div] at hA
    norm_num at hA

private theorem clip_moment {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    MomentTrial x.D := by
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [x.time.2.1]
    exact s.beta
  exact ⟨hN, hβ, clip_rho_pos x, (SKUpper.Marked.trialPenalizedSlopeV4.1 x.D _ x.penalty).2⟩

private theorem clip_piece_le_base {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (m : ℕ) : x.piece m ≤ x.η₀ :=
  (SKSharp.UpperFlank.shortMeanSelected_dom (x.slice m) x.r x.A x.d m).trans
    Measure.restrict_le_self

private theorem clip_piece_le_cdf {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (m : ℕ) : x.piece m ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) := by
  have hsub : x.η₀ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    x.geometry.2.2.2.2.2.1.trans (Measure.restrict_mono (fun q hq => hq.1.1) le_rfl)
  exact (clip_piece_le_base x m).trans hsub

public theorem ShortMaskClip : SKSharp.ShortMaskClipStatement := by
  intro s n x P V C k hV hNear hPrim m _hm hcover hcut
  obtain ⟨hNear1, hHeight⟩ := hNear
  obtain ⟨hI, -⟩ := hcut
  have hD : MomentTrial x.D := clip_moment x
  have hclock : VarianceClockGeometry x.D := x.geometry.2.1
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hA : (16:ℝ) ≤ x.A := x.geometry.1
  have hA0 : 0 < x.A := lt_of_lt_of_le (by norm_num) hA
  have hρ : 0 < x.D.ρ := clip_rho_pos x
  have hv : 0 < x.v := Geometry.bandValue_pos x.D x.i
  have hy : 0 < x.y m := lt_min (pow_pos two_pos m) (div_pos hv (Real.sqrt_pos.2 hρ))
  have hb : 0 < x.b₀ * (2:ℝ)^m :=
    mul_pos (mul_pos hr (Real.rpow_pos_of_pos hA0 _)) (pow_pos two_pos m)
  have hξ : 0 < x.D.ρ * ((2:ℝ)^m)^2 := mul_pos hρ (pow_pos (pow_pos two_pos m) 2)
  have hτ : 0 < x.tau m := by
    unfold SKSharp.ShortCase.tau SKSharp.ShortCase.ratio
    exact mul_pos (mul_pos (mul_pos (pow_pos hr 3) (Real.rpow_pos_of_pos hA0 _))
      (Real.rpow_pos_of_pos hy _)) (pow_pos (div_pos (pow_pos two_pos m) hy) 2)
  have hG : 0 ≤ s.K.far := (s.K.positive.2.2.1).le
  have hPart : x.piece m ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    clip_piece_le_cdf x m
  have hAll : ∀ᵐ q ∂x.piece m, (varianceMap x.D q : ℝ) ≤ s.K.far * bandValue x.D.s x.i := by
    filter_upwards [hcover] with q hq
    have hmem := hq.1.1
    obtain ⟨p, hp, hEq⟩ := hmem
    rw [← hEq]
    exact hp.2
  have key := SKSharp.UpperFlank.actual_clippedHeight_price x.D hD hclock x.i hV hb hξ hNear1
    hHeight P hPrim.bv hPart hcover hG hAll hI hτ x.H
  have hfin : IsFiniteMeasure (x.piece m) := by
    have := x.finiteBase
    exact isFiniteMeasure_of_le x.η₀ (clip_piece_le_base x m)
  have hInt : Integrable (clippedPhysicalVarianceAt x.D (x.H^2)) (x.piece m) := by
    apply Integrable.of_bound
      (SKSharp.clippedPhysicalVariance_measurable x.D (x.H^2)).aestronglyMeasurable (x.H^2)
    exact .of_forall fun q => by
      simpa only [Real.norm_eq_abs] using
        SKSharp.UpperFlank.clipped_nonneg_bound x.D (sq_nonneg x.H) q
  unfold SKSharp.ShortCase.Clip
  dsimp only
  exact ⟨hInt, key⟩

end SKSharp.Short.Proofs
