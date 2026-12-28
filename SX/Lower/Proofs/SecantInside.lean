module
public import SX.Lower.Statements.Secant
public import KCommonTwigIntegral
public import KTriangleJumpUniform
public import KSpinePairWeight

namespace SKSharp.Lower.Proofs

open SKSharp.Low SKSharp.Scalar SKSharp.Thermal SKSharp.Heat.Sites SKUpper QuantitativeFollowup
open MeasureTheory Set Filter

set_option maxHeartbeats 1000000

private lemma coe_kernelLevel_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ((kernelLevel y : Paper.Overlap) : ℝ) = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩)

private lemma free_real_le_one (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (hμ : μ ∈ QuantitativePaper.scalarFloor s) (A : Set Paper.Overlap) :
    (parisiFreeMeasure μ s).real A ≤ 1 := by
  have hu : (parisiFreeMeasure μ s) univ ≤ 1 := by
    have h := congrArg (fun m : Measure Paper.Overlap => m univ)
      (root_add_parisiFreeMeasure μ s hs hμ)
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
    rw [← h]
    exact le_add_self
  have hA : (parisiFreeMeasure μ s) A ≤ 1 := (measure_mono (subset_univ A)).trans hu
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

private lemma commonTwig_weighted {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ ^ 2 ≤ B ^ 2)
    (hR : JetCaps θ R) (μ : Paper.ParisiMeasure) (t u v : Paper.Overlap)
    (htv : t ≤ v) (hvu : v ≤ u) (ν : Measure Paper.Overlap) [IsFiniteMeasure ν]
    (W : Paper.Overlap → ℝ) (hW : Continuous W) :
    ‖commonTwigCorrectionSlope θ μ t ν W u - commonTwigCorrectionSlope θ μ t ν W v‖ ≤
      ν.real (Ioc 0 t) * (∫ z in Ioi t, ‖W z‖ ∂ν) *
        (2 * jetPrice R gradientSquare * (B ^ 2 * jetRate B R hessianSquare) * ((u:ℝ) - v)) := by
  classical
  let m := ν.restrict (Ioc 0 t)
  let n := ν.restrict (Ioi t)
  let F (w : Paper.Overlap) (p : Paper.Overlap × Paper.Overlap) : ℝ :=
    W p.2 * commonTwigEndSlope θ μ p.2 w p.1
  have hArg (w : Paper.Overlap) :
      Continuous (fun p : Paper.Overlap × Paper.Overlap => (p.2, w, p.1)) := by
    fun_prop
  have hgc (w : Paper.Overlap) :
      Continuous (fun p : Paper.Overlap × Paper.Overlap => commonTwigEndSlope θ μ p.2 w p.1) := by
    have h := (continuous_commonTwigEndSlope θ hθ μ).comp (hArg w)
    exact h
  have hFc (w : Paper.Overlap) : Continuous (F w) :=
    (hW.comp continuous_snd).mul (hgc w)
  have hFi (w : Paper.Overlap) : Integrable (F w) (m.prod n) :=
    (hFc w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (w : Paper.Overlap) :
      (∫ p, F w p ∂(m.prod n)) = commonTwigCorrectionSlope θ μ t ν W w := by
    unfold commonTwigCorrectionSlope
    rw [kernelLevel_coe]
    exact integral_prod _ (hFi w)
  have hm : ∀ᵐ p ∂(m.prod n), p.1 ≤ t := by
    have hMeas : MeasurableSet {p : Paper.Overlap × Paper.Overlap | p.1 ≤ t} :=
      measurableSet_le measurable_fst measurable_const
    have ha : ∀ᵐ p ∂m, p ∈ Ioc (0 : Paper.Overlap) t := ae_restrict_mem measurableSet_Ioc
    exact Measure.ae_prod_iff_ae_ae hMeas |>.2 (ha.mono fun p hp => .of_forall fun _ => hp.2)
  have hpt (p : Paper.Overlap × Paper.Overlap) (hp : p.1 ≤ t) :
      ‖F u p - F v p‖ ≤ ‖W p.2‖ *
        (2 * jetPrice R gradientSquare * (B ^ 2 * jetRate B R hessianSquare) * ((u:ℝ) - v)) := by
    show ‖W p.2 * commonTwigEndSlope θ μ p.2 u p.1 - W p.2 * commonTwigEndSlope θ μ p.2 v p.1‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (commonTwigEndSlope_uniform_lip hθ hB hR μ p.2 v u p.1 (hp.trans htv) hvu) (norm_nonneg _)
  have hint : Integrable (fun p : Paper.Overlap × Paper.Overlap =>
      ‖W p.2‖ * (2 * jetPrice R gradientSquare * (B ^ 2 * jetRate B R hessianSquare) *
        ((u:ℝ) - v))) (m.prod n) :=
    (((hW.comp continuous_snd).norm).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod : ∫ p, ‖W p.2‖ ∂(m.prod n) = ν.real (Ioc 0 t) * ∫ z in Ioi t, ‖W z‖ ∂ν := by
    have h := integral_prod_mul (μ := m) (ν := n) (fun _ : Paper.Overlap => (1:ℝ))
      (fun z => ‖W z‖)
    have hm1 : ∫ _x, (1:ℝ) ∂m = ν.real (Ioc 0 t) := by
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, m,
        Measure.restrict_apply_univ]
    simp only [one_mul] at h
    rw [h, hm1]
  rw [← he u, ← he v, ← integral_sub (hFi u) (hFi v)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae ((hFi u).sub (hFi v)).norm hint
    (hm.mono fun p hp => hpt p hp)).trans (le_of_eq ?_)
  rw [integral_mul_const, hprod]

private lemma rowSlope_diff {θ H M Kst : ℝ} (hθ : θ ≠ 0) (μ : Paper.ParisiMeasure)
    (t b : Paper.Overlap) (htb : t ≤ b) (ν : Measure Paper.Overlap) [IsFiniteMeasure ν]
    (W : Paper.Overlap → ℝ) (hW : Continuous W)
    (hrem : ∀ z : Paper.Overlap, ‖movingKernelRemainder θ μ t b z‖ ≤ H * ((b:ℝ) - t))
    (hstep : ∀ z : Paper.Overlap, ‖movingKernelStep θ μ z‖ ≤ Kst)
    (hM : ∀ z ∈ kernelRowDomain t t b, ‖W z‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖movingKernelRowSlope θ μ t ν W b - movingKernelRowSlope θ μ t ν W t‖ ≤
      H * ((b:ℝ) - t) * (∫ z in Ioi t, ‖W z‖ ∂ν) + M * Kst * ν.real (kernelRowDomain t t b) := by
  have hWi : Integrable W ν :=
    hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [movingKernelRowSlope_sub θ hθ μ t ν W hWi htb]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact movingKernelRowRemainder_bound θ hθ μ t ν W hWi hrem
  · unfold movingKernelRowJump
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun z hz => ?_
    rw [norm_mul]
    exact mul_le_mul (hM z hz) (hstep z) (norm_nonneg _) hM0

private lemma change_bound {bl c S1 S0 K1 K0 : ℝ} (hbl0 : 0 ≤ bl) (hc0 : 0 ≤ c) :
    |(-bl) * S1 - c * K1 - ((-bl) * S0 - c * K0)| ≤ bl * |S1 - S0| + c * |K1 - K0| := by
  have e : (-bl) * S1 - c * K1 - ((-bl) * S0 - c * K0) = -(bl * (S1 - S0)) - c * (K1 - K0) := by
    ring
  rw [e, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hbl0, abs_of_nonneg hc0]

private lemma tail_bound {bl c H Kst Z e dy I νD νI L c0 : ℝ}
    (hbl1 : bl ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ c0)
    (hH : 0 ≤ H) (hKst : 0 ≤ Kst) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (he : 0 ≤ e)
    (hdy0 : 0 ≤ dy) (hdy : dy ≤ e) (hI0 : 0 ≤ I) (hI : I ≤ Z)
    (hνD0 : 0 ≤ νD) (hνD : νD ≤ e) (hνI0 : 0 ≤ νI) (hνI : νI ≤ 1) :
    bl * (H * dy * I + Z * Kst * νD) + c * (νI * I * (L * dy)) ≤
      (H + Kst + c0 * L) * (Z * e) := by
  have hT0 : 0 ≤ H * dy * I + Z * Kst * νD :=
    add_nonneg (mul_nonneg (mul_nonneg hH hdy0) hI0) (mul_nonneg (mul_nonneg hZ hKst) hνD0)
  have h1 : bl * (H * dy * I + Z * Kst * νD) ≤ H * dy * I + Z * Kst * νD :=
    mul_le_of_le_one_left hT0 hbl1
  have h2 : H * dy * I ≤ H * e * Z :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdy hH) hI hI0 (mul_nonneg hH he)
  have h3 : Z * Kst * νD ≤ Z * Kst * e :=
    mul_le_mul_of_nonneg_left hνD (mul_nonneg hZ hKst)
  have a1 : νI * I ≤ 1 * Z := mul_le_mul hνI hI hI0 zero_le_one
  have a2 : νI * I * (L * dy) ≤ 1 * Z * (L * e) :=
    mul_le_mul a1 (mul_le_mul_of_nonneg_left hdy hL) (mul_nonneg hL hdy0)
      (mul_nonneg zero_le_one hZ)
  have hX0 : 0 ≤ νI * I * (L * dy) := mul_nonneg (mul_nonneg hνI0 hI0) (mul_nonneg hL hdy0)
  have h4 : c * (νI * I * (L * dy)) ≤ c0 * (1 * Z * (L * e)) :=
    mul_le_mul hc1 a2 hX0 (le_trans hc0 hc1)
  nlinarith [h1, h2, h3, h4]

private lemma price_split (d B D k : ℕ) :
    SKSharp.Sides.price d (B + 2 * D + k) =
      SKSharp.Sides.price d B * SKSharp.Sides.price d D * SKSharp.Sides.price d D *
        2 ^ (k * (d + 1) ^ 2) := by
  unfold SKSharp.Sides.price
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

public theorem SecantInside : SKSharp.Low.SecantInsideStatement := by
  intro P H hH D B
  obtain ⟨hH0, hrate⟩ := hH
  have hβpos : (0:ℝ) < P.β := by linarith [P.hβ]
  obtain ⟨R, hR0, hRcap⟩ := windowJetCaps P.β hβpos
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      L = 2 * jetPrice R gradientSquare * (P.β ^ 2 * jetRate P.β R hessianSquare) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg (mul_nonneg zero_le_two (jetPrice_nonneg _ hR0))
      (mul_nonneg (sq_nonneg _) (jetRate_nonneg _ _ hR0))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = H + 2 * P.β ^ 4 + P.β ^ 2 / 2 * L := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ) < 2)
  refine ⟨B + 2 * D + k, ?_⟩
  intro X s x hdata hch
  obtain ⟨-, hμfl, hCM, -, -, hatomD, -⟩ := X.mass

  have hN2 : (2:ℝ) ≤ (X.D.N : ℝ) := by rw [X.hN]; exact_mod_cast X.hn
  have hN0 : (0:ℝ) < X.D.N := by linarith
  have hβD : X.D.β = P.β := X.hβ
  have hρ0 : 0 < X.D.ρ := X.ht.1
  have hρ1 : X.D.ρ < 1 := X.ht.2
  have ha1 : (1:ℝ) / 2 ≤ ((X.D.N:ℝ) - 1) / X.D.N := by
    rw [le_div_iff₀ hN0]; linarith
  have ha2 : ((X.D.N:ℝ) - 1) / X.D.N ≤ 1 := by
    rw [div_le_one hN0]; linarith
  have hspeed_eq : scalarSpeed X.D =
      P.β ^ 2 * (X.D.ρ + (1 - X.D.ρ) * (((X.D.N:ℝ) - 1) / X.D.N)) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime
    rw [hβD]; ring
  have hq_lo : (1:ℝ) / 2 ≤ X.D.ρ + (1 - X.D.ρ) * (((X.D.N:ℝ) - 1) / X.D.N) := by
    have := mul_le_mul_of_nonneg_left ha1 (by linarith : (0:ℝ) ≤ 1 - X.D.ρ)
    linarith
  have hq_hi : X.D.ρ + (1 - X.D.ρ) * (((X.D.N:ℝ) - 1) / X.D.N) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ha2 (by linarith : (0:ℝ) ≤ 1 - X.D.ρ)
    linarith
  have hsp_lo : P.β ^ 2 / 2 ≤ scalarSpeed X.D := by
    rw [hspeed_eq]
    have := mul_le_mul_of_nonneg_left hq_lo (sq_nonneg P.β)
    linarith
  have hsp_hi : scalarSpeed X.D ≤ P.β ^ 2 := by
    rw [hspeed_eq]
    have := mul_le_mul_of_nonneg_left hq_hi (sq_nonneg P.β)
    linarith
  have hsp_pos : 0 < scalarSpeed X.D := by
    have : 0 < P.β ^ 2 / 2 := div_pos (pow_pos hβpos 2) two_pos
    linarith
  have hsp_mem : scalarSpeed X.D ∈ Icc (P.β ^ 2 / 2) (P.β ^ 2) := ⟨hsp_lo, hsp_hi⟩

  have hθsq : siteScalarBeta X.D ^ 2 = scalarSpeed X.D := Real.sq_sqrt hsp_pos.le
  have hθpos : 0 < siteScalarBeta X.D := Real.sqrt_pos.2 hsp_pos
  have hθne : siteScalarBeta X.D ≠ 0 := hθpos.ne'
  have hθ2 : siteScalarBeta X.D ^ 2 ≤ P.β ^ 2 := by rw [hθsq]; exact hsp_hi
  have hθmem : siteScalarBeta X.D ^ 2 ∈ Icc (P.β ^ 2 / 2) (P.β ^ 2) := by
    rw [hθsq]; exact hsp_mem
  have hJ : JetCaps (siteScalarBeta X.D) R := hRcap _ hθpos hθmem
  have hθ4 : siteScalarBeta X.D ^ 4 ≤ P.β ^ 4 := by
    calc siteScalarBeta X.D ^ 4 = siteScalarBeta X.D ^ 2 * siteScalarBeta X.D ^ 2 := by ring
      _ ≤ P.β ^ 2 * P.β ^ 2 := mul_le_mul hθ2 hθ2 (sq_nonneg _) (sq_nonneg _)
      _ = P.β ^ 4 := by ring

  have hsI : X.D.s ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [X.D.floorRange.1], by linarith [X.D.floorRange.2]⟩
  have hstep : ∀ z : Paper.Overlap,
      ‖movingKernelStep (siteScalarBeta X.D) (imageProfile X.D) z‖ ≤ 2 * P.β ^ 4 := by
    intro z
    have hatom : ∀ q : Paper.Overlap,
        parisiFreeMeasure (imageProfile X.D) X.D.s {q} = 0 := by
      intro q
      rw [← hCM]
      exact hatomD q
    have h1 := movingKernelStep_bound_of_free_noAtom (siteScalarBeta X.D) hθne
      (imageProfile X.D) X.D.s hsI hμfl hatom z.property
    linarith

  have : IsFiniteMeasure X.secLaw :=
    inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure (imageProfile X.D) X.D.s))
  have hWc : Continuous (X.secPair s x) :=
    SKSharp.Heat.Sites.continuous_descendantPairWeight X.D X.hc X.ht.1 (X.test (row s) x) 0
      (X.secSpine s x)
  have hWint : Integrable (X.secPair s x) X.secLaw :=
    hWc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr0 : 0 ≤ X.r := (SKSharp.radius_pos (by have := X.hn; omega)).le
  have hpB0 : 0 ≤ SKSharp.Sides.price s.length B := (SKSharp.Sides.price_pos _ _).le
  have hpD0 : 0 ≤ SKSharp.Sides.price s.length D := (SKSharp.Sides.price_pos _ _).le
  obtain ⟨hσint, hσK⟩ := hdata.fresh
  have hspan := hdata.span
  have hlocal := hdata.localPair
  have hstrip := hdata.strip
  have hlater := hch.later
  unfold Sample.SecantChange
  intro y hy
  have hy' : y ∈ Ioo ((X.secCut s x : Paper.Overlap) : ℝ) ((X.secPos s x true : Paper.Overlap) : ℝ) :=
    hy
  have hyt : ((X.secCut s x : Paper.Overlap) : ℝ) < y := hy'.1
  have hyp : y < ((X.secPos s x true : Paper.Overlap) : ℝ) := hy'.2
  have hy0 : 0 ≤ y := le_trans (X.secCut s x).property.1 hyt.le
  have hy1 : y ≤ 1 := le_trans hyp.le (X.secPos s x true).property.2
  obtain ⟨b, hb⟩ : ∃ b : Paper.Overlap, b = kernelLevel y := ⟨_, rfl⟩
  have hbr : (b : ℝ) = y := by rw [hb]; exact coe_kernelLevel_of_mem hy0 hy1
  have htb : X.secCut s x ≤ b := by
    rw [← Subtype.coe_le_coe, hbr]; exact hyt.le
  have hbp : (b : ℝ) < ((X.secPos s x true : Paper.Overlap) : ℝ) := by
    rw [hbr]; exact hyp
  have hbp' : b < X.secPos s x true := Subtype.coe_lt_coe.1 hbp

  have hrem : ∀ z : Paper.Overlap, ‖movingKernelRemainder (siteScalarBeta X.D) (imageProfile X.D)
      (X.secCut s x) b z‖ ≤ H * ((b:ℝ) - (X.secCut s x : ℝ)) := by
    intro z
    rw [Real.norm_eq_abs]
    exact hrate _ hsp_mem (imageProfile X.D) _ _ z htb
  have hM : ∀ z ∈ kernelRowDomain (X.secCut s x) (X.secCut s x) b,
      ‖X.secPair s x z‖ ≤ SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) := by
    rintro z ⟨hzt, hzb⟩
    have hzt' : X.secCut s x < z := hzt
    have hzb' : z < b := hzb.2
    have hzp : z ≤ X.secPos s x true := (lt_trans hzb' hbp').le
    have hz_σ : X.secSigma z ≤ SKSharp.Sides.price s.length D * X.r := hlocal z ⟨hzt'.le, hzp⟩
    have hlat : |X.secPair s x z| ≤ SKSharp.Sides.price s.length B * X.secSigma z :=
      hlater z hzt'
    rw [Real.norm_eq_abs]
    calc |X.secPair s x z| ≤ SKSharp.Sides.price s.length B * X.secSigma z := hlat
      _ ≤ SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) :=
          mul_le_mul_of_nonneg_left hz_σ hpB0
  have hKst : 0 ≤ 2 * P.β ^ 4 := by positivity
  have hS := rowSlope_diff hθne (imageProfile X.D) (X.secCut s x) b htb X.secLaw
    (X.secPair s x) hWc hrem hstep hM
    (mul_nonneg hpB0 (mul_nonneg hpD0 hr0))
  have hK := commonTwig_weighted hθne hθ2 hJ (imageProfile X.D) (X.secCut s x) b (X.secCut s x)
    le_rfl htb X.secLaw (X.secPair s x) hWc
  rw [← hL] at hK
  rw [hbr] at hS hK
  rw [Real.norm_eq_abs] at hS hK

  have hI0 : 0 ≤ ∫ z in Ioi (X.secCut s x), ‖X.secPair s x z‖ ∂X.secLaw :=
    setIntegral_nonneg measurableSet_Ioi (fun z _ => norm_nonneg _)
  have hIbd : ∫ z in Ioi (X.secCut s x), ‖X.secPair s x z‖ ∂X.secLaw ≤
      SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) := by
    have hσ_le : ∫ z, X.secSigma z ∂X.secLaw ≤ SKSharp.Sides.price s.length D * X.r := by
      calc ∫ z, X.secSigma z ∂X.secLaw = ∫ z, |X.secSigma z| ∂X.secLaw := by
            congr 1; funext z
            exact (abs_of_nonneg (show 0 ≤ X.secSigma z from Real.sqrt_nonneg _)).symm
        _ ≤ _ := hσK
    have hle : ∫ z in Ioi (X.secCut s x), ‖X.secPair s x z‖ ∂X.secLaw ≤
        ∫ z in Ioi (X.secCut s x), SKSharp.Sides.price s.length B * X.secSigma z ∂X.secLaw := by
      refine setIntegral_mono_on hWint.norm.integrableOn ((hσint.const_mul _).integrableOn)
        measurableSet_Ioi
        (fun z hz => ?_)
      rw [Real.norm_eq_abs]
      exact hlater z hz
    have hsub : ∫ z in Ioi (X.secCut s x), X.secSigma z ∂X.secLaw ≤
        ∫ z, X.secSigma z ∂X.secLaw :=
      setIntegral_le_integral hσint (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg _)
    calc ∫ z in Ioi (X.secCut s x), ‖X.secPair s x z‖ ∂X.secLaw
        ≤ ∫ z in Ioi (X.secCut s x), SKSharp.Sides.price s.length B * X.secSigma z ∂X.secLaw :=
          hle
      _ = SKSharp.Sides.price s.length B *
            ∫ z in Ioi (X.secCut s x), X.secSigma z ∂X.secLaw := integral_const_mul _ _
      _ ≤ SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) :=
          mul_le_mul_of_nonneg_left (hsub.trans hσ_le) hpB0
  have hνI : X.secLaw.real (Ioc 0 (X.secCut s x)) ≤ 1 :=
    free_real_le_one (imageProfile X.D) X.D.s hsI hμfl _
  have hνI0 : 0 ≤ X.secLaw.real (Ioc 0 (X.secCut s x)) := measureReal_nonneg
  have hsub : kernelRowDomain (X.secCut s x) (X.secCut s x) b ⊆
      Ioo (X.secCut s x) (X.secPos s x true) := by
    rintro z ⟨hzt, hzb⟩
    have hzt' : X.secCut s x < z := hzt
    exact ⟨hzt', lt_trans hzb.2 hbp'⟩
  have hνD : X.secLaw.real (kernelRowDomain (X.secCut s x) (X.secCut s x) b) ≤
      SKSharp.Sides.price s.length D * X.r :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans hstrip
  have hνD0 : 0 ≤ X.secLaw.real (kernelRowDomain (X.secCut s x) (X.secCut s x) b) :=
    measureReal_nonneg

  have hiv_eq : incidentVariance X.D =
      P.β ^ 2 * ((1 - X.D.ρ) * (((X.D.N:ℝ) - 1) / X.D.N)) := by
    unfold incidentVariance oldTime
    rw [hβD]; ring
  have hiv0 : 0 ≤ incidentVariance X.D := by
    rw [hiv_eq]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have hiv1 : incidentVariance X.D ≤ P.β ^ 2 := by
    rw [hiv_eq]
    have h1 : (1 - X.D.ρ) * (((X.D.N:ℝ) - 1) / X.D.N) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ha2 (by linarith : (0:ℝ) ≤ 1 - X.D.ρ)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg P.β)
    linarith
  have hfs : 0 ≤ fieldSpeed X.D.β X.D.ρ := by
    unfold fieldSpeed; exact mul_nonneg (sq_nonneg _) hρ0.le
  have hbl0 : 0 ≤ SKSharp.blend X.D := by
    unfold SKSharp.blend; exact div_nonneg hiv0 hsp_pos.le
  have hbl1 : SKSharp.blend X.D ≤ 1 := by
    unfold SKSharp.blend
    rw [div_le_one hsp_pos]
    unfold scalarSpeed
    linarith
  have hc0 : 0 ≤ incidentVariance X.D / 2 := div_nonneg hiv0 zero_le_two
  have hc1 : incidentVariance X.D / 2 ≤ P.β ^ 2 / 2 := by linarith

  dsimp only [Sample.secInside]
  refine (change_bound hbl0 hc0).trans ?_
  have hS' := hS
  have hK' := hK
  have htail := tail_bound hbl1 hc0 hc1 hH0 hKst hL0
    (mul_nonneg hpB0 (mul_nonneg hpD0 hr0)) (mul_nonneg hpD0 hr0)
    (show (0:ℝ) ≤ y - X.secCut s x by linarith)
    (show y - X.secCut s x ≤ SKSharp.Sides.price s.length D * X.r by linarith [hspan, hyp])
    hI0 hIbd hνD0 hνD hνI0 hνI
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hS' hbl0)
    (mul_le_mul_of_nonneg_left hK' hc0)
  have hAk : H + 2 * P.β ^ 4 + P.β ^ 2 / 2 * L ≤ 2 ^ k := by
    rw [← hA]; exact hk.le
  have hk2 : (2:ℝ) ^ k ≤ 2 ^ (k * (s.length + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
  have hZe : 0 ≤ SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) *
      (SKSharp.Sides.price s.length D * X.r) :=
    mul_nonneg (mul_nonneg hpB0 (mul_nonneg hpD0 hr0)) (mul_nonneg hpD0 hr0)
  calc _ ≤ _ := hbound
    _ ≤ (H + 2 * P.β ^ 4 + P.β ^ 2 / 2 * L) *
          (SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) *
            (SKSharp.Sides.price s.length D * X.r)) := htail
    _ ≤ 2 ^ k * (SKSharp.Sides.price s.length B * (SKSharp.Sides.price s.length D * X.r) *
            (SKSharp.Sides.price s.length D * X.r)) :=
          mul_le_mul_of_nonneg_right hAk hZe
    _ ≤ 2 ^ (k * (s.length + 1) ^ 2) * (SKSharp.Sides.price s.length B *
            (SKSharp.Sides.price s.length D * X.r) * (SKSharp.Sides.price s.length D * X.r)) :=
          mul_le_mul_of_nonneg_right hk2 hZe
    _ = SKSharp.Sides.price s.length (B + 2 * D + k) * X.r ^ 2 := by
          rw [price_split]; ring

end SKSharp.Lower.Proofs
