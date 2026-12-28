module
public import SX.Short.Statements.MovingKernel

namespace SKSharp.Short.Proofs

noncomputable section

set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open SKSharp SKSharp.Scalar SKSharp.UpperFlank SKSharp.Thermal
open SKSharp.Heat.Sites

private theorem physLaw_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem pathLaw_prob (D : Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  have := physLaw_prob D
  refine ⟨?_⟩
  exact (Measure.completion_apply (physicalLaw D) univ).trans measure_univ

private theorem centeredSelf_abs_le_one' (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have h1 := QuantitativeFollowup.vectorSelfOverlap_bounds (n := D.N) D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have h2 : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _
  change |selfOverlap D q z - expectedSelfOverlap D q| ≤ 1
  rw [abs_le]
  constructor <;> simp only [selfOverlap] <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem centeredSelf_joint' (D : Trial) :
    Measurable (Function.uncurry (centeredSelf D)) := by
  have h1 := QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun p : Level × Sample D => ((p.1 : Level) : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hE : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) _ _ _ _ _).measurable
  have h2 := (h1.add hq).sub (hE.comp measurable_fst)
  convert h2 using 1
  funext p
  simp [Function.uncurry, centeredSelf, selfOverlap,
    QuantitativeFollowup.vectorCenteredSelfOverlap]

private theorem centeredSelf_pair' (D : Trial) :
    Measurable (fun w : Level × Sample D => centeredSelf D w.1 w.2) :=
  centeredSelf_joint' D

private theorem centeredSelf_pair_path (D : Trial) :
    Measurable (fun w : Level × SKSharp.Path.Point D => centeredSelf D w.1 w.2) := by
  have hle : (inferInstance : MeasurableSpace (Sample D)) ≤
      (inferInstance : MeasurableSpace (SKSharp.Path.Point D)) :=
    fun s hs => hs.nullMeasurableSet
  have hid : @Measurable (SKSharp.Path.Point D) (Sample D) inferInstance inferInstance
      (fun p => p) := fun s hs => hs.nullMeasurableSet
  exact (centeredSelf_pair' D).comp
    (measurable_fst.prodMk (hid.comp measurable_snd))

private abbrev completedSpace' {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) :
    MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω m μ

private abbrev completedMeasure' {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) :
    @Measure Ω (completedSpace' μ) := μ.completion

private theorem integral_completion_eq' {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable[completedSpace' μ] f) :
    (∫ x, f x ∂completedMeasure' μ) = ∫ x, f x ∂μ := by
  have hm : m₀ ≤ completedSpace' μ := fun _ hs => hs.nullMeasurableSet
  have htrim : (completedMeasure' μ).trim hm = μ := by
    apply Measure.ext
    intro s hs
    exact trim_measurableSet_eq hm hs
  have ha : AEStronglyMeasurable f μ :=
    (show NullMeasurable f μ from hf).aemeasurable.aestronglyMeasurable
  rw [← htrim] at ha
  simpa only [htrim] using integral_trim_ae hm ha

private theorem cauchy_bound {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (path F : Ω → ℝ) (sz b0 : ℝ) (hsz : 0 ≤ sz) (hb0 : 0 ≤ b0)
    (hpath : MemLp path 2 Q) (hp2 : ∫ ω, path ω ^ 2 ∂Q ≤ sz ^ 2)
    (hF : MemLp F 2 Q) (hF2 : ∫ ω, F ω ^ 2 ∂Q ≤ b0 ^ 2) :
    |∫ ω, path ω * F ω ∂Q| ≤ sz * b0 := by
  have hXnn : 0 ≤ ∫ ω, path ω ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  have hYnn : 0 ≤ ∫ ω, F ω ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  have hp2' : MemLp (fun ω => |path ω|) (ENNReal.ofReal 2) Q := by
    have e : ENNReal.ofReal 2 = 2 := by simp
    rw [e]
    simpa [Real.norm_eq_abs] using hpath.norm
  have hF2' : MemLp (fun ω => |F ω|) (ENNReal.ofReal 2) Q := by
    have e : ENNReal.ofReal 2 = 2 := by simp
    rw [e]
    simpa [Real.norm_eq_abs] using hF.norm
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Q) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun ω => |path ω|) (g := fun ω => |F ω|)
    (ae_of_all _ fun ω => abs_nonneg _) (ae_of_all _ fun ω => abs_nonneg _) hp2' hF2'
  simp only [Real.rpow_two, sq_abs] at hCS
  have hX : (∫ ω, path ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ sz := by
    calc (∫ ω, path ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ (sz ^ 2) ^ (1 / (2:ℝ)) :=
          Real.rpow_le_rpow hXnn hp2 (by norm_num)
      _ = sz := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hsz]
  have hY : (∫ ω, F ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ b0 := by
    calc (∫ ω, F ω ^ 2 ∂Q) ^ (1 / (2:ℝ)) ≤ (b0 ^ 2) ^ (1 / (2:ℝ)) :=
          Real.rpow_le_rpow hYnn hF2 (by norm_num)
      _ = b0 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hb0]
  have hmain : ∫ ω, |path ω| * |F ω| ∂Q ≤ sz * b0 :=
    hCS.trans (mul_le_mul hX hY (Real.rpow_nonneg hYnn _) hsz)
  calc |∫ ω, path ω * F ω ∂Q| = ‖∫ ω, path ω * F ω ∂Q‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖path ω * F ω‖ ∂Q := norm_integral_le_integral_norm _
    _ = ∫ ω, |path ω| * |F ω| ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ sz * b0 := hmain

private theorem fubini_pair {Ω : Type} [MeasurableSpace Ω] (μ : Measure Level) [IsFiniteMeasure μ]
    (Q : Measure Ω) [IsFiniteMeasure Q]
    (path : Ω → ℝ) (cS : Level → Ω → ℝ)
    (hcs : Measurable (fun w : Level × Ω => cS w.1 w.2))
    (hcs1 : ∀ q ω, |cS q ω| ≤ 1) (hpath : MemLp path 2 Q)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1)
    (pair : Level → ℝ) (hpair : ∀ q, pair q = ∫ ω, path ω * cS q ω ∂Q) :
    ∫ q, a q * pair q ∂μ = ∫ ω, path ω * (∫ q, a q * cS q ω ∂μ) ∂Q := by
  have hP2 : MemLp (fun z : Level × Ω => path z.2) 2 (μ.prod Q) := hpath.comp_snd μ
  have hint : Integrable (fun z : Level × Ω => a z.1 * (path z.2 * cS z.1 z.2)) (μ.prod Q) := by
    refine Integrable.mono' (hP2.integrable (by norm_num)).norm ?_ (ae_of_all _ fun z => ?_)
    · exact (ha.comp measurable_fst).aestronglyMeasurable.mul
        (hP2.aestronglyMeasurable.mul hcs.aestronglyMeasurable)
    · have hn1 : ‖a z.1‖ ≤ 1 := by simpa [Real.norm_eq_abs] using ha1 z.1
      have hn2 : ‖cS z.1 z.2‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hcs1 z.1 z.2
      show ‖a z.1 * (path z.2 * cS z.1 z.2)‖ ≤ ‖path z.2‖
      rw [norm_mul, norm_mul]
      calc ‖a z.1‖ * (‖path z.2‖ * ‖cS z.1 z.2‖) ≤ 1 * (‖path z.2‖ * 1) :=
            mul_le_mul hn1 (mul_le_mul_of_nonneg_left hn2 (norm_nonneg _)) (by positivity) zero_le_one
        _ = ‖path z.2‖ := by ring
  have hswap := integral_integral_swap (μ := μ) (ν := Q)
    (f := fun q ω => a q * (path ω * cS q ω)) hint
  calc ∫ q, a q * pair q ∂μ
      = ∫ q, ∫ ω, a q * (path ω * cS q ω) ∂Q ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        show a q * pair q = ∫ ω, a q * (path ω * cS q ω) ∂Q
        rw [hpair q, integral_const_mul]
    _ = ∫ ω, ∫ q, a q * (path ω * cS q ω) ∂μ ∂Q := hswap
    _ = ∫ ω, path ω * (∫ q, a q * cS q ω ∂μ) ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        show ∫ q, a q * (path ω * cS q ω) ∂μ = path ω * ∫ q, a q * cS q ω ∂μ
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun q => by ring)

private theorem F_path_bound (D : Trial) (b0 : ℝ) (hpin : SKSharp.MovingPin D b0)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1) :
    MemLp (fun ω : SKSharp.Path.Point D => ∫ q, a q * centeredSelf D q ω ∂freeMeasure D) 2
      (SKSharp.Path.law D) ∧
    ∫ ω : SKSharp.Path.Point D, (∫ q, a q * centeredSelf D q ω ∂freeMeasure D) ^ 2
      ∂SKSharp.Path.law D ≤ b0 ^ 2 := by
  have := freeMeasure_finite_reserve D
  have := physLaw_prob D
  have := pathLaw_prob D
  obtain ⟨-, -, hFall⟩ := hpin
  obtain ⟨-, hFsq⟩ := hFall a ha ha1
  let F : Sample D → ℝ := fun p => ∫ q, a q * centeredSelf D q p ∂freeMeasure D
  have hFsq' : ∫ p, (F p) ^ 2 ∂physicalLaw D ≤ b0 ^ 2 := hFsq
  have hJ : Measurable (fun z : Sample D × Level => a z.2 * centeredSelf D z.2 z.1) := by
    have hJa : Measurable (fun z : Sample D × Level => a z.2) := ha.comp measurable_snd
    have hJb0 := (centeredSelf_pair' D).comp (measurable_swap (α := Sample D) (β := Level))
    have hJb : Measurable (fun z : Sample D × Level => centeredSelf D z.2 z.1) := hJb0
    exact hJa.mul hJb
  have hFm : Measurable F :=
    (hJ.stronglyMeasurable.integral_prod_right' (ν := freeMeasure D)).measurable
  have hFm' : Measurable[completedSpace' (physicalLaw D)] F :=
    hFm.mono (fun s hs => hs.nullMeasurableSet) le_rfl
  have hIntSq : ∫ ω, (F ω) ^ 2 ∂SKSharp.Path.law D = ∫ p, (F p) ^ 2 ∂physicalLaw D :=
    integral_completion_eq' (physicalLaw D) (fun ω => (F ω) ^ 2) (hFm'.pow_const 2)
  have hF2 : ∫ ω, (F ω) ^ 2 ∂SKSharp.Path.law D ≤ b0 ^ 2 := by rw [hIntSq]; exact hFsq'
  have hb : ∀ p, ‖F p‖ ≤ 1 * (freeMeasure D).real univ := fun p =>
    norm_integral_le_of_norm_le_const (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |a q| * |centeredSelf D q p| ≤ 1 * 1 :=
            mul_le_mul (ha1 q) (centeredSelf_abs_le_one' D q p) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hle : (inferInstance : MeasurableSpace (Sample D)) ≤
      (inferInstance : MeasurableSpace (SKSharp.Path.Point D)) := fun s hs => hs.nullMeasurableSet
  have hFpt : Measurable (fun ω : SKSharp.Path.Point D =>
      ∫ q, a q * centeredSelf D q ω ∂freeMeasure D) := hFm.mono hle le_rfl
  have hFL2 : MemLp (fun ω : SKSharp.Path.Point D =>
      ∫ q, a q * centeredSelf D q ω ∂freeMeasure D) 2 (SKSharp.Path.law D) :=
    MemLp.of_bound hFpt.aestronglyMeasurable _ (ae_of_all _ hb)
  exact ⟨hFL2, hF2⟩

private theorem pair_bound (D : Trial) (b0 sz : ℝ) (hb0 : 0 ≤ b0) (hsz : 0 ≤ sz)
    (path : SKSharp.Path.Point D → ℝ) (hpath : MemLp path 2 (SKSharp.Path.law D))
    (hpath2 : ∫ ω, path ω ^ 2 ∂SKSharp.Path.law D ≤ sz ^ 2)
    (hpin : SKSharp.MovingPin D b0) (pair : Level → ℝ)
    (hpair : ∀ q, pair q = ∫ ω, path ω * centeredSelf D q ω ∂SKSharp.Path.law D)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1) :
    |∫ q, a q * pair q ∂freeMeasure D| ≤ sz * b0 := by
  have := freeMeasure_finite_reserve D
  have := pathLaw_prob D
  obtain ⟨hFm, hFsq⟩ := F_path_bound D b0 hpin a ha ha1
  rw [fubini_pair (freeMeasure D) (SKSharp.Path.law D) path (fun q ω => centeredSelf D q ω)
    (centeredSelf_pair_path D) (fun q ω => centeredSelf_abs_le_one' D q ω) hpath a ha ha1 pair hpair]
  exact cauchy_bound (SKSharp.Path.law D) path
    (fun ω => ∫ q, a q * centeredSelf D q ω ∂freeMeasure D) sz b0 hsz hb0 hpath hpath2 hFm hFsq

private theorem pair_abs_integral_bound (D : Trial) (sz b0 : ℝ)
    (hsz : 0 ≤ sz) (hb0 : 0 ≤ b0)
    (path : SKSharp.Path.Point D → ℝ) (hpath : MemLp path 2 (SKSharp.Path.law D))
    (hpath2 : ∫ ω, path ω ^ 2 ∂SKSharp.Path.law D ≤ sz ^ 2)
    (hpin : SKSharp.MovingPin D b0) (pair : Level → ℝ)
    (hpm : Measurable pair)
    (hpair : ∀ q, pair q = ∫ ω, path ω * centeredSelf D q ω ∂SKSharp.Path.law D) :
    ∫ q, |pair q| ∂freeMeasure D ≤ sz * b0 := by
  let a : Level → ℝ := fun q => if pair q < 0 then -1 else 1
  have ha : Measurable a := by
    have hs : MeasurableSet {q : Level | pair q < 0} := measurableSet_lt hpm measurable_const
    exact measurable_const.ite hs measurable_const
  have ha1 : ∀ q, |a q| ≤ 1 := by intro q; dsimp [a]; split_ifs <;> norm_num
  have hEq : ∫ q, a q * pair q ∂freeMeasure D = ∫ q, |pair q| ∂freeMeasure D := by
    apply integral_congr_ae
    refine ae_of_all _ fun q => ?_
    by_cases hq : pair q < 0
    · simp [a, hq, abs_of_neg hq]
    · have hn : 0 ≤ pair q := le_of_not_gt hq
      simp [a, hq, abs_of_nonneg hn]
  have hb := pair_bound D b0 sz hb0 hsz path hpath hpath2 hpin pair hpair a ha ha1
  rw [hEq] at hb
  have hnonneg : 0 ≤ ∫ q, |pair q| ∂freeMeasure D := integral_nonneg fun q => abs_nonneg _
  rw [abs_of_nonneg hnonneg] at hb
  exact hb

private theorem setIntegral_map_Ioi (μ : Measure Level) {φ : Level → Level}
    (hφ : Continuous φ) (hm : StrictMono φ) (t : Level) {g : Level → ℝ} (hg : Measurable g) :
    ∫ z in Ioi (φ t), g z ∂(μ.map φ) = ∫ y in Ioi t, g (φ y) ∂μ := by
  have hpre : φ ⁻¹' Ioi (φ t) = Ioi t := by
    ext y
    simp [hm.lt_iff_lt]
  rw [Measure.restrict_map hφ.measurable measurableSet_Ioi, hpre]
  exact integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable

private theorem twig_difference_lip {β : ℝ} (hβ : β ≠ 0) {B : ℝ} {R : ℕ → ℝ}
    (hB : β ^ 2 ≤ B ^ 2) (hR : JetCaps β R) (hR0 : ∀ j, 0 ≤ R j)
    (μ : Paper.ParisiMeasure) (t q u : Level) (htq : t ≤ q) (hqu : q ≤ u)
    (ν : Measure Level) [IsFiniteMeasure ν] (W : Level → ℝ) (hW : Measurable W)
    (MW : ℝ) (hMW : 0 ≤ MW) (hWb : ∀ z, ‖W z‖ ≤ MW)
    (hMass : ν.real (Ioc 0 t) ≤ 1)
    {L1 : ℝ} (hL1 : ∫ z in Ioi t, |W z| ∂ν ≤ L1) :
    |commonTwigCorrectionSlope β μ t ν W (u : ℝ) -
      commonTwigCorrectionSlope β μ t ν W (q : ℝ)| ≤
        (2 * jetPrice R gradientSquare * (B ^ 2 * jetRate B R hessianSquare)) *
            ((u : ℝ) - q) * L1 := by
    let m := ν.restrict (Ioc 0 t)
    let n := ν.restrict (Ioi t)
    let F (v : Level) (p : Paper.Overlap × Paper.Overlap) :=
      W p.2 * commonTwigEndSlope β μ p.2 v p.1
    let L := 2 * jetPrice R gradientSquare * (B ^ 2 * jetRate B R hessianSquare)
    have hL0 : 0 ≤ L := by
      dsimp [L]
      exact mul_nonneg (mul_nonneg (by norm_num) (jetPrice_nonneg _ hR0))
        (mul_nonneg (sq_nonneg _) (jetRate_nonneg hessianSquare B hR0))
    have hΔ0 : 0 ≤ (u : ℝ) - (q : ℝ) :=
      sub_nonneg.mpr (show (q : ℝ) ≤ (u : ℝ) from hqu)
    have hFi (v : Level) : Integrable (F v) (m.prod n) := by
      have hmF : Measurable (F v) := (hW.comp measurable_snd).mul
        ((continuous_commonTwigEndSlope β hβ μ).comp
          (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).measurable
      have hEnd : ∀ p : Paper.Overlap × Paper.Overlap,
          ‖commonTwigEndSlope β μ p.2 v p.1‖ ≤
          2 * jetPrice R gradientSquare * (B ^ 2 * jetPrice R hessianSquare) :=
        fun p => commonTwigEndSlope_uniform_bound hβ hB hR μ p.2 v p.1
      refine (integrable_const (MW * (2 * jetPrice R gradientSquare *
        (B ^ 2 * jetPrice R hessianSquare)))).mono' hmF.aestronglyMeasurable
        (.of_forall fun p => ?_)
      rw [show F v p = W p.2 * commonTwigEndSlope β μ p.2 v p.1 from rfl, norm_mul]
      exact mul_le_mul (hWb p.2) (hEnd p) (norm_nonneg _) hMW
    have he (v : Level) : (∫ p, F v p ∂m.prod n) =
        commonTwigCorrectionSlope β μ t ν W (v : ℝ) := by
      unfold commonTwigCorrectionSlope
      rw [kernelLevel_coe]
      exact integral_prod _ (hFi v)
    have hAbs : Integrable (fun p : Paper.Overlap × Paper.Overlap => |W p.2|) (m.prod n) := by
      have hmA : Measurable (fun p : Paper.Overlap × Paper.Overlap => |W p.2|) :=
        continuous_abs.measurable.comp (hW.comp measurable_snd)
      refine Integrable.of_bound hmA.aestronglyMeasurable MW (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact hWb p.2
    have hProd : ∫ p : Paper.Overlap × Paper.Overlap, |W p.2| ∂m.prod n =
        (∫ r in Ioc (0 : Paper.Overlap) t, (∫ z in Ioi t, |W z| ∂ν) ∂ν) := by
      rw [integral_prod (fun p : Paper.Overlap × Paper.Overlap => |W p.2|) hAbs]
    have hProd' : ∫ p : Paper.Overlap × Paper.Overlap, |W p.2| ∂m.prod n =
        (ν.real (Ioc 0 t)) * (∫ z in Ioi t, |W z| ∂ν) := by
      rw [hProd, setIntegral_const]
      ring
    have hProdBound : ∫ p : Paper.Overlap × Paper.Overlap, |W p.2| ∂m.prod n ≤ L1 := by
      rw [hProd']
      exact (mul_le_mul_of_nonneg_right hMass (integral_nonneg fun z => abs_nonneg _)).trans
        (by rw [one_mul]; exact hL1)
    have hdiffI : Integrable (fun p : Paper.Overlap × Paper.Overlap => F u p - F q p) (m.prod n) :=
      (hFi u).sub (hFi q)
    have hLipAE : ∀ᵐ p ∂m.prod n, p.1 ≤ t := by
      have hMeas : MeasurableSet {p : Paper.Overlap × Paper.Overlap | p.1 ≤ t} :=
        measurableSet_le measurable_fst measurable_const
      have ha : ∀ᵐ p ∂m, p ∈ Ioc (0 : Paper.Overlap) t := ae_restrict_mem measurableSet_Ioc
      exact Measure.ae_prod_iff_ae_ae hMeas |>.2
        (ha.mono fun p hp => .of_forall fun _ => hp.2)
    have hPoint : ∀ᵐ p ∂m.prod n, ‖F u p - F q p‖ ≤ (L * ((u : ℝ) - q)) * |W p.2| :=
      hLipAE.mono fun p hp => by
        rw [show F u p - F q p = W p.2 *
          (commonTwigEndSlope β μ p.2 u p.1 - commonTwigEndSlope β μ p.2 q p.1) from by ring,
          norm_mul, Real.norm_eq_abs]
        have hpq : p.1 ≤ q := hp.trans htq
        have hEnd := commonTwigEndSlope_uniform_lip hβ hB hR μ p.2 q u p.1
          hpq hqu
        have h2 := mul_le_mul_of_nonneg_left hEnd (abs_nonneg (W p.2))
        rw [mul_comm (L * ((u : ℝ) - q))]
        exact h2
    rw [← he u, ← he q, ← integral_sub (hFi u) (hFi q), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hdiffI.norm (hAbs.const_mul (L * ((u : ℝ) - q))) hPoint).trans ?_
    rw [integral_const_mul]
    have hcoeff : 0 ≤ L * ((u : ℝ) - q) := mul_nonneg hL0 hΔ0
    exact mul_le_mul_of_nonneg_left hProdBound hcoeff

private theorem speed_window (D : SKUpper.Trial) (hN : 2 ≤ D.N)
    (hρ0 : 0 ≤ D.ρ) (hρ1 : D.ρ ≤ 1 / 2) :
    D.β ^ 2 / 2 ≤ scalarSpeed D ∧ scalarSpeed D ≤ D.β ^ 2 := by
  have hN' : (2 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < D.N := by linarith
  have hNne : (D.N : ℝ) ≠ 0 := hNpos.ne'
  have hq0 : 0 ≤ (1 - D.ρ) / (D.N : ℝ) := div_nonneg (by linarith) hNpos.le
  have hq1 : (1 - D.ρ) / (D.N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have key : scalarSpeed D = D.β ^ 2 * (1 - (1 - D.ρ) / (D.N : ℝ)) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime
    field_simp
    ring
  rw [key]
  have hb : 0 ≤ D.β ^ 2 := sq_nonneg _
  constructor <;> nlinarith

public theorem MovingTwigPrice : SKSharp.MovingTwigPriceStatement := by
  unfold SKSharp.MovingTwigPriceStatement SKSharp.MovingAfter
  intro s j
  have hβs : 0 < s.β := by linarith [s.beta]
  obtain ⟨R, hR0, hRwin⟩ := windowJetCaps s.β hβs
  let C : ℝ := 2 * jetPrice R gradientSquare *
    (s.β ^ 2 * jetRate s.β R hessianSquare)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) (jetPrice_nonneg _ hR0))
      (mul_nonneg (sq_nonneg _) (jetRate_nonneg hessianSquare s.β hR0))
  filter_upwards [Filter.eventually_ge_atTop ⌈C⌉₊] with k hk
  refine Filter.Eventually.of_forall fun n x f h d hF => ?_
  obtain ⟨hpin, hcol⟩ := hF
  dsimp only [SKSharp.movingTwigPrice]
  intro hstrict a ha b hb
  have hβD : x.D.β = s.β := x.time.2.1
  have hρD : x.D.ρ = x.ρ := x.time.2.2.1
  have hN : x.D.N = n := x.time.1
  have hN2 : 2 ≤ x.D.N := by rw [hN]; exact x.size
  have hρ0 : 0 ≤ x.D.ρ := x.D.timeRange.1
  have hρ1 : x.D.ρ ≤ 1 / 2 := by rw [hρD]; exact x.ht
  obtain ⟨hspLo, hspHi⟩ := speed_window x.D hN2 hρ0 hρ1
  rw [hβD] at hspLo hspHi
  have hspPos : 0 < scalarSpeed x.D := lt_of_lt_of_le
    (by have := sq_pos_of_pos hβs; linarith) hspLo
  have hθPos : 0 < siteScalarBeta x.D := by
    unfold siteScalarBeta
    exact Real.sqrt_pos.mpr hspPos
  have hθSq : siteScalarBeta x.D ^ 2 = scalarSpeed x.D := by
    unfold siteScalarBeta
    exact Real.sq_sqrt hspPos.le
  have hθB : (siteScalarBeta x.D) ^ 2 ≤ s.β ^ 2 := by rw [hθSq]; exact hspHi
  have hJet : JetCaps (siteScalarBeta x.D) R :=
    hRwin (siteScalarBeta x.D) hθPos (by rw [hθSq]; exact ⟨hspLo, hspHi⟩)
  have hφ : Monotone (varianceMap x.D) := f.hc.2.2.2.2.1.monotone
  have hφcont : Continuous (varianceMap x.D) := by
    obtain ⟨e, he⟩ := f.hc.2.2.2.1
    have hh : varianceMap x.D = e := funext fun q => (he q).symm
    rw [hh]
    exact e.continuous
  have hfreeFinite : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hνFinite : IsFiniteMeasure (parisiFreeMeasure (imageProfile x.D) x.D.s) :=
    parisiFreeMeasure_finite (imageProfile x.D) x.D.s
  have hνMass : (parisiFreeMeasure (imageProfile x.D) x.D.s).real univ ≤ 1 := by
    rw [Measure.real, QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [x.D.floorRange.2])]
    linarith [x.D.floorRange.1]
  have hPrice : C ≤ SKSharp.Sides.price h k := by
    have hk' : ((⌈C⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hceil : C ≤ ((⌈C⌉₊ : ℕ) : ℝ) := Nat.le_ceil C
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hpow' : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k * (h + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
    unfold SKSharp.Sides.price
    linarith
  obtain ⟨hpm, hpath, hpath2, hpb, -, hdesc⟩ := hcol
  have hb0 : 0 ≤ x.r ^ (7 / 5 : ℝ) := Real.rpow_nonneg (SKSharp.radius_pos x.D.positiveSize).le _
  have hsz : 0 ≤ d.size := Real.sqrt_nonneg _
  have hL1pair := pair_abs_integral_bound x.D d.size (x.r ^ (7 / 5 : ℝ))
    hsz hb0 d.path hpath hpath2 hpin d.pair hpm (fun q => rfl)
  let μ := imageProfile x.D
  let ν := parisiFreeMeasure μ x.D.s
  let φ := varianceMap x.D
  let W : Level → ℝ := d.desc
  have hWcont : Continuous W := continuous_descendantPairWeight x.D f.hc f.ht.1 d.G 0 d.spine
  have hW : Measurable W := hWcont.measurable
  obtain ⟨MW, hMW, hWbound⟩ := descendantPairWeight_bound x.D f.hc f.ht.1 d.G 0
  have hWb : ∀ z, ‖W z‖ ≤ MW := fun z => by
    dsimp [W, MovingProbe.desc]
    exact hWbound d.spine z
  have hmass : ν.real (Ioc (0 : Level) (φ d.t)) ≤ 1 := by
    exact (measureReal_mono (Set.subset_univ _)).trans hνMass
  have hsupportTop : (1 : Level) ∉ freeSupport x.D := f.hc.1.2
  have hdescAE : ∀ᵐ y ∂freeMeasure x.D, y ∈ Ioi d.t → W (φ y) = d.pair y := by
    filter_upwards [Measure.support_mem_ae (μ := freeMeasure x.D)] with y hy
    intro hyI
    have hy1 : y ≠ (1 : Level) := fun heq => hsupportTop (heq ▸ hy)
    have hyLe : y ≤ (1 : Level) := y.2.2
    have hyLt : y < (1 : Level) := lt_of_le_of_ne hyLe hy1
    exact hdesc hstrict y hyI hy hyLt
  have hmap : (freeMeasure x.D).map φ = ν := SKSharp.WeakClock.free f.hc
  have hL1W : ∫ z in Ioi (φ d.t), |W z| ∂ν ≤ d.size * x.r ^ (7 / 5 : ℝ) := by
    have hmapInt : ∫ z in Ioi (φ d.t), |W z| ∂ν =
        ∫ y in Ioi d.t, |W (φ y)| ∂freeMeasure x.D := by
      rw [← hmap]
      exact setIntegral_map_Ioi (freeMeasure x.D) hφcont f.hc.2.2.2.2.1 d.t
        (continuous_abs.measurable.comp hW)
    rw [hmapInt]
    calc ∫ y in Ioi d.t, |W (φ y)| ∂freeMeasure x.D
        = ∫ y in Ioi d.t, |d.pair y| ∂freeMeasure x.D := by
          apply setIntegral_congr_ae measurableSet_Ioi
          filter_upwards [hdescAE] with y hyEq hyI
          rw [hyEq hyI]
      _ ≤ ∫ y, |d.pair y| ∂freeMeasure x.D := by
          have hAbs : Integrable (fun y => |d.pair y|) (freeMeasure x.D) := by
            refine Integrable.of_bound (hpm.abs.aestronglyMeasurable) (2 * d.size)
              (ae_of_all _ fun y => ?_)
            rw [Real.norm_eq_abs, abs_abs]
            exact hpb y
          have hIndEq : ∫ y in Ioi d.t, |d.pair y| ∂freeMeasure x.D =
              ∫ y, (Ioi d.t).indicator (fun y => |d.pair y|) y ∂freeMeasure x.D := by
            rw [← integral_indicator measurableSet_Ioi]
          rw [hIndEq]
          exact integral_mono (hAbs.indicator measurableSet_Ioi) hAbs
            (fun y => by
              by_cases hy : y ∈ Ioi d.t
              · simp [Set.indicator_of_mem hy]
              · simp [Set.indicator_of_notMem hy, abs_nonneg])
      _ ≤ d.size * x.r ^ (7 / 5 : ℝ) := hL1pair
  have hab : a ≤ b := hb.1
  have hta : d.t ≤ a := ha.1
  have hφab : φ a ≤ φ b := hφ hab
  have hφta : φ d.t ≤ φ a := hφ hta
  have hΔ : 0 ≤ ((φ b : Level) : ℝ) - φ a := sub_nonneg.mpr (show φ a ≤ φ b from hφab)
  have hTwig := @twig_difference_lip (siteScalarBeta x.D) hθPos.ne' s.β R hθB hJet hR0
    μ (φ d.t) (φ a) (φ b) hφta hφab ν hνFinite W hW MW hMW hWb hmass
    (d.size * x.r ^ (7 / 5 : ℝ)) hL1W
  have hbound : |d.twig b - d.twig a| ≤
      C * (((φ b : Level) : ℝ) - φ a) * (d.size * x.r ^ (7 / 5 : ℝ)) := by
    simpa [MovingProbe.twig, μ, ν, φ, C, kernelLevel_coe] using hTwig
  have hpriceKey : C * d.size ≤ SKSharp.Sides.price h k * (1 + d.size) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hPrice) hsz]
  have htarget : C * (((φ b : Level) : ℝ) - φ a) * (d.size * x.r ^ (7 / 5 : ℝ)) ≤
      SKSharp.Sides.price h k * (1 + d.size) * (((φ b : Level) : ℝ) - φ a) * x.r ^ (7 / 5 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpriceKey (mul_nonneg hΔ hb0)
    nlinarith [hmul]
  exact hbound.trans htarget

end

end SKSharp.Short.Proofs
