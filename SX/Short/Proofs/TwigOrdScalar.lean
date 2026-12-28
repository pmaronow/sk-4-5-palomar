module
public import SX.Short.Statements.TwigOrdered
public import UOrderedBandReceipt
public import UPairBaseRank
public import UShortClip
public import LowerReplicaJoint
import all LowBands

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical InnerProductSpace
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

private theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)

private theorem twig_lyapunov {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) :
    (∫ x, |g x| ∂μ)^3 ≤ ∫ x, |g x|^3 ∂μ ∧
      (∫ x, g x^2 ∂μ)^3 ≤ (∫ x, |g x|^3 ∂μ)^2 := by
  have hm : Measurable fun x => |g x| := continuous_abs.measurable.comp hg
  have hm3 : Measurable fun x => |g x|^3 := hm.pow_const 3
  have hm2 : Measurable fun x => g x^2 := hg.pow_const 2
  have hI1 : Integrable (fun x => |g x|) μ :=
    bounded_integrable hm (B := B) (fun x => by rw [abs_abs]; exact hB x)
  have hI3 : Integrable (fun x => |g x|^3) μ :=
    bounded_integrable hm3 (B := B^3) (fun x => by
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 3)
  have hI2 : Integrable (fun x => g x^2) μ :=
    bounded_integrable hm2 (B := B^2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
  obtain ⟨m, hm_eq⟩ : ∃ m, ∫ x, |g x| ∂μ = m := ⟨_, rfl⟩
  obtain ⟨y, hy_eq⟩ : ∃ y, ∫ x, |g x|^3 ∂μ = y := ⟨_, rfl⟩
  obtain ⟨Q, hQ_eq⟩ : ∃ Q, ∫ x, g x^2 ∂μ = Q := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [← hm_eq]; exact integral_nonneg fun x => abs_nonneg _
  have hQ0 : 0 ≤ Q := by rw [← hQ_eq]; exact integral_nonneg fun x => sq_nonneg _
  have hpt1 : ∀ x, 3*m^2*|g x| - 2*m^3 ≤ |g x|^3 := by
    intro x
    have ht : 0 ≤ |g x| := abs_nonneg _
    nlinarith [mul_nonneg (sq_nonneg (|g x|-m)) (by linarith : (0:ℝ) ≤ |g x|+2*m)]
  have hL1 : ∫ x, (3*m^2*|g x|-2*m^3) ∂μ ≤ ∫ x, |g x|^3 ∂μ :=
    integral_mono ((hI1.const_mul _).sub (integrable_const _)) hI3 hpt1
  have hcomp1 : ∫ x, (3*m^2*|g x|-2*m^3) ∂μ = m^3 := by
    rw [integral_sub (hI1.const_mul _) (integrable_const _), integral_const_mul, hm_eq]
    simp
    ring
  have hmy : m^3 ≤ y := by rw [hcomp1, hy_eq] at hL1; exact hL1
  have hs2 : Real.sqrt Q^2 = Q := Real.sq_sqrt hQ0
  have hpt2 : ∀ x, Real.sqrt Q*g x^2 ≤ 2/3*|g x|^3+Real.sqrt Q^3/3 := by
    intro x
    have ht : 0 ≤ |g x| := abs_nonneg _
    have hs : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
    rw [← sq_abs (g x)]
    nlinarith [mul_nonneg (sq_nonneg (|g x|-Real.sqrt Q))
      (by linarith : (0:ℝ) ≤ 2*|g x|+Real.sqrt Q)]
  have hL2 : ∫ x, Real.sqrt Q*g x^2 ∂μ ≤
      ∫ x, (2/3*|g x|^3+Real.sqrt Q^3/3) ∂μ :=
    integral_mono (hI2.const_mul _) ((hI3.const_mul _).add (integrable_const _)) hpt2
  have hR2 : ∫ x, (2/3*|g x|^3+Real.sqrt Q^3/3) ∂μ = 2/3*y+Real.sqrt Q^3/3 := by
    rw [integral_add (hI3.const_mul _) (integrable_const _), integral_const_mul, hy_eq]
    simp
  have hcub : Real.sqrt Q^3 ≤ y := by
    rw [integral_const_mul, hQ_eq, hR2] at hL2
    have h3 : Real.sqrt Q*Q = Real.sqrt Q^3 := by nth_rewrite 2 [← hs2]; ring
    linarith [hL2,h3]
  have hQy : Q^3 ≤ y^2 := by
    rw [← hs2]
    have h0 : 0 ≤ Real.sqrt Q^3 := pow_nonneg (Real.sqrt_nonneg _) 3
    calc (Real.sqrt Q^2)^3 = (Real.sqrt Q^3)^2 := by ring
      _ ≤ y^2 := pow_le_pow_left₀ h0 hcub 2
  exact ⟨by rw [hm_eq,hy_eq]; exact hmy, by rw [hQ_eq,hy_eq]; exact hQy⟩

private theorem replicaMoment_two_le_three (D : Trial) (q : Level) :
    SKSharp.Path.replicaMoment D q 1 2 ≤
      (SKSharp.Path.replicaMoment D q 1 3)^(2/3:ℝ) := by
  let g : ForkSample D → ℝ := fun z => overlap D.N z.2.1 z.2.2-expectedSelfOverlap D q
  let : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hg : Measurable g := by
    dsimp [g]
    have hm : Measurable (fun z : ForkSample D => overlap D.N z.2.1 z.2.2) :=
      (measurable_of_finite (fun p : Configuration D.N × Configuration D.N =>
        overlap D.N p.1 p.2)).comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    exact hm.sub_const _
  have hbound : ∀ z, |g z| ≤ 2 := by
    intro z
    dsimp [g]
    have hm := SKSharp.Path.mean01 D q
    exact (abs_sub _ _).trans
      ((add_le_add (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2)
        ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))
  have hL : (∫ z, |g z| ∂replicaLaw D q)^3 ≤
        ∫ z, |g z|^3 ∂replicaLaw D q ∧
      (∫ z, g z^2 ∂replicaLaw D q)^3 ≤
        (∫ z, |g z|^3 ∂replicaLaw D q)^2 :=
    twig_lyapunov (μ := replicaLaw D q) (g := g) hg (B := 2) hbound
  have h2 : SKSharp.Path.replicaMoment D q 1 2 = ∫ z, g z^2 ∂(replicaLaw D q) := by
    unfold SKSharp.Path.replicaMoment
    simp [g,div_one,sq_abs]
  have h3 : SKSharp.Path.replicaMoment D q 1 3 = ∫ z, |g z|^3 ∂(replicaLaw D q) := by
    unfold SKSharp.Path.replicaMoment
    simp [g,div_one]
  have hnon2 : 0 ≤ SKSharp.Path.replicaMoment D q 1 2 := by
    rw [h2]; exact integral_nonneg fun _ => sq_nonneg _
  have hnon3 : 0 ≤ SKSharp.Path.replicaMoment D q 1 3 := by
    rw [h3]; exact integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 3
  have hp : (SKSharp.Path.replicaMoment D q 1 2)^3 ≤
      (SKSharp.Path.replicaMoment D q 1 3)^2 := by
    rw [h2,h3]
    exact hL.2
  have hpow : ((SKSharp.Path.replicaMoment D q 1 3)^(2/3:ℝ))^3 =
      (SKSharp.Path.replicaMoment D q 1 3)^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnon3]
    norm_num
  have hh : (SKSharp.Path.replicaMoment D q 1 2)^3 ≤
      ((SKSharp.Path.replicaMoment D q 1 3)^(2/3:ℝ))^3 := by rw [hpow]; exact hp
  exact le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0)
    (Real.rpow_nonneg hnon3 _) hh

private theorem holder_two_thirds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {a : α → ℝ} (ha0 : ∀ x, 0 ≤ a x) (ha : Integrable a μ) :
    Integrable (fun x => a x^(2/3:ℝ)) μ ∧
      ∫ x, a x^(2/3:ℝ) ∂μ ≤ (∫ x, a x ∂μ)^(2/3:ℝ)*(μ.real univ)^(1/3:ℝ) := by
  let p : ℝ := 3/2
  let q : ℝ := 3
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    norm_num [p,q]
  have haMeas : AEStronglyMeasurable (fun x => a x^(2/3:ℝ)) μ :=
    (ha.aemeasurable.pow_const _).aestronglyMeasurable
  have hbMeas : AEStronglyMeasurable (fun _ : α => (1:ℝ)^(1/3:ℝ)) μ := by
    convert (measurable_const : Measurable fun _ : α => (1:ℝ)).aestronglyMeasurable using 1
    funext x
    norm_num
  have hfpow : ∀ x, (a x^(2/3:ℝ))^p = a x := by
    intro x
    dsimp [p]
    rw [← Real.rpow_mul (ha0 x)]
    norm_num
  have hgp : ((1:ℝ)^(1/3:ℝ))^q = 1 := by
    dsimp [q]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1)]
    norm_num
  have hfL : MemLp (fun x => a x^(2/3:ℝ)) (ENNReal.ofReal p) μ := by
    refine (integrable_norm_rpow_iff haMeas (by simp [hpq.pos]) ENNReal.ofReal_ne_top).1 ?_
    have e : (fun x => ‖a x^(2/3:ℝ)‖^(ENNReal.ofReal p).toReal) = a := by
      funext x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha0 x) _),ENNReal.toReal_ofReal hpq.nonneg,hfpow]
    rw [e]
    exact ha
  have hb0 : Integrable (fun _ : α => (1:ℝ)^(1/3:ℝ)) μ := by
    exact integrable_const _
  have hgL : MemLp (fun _ : α => (1:ℝ)^(1/3:ℝ)) (ENNReal.ofReal q) μ := by
    refine (integrable_norm_rpow_iff hbMeas (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      ENNReal.ofReal_ne_top).1 ?_
    have e : (fun x : α => ‖(1:ℝ)^(1/3:ℝ)‖^(ENNReal.ofReal q).toReal) = fun _ => (1:ℝ) := by
      funext x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [e]
    exact integrable_const _
  have hprodInt : Integrable (fun x => a x^(2/3:ℝ)*(1:ℝ)^(1/3:ℝ)) μ := by
    have hAM : ∀ x, |a x^(2/3:ℝ)*(1:ℝ)^(1/3:ℝ)| ≤ (2/3:ℝ)*a x+(1/3:ℝ) := by
      intro x
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha0 x) _) (Real.rpow_nonneg (by norm_num) _))]
      simpa using (Real.geom_mean_le_arith_mean2_weighted
        (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3)
        (ha0 x) (by norm_num : (0:ℝ) ≤ (1:ℝ))
        (by norm_num : (2/3:ℝ)+(1/3:ℝ)=1))
    have hint := (ha.const_mul (2/3:ℝ)).add (integrable_const (μ := μ) (1/3:ℝ))
    have hmprod := haMeas.mul hbMeas
    refine Integrable.mono' hint hmprod ?_
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha0 x) _) (Real.rpow_nonneg (by norm_num) _))]
    have hx := hAM x
    rwa [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha0 x) _)
      (Real.rpow_nonneg (by norm_num) _))] at hx
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (f := fun x => a x^(2/3:ℝ)) (g := fun _ : α => (1:ℝ)^(1/3:ℝ)) hpq
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (ha0 x) _)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (by norm_num) _) hfL hgL
  have heq : (fun x => a x^(2/3:ℝ)*(1:ℝ)^(1/3:ℝ)) = fun x => a x^(2/3:ℝ) := by
    funext x; simp
  rw [heq] at hprodInt hHolder
  have hHolder' : ∫ x, a x^(2/3:ℝ) ∂μ ≤
      (∫ x, a x ∂μ)^(2/3:ℝ)*(∫ x, (1:ℝ) ∂μ)^(1/3:ℝ) := by
    simpa [hfpow,hgp,p,q,one_div_div,integral_const] using hHolder
  have hConst : ∫ x, (1:ℝ) ∂μ = μ.real univ := by
    simp [integral_const, smul_eq_mul]
  exact ⟨by simpa [heq] using hprodInt, by rw [hConst] at hHolder'; exact hHolder'⟩

private theorem twig_band_facts {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) :
    2 ≤ b.D.N ∧ 0 < b.r ∧ 1 ≤ b.A ∧
      b.M = f.β^2*b.A/b.r^3 ∧ 0 < b.M ∧ 1 ≤ b.L ∧ 0 ≤ b.v ∧ b.v ≤ 1 := by
  have hN : 2 ≤ b.D.N := by rw [b.hN]; have := b.hr; omega
  have hβ : b.D.β = f.β := b.node.2.1
  have hρ : 0 < b.D.ρ := b.ht.1
  have hr : 0 < b.r := SKSharp.radius_pos (by omega : 0 < b.D.N)
  have hhard : 0 < hardStart b.D.N := by
    rw [show hardStart b.D.N = b.r^2 by rfl]
    exact pow_pos hr 2
  have hA0 : 0 < b.A := div_pos hρ hhard
  have hA1 : 1 ≤ b.A := by
    have hflo : b.A^(-(501/500:ℝ)) ≤ 1 := b.floor.trans b.cap
    by_contra hn
    have hlt : b.A < 1 := lt_of_not_ge hn
    have hpow := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hA0 hlt (by norm_num : (-(501/500:ℝ)) < 0)
    linarith
  have hc : b.M = b.D.β^2*(b.D.ρ/hardStart b.D.N)/(SKSharp.radius b.D.N)^3 :=
    SKSharp.UpperFlank.physical_clockMass (D := b.D) (by omega : 0 < b.D.N) rfl
  have hM : b.M = f.β^2*b.A/b.r^3 := by
    rw [hc,hβ]
  have hβ0 : 0 < f.β := by linarith [f.β₁]
  have hMp : 0 < b.M := by rw [hM]; exact div_pos (mul_pos (pow_pos hβ0 2) hA0) (pow_pos hr 3)
  have hL : 1 ≤ b.L := by
    unfold SKSharp.Twig.Band.L
    have : 0 ≤ Real.log b.A := Real.log_nonneg hA1
    linarith
  exact ⟨hN,hr,hA1,hM,hMp,hL,
    (Real.rpow_nonneg hA0.le _).trans b.floor,b.cap⟩

private theorem earlyLongOriginal_sub_cdf {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) :
    b.η ≤ (freeMeasure b.D).restrict (cdfBand b.D b.h) := by
  change earlyLongOriginal b.O b.D f.top b.h f.K.far b.U ≤
    (freeMeasure b.D).restrict (cdfBand b.D b.h)
  unfold earlyLongOriginal
  exact Measure.restrict_le_self.trans
    (coarseRetainedBand_le.trans
      (Measure.restrict_le_self.trans (baseBand_le b.O b.D f.top b.A b.h).2))

private theorem twig_ordL_pointwise {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f)
    (k : ℕ) (hSlope : SKSharp.Twig.Slope b k) (hSum : SKSharp.Twig.SumControl b)
    (hRaw : SKSharp.Twig.OrdRaw b) (π : Measure (SKSharp.Twig.PairZ))
    (hOrd : SKSharp.Twig.Ord b π) (e : SKSharp.Twig.Arm 1) :
    ∀ᵐ z ∂(SKSharp.Twig.selected b π),
      |SKSharp.Twig.ordL b e z| ≤ 32*SKSharp.Twig.rate k 0*b.H^2*
        SKSharp.Path.replicaMoment b.D z.2 1 2 := by
  let χ := SKSharp.Twig.selected b π
  have hχ : χ ≤ π := by
    dsimp [χ,SKSharp.Twig.selected]
    exact SKSharp.UpperFlank.selectedPairList_le _ _ _ _ _ _
  have hGeom : SKSharp.UpperFlank.ActualOrderedGeometry b.D
      (earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U)
      (earlyLongKeep b.D b.h f.K.far f.C) b.H b.W (nativeNearHeight b.D) π := hOrd
  have hPair : ∀ᵐ z ∂χ, z.2 < z.1 ∧
      (varianceMap b.D z.1:ℝ)-(varianceMap b.D z.2:ℝ) ≤ b.H ∧
      (freeMeasure b.D).real (Icc z.2 z.1) ≤ b.H := by
    filter_upwards [hGeom.pair.filter_mono (ae_mono hχ)] with z hz
    rcases hz with ⟨ho,hs1,hs2,hlen,hw,he,hv,hc,hf,hm⟩
    exact ⟨ho,hv,hf⟩
  have hH : 0 ≤ b.H := by
    change 0 ≤ rankWidth b.r b.A
    unfold rankWidth
    exact mul_nonneg (twig_band_facts b).2.1.le
      (Real.rpow_nonneg (by linarith [(twig_band_facts b).2.2.1]) _)
  have hA : 0 < b.A := lt_of_lt_of_le (by norm_num) (twig_band_facts b).2.2.1
  filter_upwards [hPair] with z hz
  obtain ⟨hzord,hVar,hFree⟩ := hz
  have hIoc : (freeMeasure b.D).real (Ioc z.2 z.1) ≤ b.H := by
    let : IsFiniteMeasure (freeMeasure b.D) := by unfold freeMeasure; infer_instance
    exact (measureReal_mono Ioc_subset_Icc_self).trans hFree
  have hslope : b.slope z.2 z.1 ≤ 2*b.H := by
    unfold SKSharp.Twig.Band.slope
    nlinarith [hVar,hIoc]
  have hrate : 0 ≤ SKSharp.Twig.rate k 0 := by unfold SKSharp.Twig.rate; positivity
  have hM2 : 0 ≤ SKSharp.Path.replicaMoment b.D z.2 1 2 := by
    unfold SKSharp.Path.replicaMoment
    exact integral_nonneg fun _ => by positivity
  have hcoeff : ∀ U : SKSharp.Twig.Tree 1, e.valid z.2 U →
      |SKSharp.Twig.coeff b e (fun _ => z.2) z.1 U-
        SKSharp.Twig.coeff b e (fun _ => z.2) z.2 U| ≤ SKSharp.Twig.rate k 0*(2*b.H) := by
    intro U hU
    have h := (hSlope 0 1 (by omega) e (fun _ => z.2) monotone_const U hU
      z.2 z.1 (fun _ => le_rfl) hzord.le).2
    exact h.trans (mul_le_mul_of_nonneg_left hslope hrate)
  have hB0 : 0 ≤ (SKSharp.Twig.rate k 0*(2*b.H))*(2*b.H*SKSharp.Path.replicaMoment b.D z.2 1 2) :=
    mul_nonneg (mul_nonneg hrate (mul_nonneg (by norm_num) hH))
      (mul_nonneg (mul_nonneg (by norm_num) hH) hM2)
  have hEach : ∀ U : SKSharp.Twig.Tree 1, e.valid z.2 U →
      |SKSharp.Twig.coeff b e (fun _ => z.2) z.1 U *
          SKSharp.Twig.raw b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 U -
        SKSharp.Twig.coeff b e (fun _ => z.2) z.2 U *
          SKSharp.Twig.raw b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 U| ≤
        (SKSharp.Twig.rate k 0*(2*b.H))*(2*b.H*SKSharp.Path.replicaMoment b.D z.2 1 2) := by
    intro U hU
    have hrw := hRaw e z.2 U hU
    have hrawnn : 0 ≤ 2*b.H*SKSharp.Path.replicaMoment b.D z.2 1 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hH) hM2
    have heq : SKSharp.Twig.coeff b e (fun _ => z.2) z.1 U *
          SKSharp.Twig.raw b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 U -
        SKSharp.Twig.coeff b e (fun _ => z.2) z.2 U *
          SKSharp.Twig.raw b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 U =
        (SKSharp.Twig.coeff b e (fun _ => z.2) z.1 U-
        SKSharp.Twig.coeff b e (fun _ => z.2) z.2 U) *
        SKSharp.Twig.raw b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 U := by ring
    rw [heq,abs_mul]
    exact mul_le_mul (hcoeff U hU) hrw (abs_nonneg _) (mul_nonneg hrate (mul_nonneg (by norm_num) hH))
  have hsum := hSum 1 e (fun _ => z.2) monotone_const (SKSharp.Twig.clipG b z.2)
    z.2 z.1 z.2 z.2 (fun _ => le_rfl) hzord.le (fun _ => le_rfl) le_rfl _ hB0 hEach
  have hEq : SKSharp.Twig.ordL b e z =
      SKSharp.Twig.group b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 z.2 -
      SKSharp.Twig.group b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.1 z.2 := rfl
  rw [hEq,abs_sub_comm]
  calc _ ≤ 8*((SKSharp.Twig.rate k 0*(2*b.H))*(2*b.H*SKSharp.Path.replicaMoment b.D z.2 1 2)) := hsum
    _ = 32*SKSharp.Twig.rate k 0*b.H^2*SKSharp.Path.replicaMoment b.D z.2 1 2 := by ring

private theorem twig_final_scale {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f)
    (k : ℕ) (C : ℝ) (hC : 1 ≤ C) (V : ℝ) (hV0 : 0 ≤ V) (hVle : V ≤ 2) :
    32*SKSharp.Twig.rate k 0*b.H^2 *
        ((C*b.L^2/b.M)^(2/3:ℝ)*V^(1/3:ℝ)) ≤
      (max 1 (64*(2:ℝ)^k*C))*b.L^2*(b.r^4*b.A^(-(3/100:ℝ))) := by
  obtain ⟨hN,hr,hA1,hM,hMp,hL,hv,hv1⟩ := twig_band_facts b
  have hA : 0 < b.A := by linarith
  have hL0 : 0 ≤ b.L := by linarith
  have hHsq : b.H^2 = b.r^2*b.A^(1/125:ℝ) := by
    have hw : (b.A^(1/250:ℝ))^2 = b.A^(1/125:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
      congr 1
      norm_num
    change (rankWidth b.r b.A)^2 = _
    unfold rankWidth
    rw [mul_pow,hw]
  have hβsq : 1 ≤ f.β^2 := by nlinarith [f.β₁]
  have hMa : b.A/b.r^3 ≤ b.M := by
    rw [hM]
    calc b.A/b.r^3 = 1*(b.A/b.r^3) := by ring
      _ ≤ f.β^2*(b.A/b.r^3) := mul_le_mul_of_nonneg_right hβsq
        (div_nonneg hA.le (pow_nonneg hr.le 3))
      _ = f.β^2*b.A/b.r^3 := by ring
  have hAover : 0 < b.A/b.r^3 := div_pos hA (pow_pos hr 3)
  have hInv : b.M⁻¹ ≤ b.r^3/b.A := by
    calc b.M⁻¹ = 1/b.M := by ring
      _ ≤ 1/(b.A/b.r^3) := one_div_le_one_div_of_le hAover hMa
      _ = b.r^3/b.A := by field_simp
  let X := C*b.L^2/b.M
  let Y := C*b.L^2*(b.r^3/b.A)
  have hCL0 : 0 ≤ C*b.L^2 := mul_nonneg (by linarith) (sq_nonneg b.L)
  have hXY : X ≤ Y := by
    dsimp [X,Y]
    calc C*b.L^2/b.M = C*b.L^2*b.M⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ C*b.L^2*(b.r^3/b.A) := mul_le_mul_of_nonneg_left hInv hCL0
  have hX0 : 0 ≤ X := div_nonneg hCL0 hMp.le
  have hY0 : 0 ≤ Y := mul_nonneg hCL0 (div_nonneg (pow_nonneg hr.le 3) hA.le)
  have hpowX : X^(2/3:ℝ) ≤ Y^(2/3:ℝ) :=
    Real.rpow_le_rpow hX0 hXY (by norm_num)
  have hLpow : (b.L^2)^(2/3:ℝ) = b.L^(4/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have hrpow : (b.r^3)^(2/3:ℝ) = b.r^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hYpow : Y^(2/3:ℝ) = C^(2/3:ℝ)*b.L^(4/3:ℝ)*b.r^2*b.A^(-(2/3:ℝ)) := by
    calc Y^(2/3:ℝ) = (C*b.L^2)^(2/3:ℝ)*(b.r^3/b.A)^(2/3:ℝ) := by
          dsimp [Y]
          rw [Real.mul_rpow hCL0 (div_nonneg (pow_nonneg hr.le 3) hA.le)]
      _ = C^(2/3:ℝ)*(b.L^2)^(2/3:ℝ)*((b.r^3)^(2/3:ℝ))/(b.A^(2/3:ℝ)) := by
          rw [Real.mul_rpow (by linarith) (sq_nonneg b.L),
            Real.div_rpow (pow_nonneg hr.le 3) hA.le]
          ring
      _ = C^(2/3:ℝ)*b.L^(4/3:ℝ)*b.r^2*b.A^(-(2/3:ℝ)) := by
          rw [hLpow, hrpow, Real.rpow_neg hA.le]
          ring
  have hCpow : C^(2/3:ℝ) ≤ C := by
    calc C^(2/3:ℝ) ≤ C^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = C := Real.rpow_one C
  have hLpow_le : b.L^(4/3:ℝ) ≤ b.L^2 := by
    calc b.L^(4/3:ℝ) ≤ b.L^(2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = b.L^2 := by norm_num [Real.rpow_natCast]
  have hVpow : V^(1/3:ℝ) ≤ 2 := by
    calc V^(1/3:ℝ) ≤ (2:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow hV0 hVle (by norm_num)
      _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hAneg : 0 ≤ b.A^(-(2/3:ℝ)) := Real.rpow_nonneg hA.le _
  have hCL : C^(2/3:ℝ)*b.L^(4/3:ℝ) ≤ C*b.L^2 :=
    mul_le_mul hCpow hLpow_le (Real.rpow_nonneg hL0 _) (by linarith)
  have hprod : Y^(2/3:ℝ)*V^(1/3:ℝ) ≤
      2*C*b.L^2*b.r^2*b.A^(-(2/3:ℝ)) := by
    rw [hYpow]
    calc (C^(2/3:ℝ)*b.L^(4/3:ℝ)*b.r^2*b.A^(-(2/3:ℝ)))*V^(1/3:ℝ)
        ≤ (C*b.L^2*b.r^2*b.A^(-(2/3:ℝ)))*V^(1/3:ℝ) := by
          apply mul_le_mul_of_nonneg_right
          · have hCLr := mul_le_mul_of_nonneg_right hCL (sq_nonneg b.r)
            exact mul_le_mul_of_nonneg_right hCLr hAneg
          · exact Real.rpow_nonneg hV0 _
      _ ≤ (C*b.L^2*b.r^2*b.A^(-(2/3:ℝ)))*2 :=
          mul_le_mul_of_nonneg_left hVpow (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith) (sq_nonneg b.L)) (sq_nonneg b.r)) hAneg)
      _ = 2*C*b.L^2*b.r^2*b.A^(-(2/3:ℝ)) := by ring
  have hAexp : b.A^(1/125:ℝ)*b.A^(-(2/3:ℝ)) = b.A^(-(247/375:ℝ)) := by
    rw [← Real.rpow_add hA]
    congr 1
    norm_num
  have hAord : b.A^(-(247/375:ℝ)) ≤ b.A^(-(3/100:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hrate : 0 ≤ SKSharp.Twig.rate k 0 := by unfold SKSharp.Twig.rate; positivity
  have hpre : 32*SKSharp.Twig.rate k 0*b.H^2*(X^(2/3:ℝ)*V^(1/3:ℝ)) ≤
      64*SKSharp.Twig.rate k 0*C*b.L^2*b.r^4*b.A^(-(247/375:ℝ)) := by
    calc _ ≤ 32*SKSharp.Twig.rate k 0*b.H^2 *
          (2*C*b.L^2*b.r^2*b.A^(-(2/3:ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg
              (mul_nonneg (by norm_num) hrate) (sq_nonneg b.H))
            calc X^(2/3:ℝ)*V^(1/3:ℝ) ≤ Y^(2/3:ℝ)*V^(1/3:ℝ) :=
                  mul_le_mul_of_nonneg_right hpowX (Real.rpow_nonneg hV0 _)
              _ ≤ 2*C*b.L^2*b.r^2*b.A^(-(2/3:ℝ)) := hprod
      _ = 64*SKSharp.Twig.rate k 0*C*b.L^2*b.r^4*b.A^(-(247/375:ℝ)) := by
          rw [hHsq]
          calc 32*SKSharp.Twig.rate k 0*(b.r^2*b.A^(1/125:ℝ))*
                (2*C*b.L^2*b.r^2*b.A^(-(2/3:ℝ)))
              = 64*SKSharp.Twig.rate k 0*C*b.L^2*b.r^4*
                  (b.A^(1/125:ℝ)*b.A^(-(2/3:ℝ))) := by ring
            _ = _ := by rw [hAexp]
  have hcoef : 0 ≤ 64*SKSharp.Twig.rate k 0*C*b.L^2*b.r^4 := by positivity
  have hscaled : 32*SKSharp.Twig.rate k 0*b.H^2*(X^(2/3:ℝ)*V^(1/3:ℝ)) ≤
      64*SKSharp.Twig.rate k 0*C*b.L^2*b.r^4*b.A^(-(3/100:ℝ)) :=
    hpre.trans (mul_le_mul_of_nonneg_left hAord hcoef)
  have hrateEq : SKSharp.Twig.rate k 0 = (2:ℝ)^k := by
    simp [SKSharp.Twig.rate]
  have hcoefMax : 64*SKSharp.Twig.rate k 0*C ≤ max 1 ((64:ℝ)*(2:ℝ)^k*C) := by
    rw [hrateEq]
    exact le_max_right _ _
  have hscaleMax : 64*SKSharp.Twig.rate k 0*C*b.L^2*b.r^4*b.A^(-(3/100:ℝ)) ≤
      (max 1 ((64:ℝ)*(2:ℝ)^k*C))*b.L^2*(b.r^4*b.A^(-(3/100:ℝ))) := by
    calc _ = (64*SKSharp.Twig.rate k 0*C)*(b.L^2*(b.r^4*b.A^(-(3/100:ℝ)))) := by ring
      _ ≤ (max 1 ((64:ℝ)*(2:ℝ)^k*C))*(b.L^2*(b.r^4*b.A^(-(3/100:ℝ)))) :=
        mul_le_mul_of_nonneg_right hcoefMax (mul_nonneg (sq_nonneg b.L)
          (mul_nonneg (pow_nonneg hr.le 4) (Real.rpow_nonneg hA.le _)))
      _ = _ := by ring
  exact hscaled.trans hscaleMax

private theorem clip_measurable (D : Trial) (hρ : 0 < D.ρ) (H : ℝ)
    (σ τ : Configuration D.N) :
    Measurable (fun q : Level => SKSharp.UpperFlank.centeredPairClipAt D H q σ τ) := by
  have hclip : Continuous (SKUpper.clip H) := by
    unfold SKUpper.clip
    exact continuous_const.max (continuous_const.min continuous_id)
  have hmean : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).measurable
  unfold SKSharp.UpperFlank.centeredPairClipAt
  exact (hclip.measurable.comp (measurable_const.sub hmean)).sub
    (SKSharp.UpperFlank.clipMeanAt_measurable D hρ H)

private theorem freeMeasure_mass (D : Trial) : (freeMeasure D) univ ≤ 1 := by
  rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [D.floorRange.1])

private theorem replicaMoment_nonneg (D : Trial) (q : Level) (k : ℕ) :
    0 ≤ SKSharp.Path.replicaMoment D q 1 k := by
  unfold SKSharp.Path.replicaMoment
  exact integral_nonneg fun _ => by positivity

private theorem twig_main {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f)
    (k : ℕ) (C : ℝ) (hC : 1 ≤ C) (hBorel : SKSharp.Twig.Borel b)
    (hSum : SKSharp.Twig.SumControl b) (hSlope : SKSharp.Twig.Slope b k)
    (hRaw : SKSharp.Twig.OrdRaw b) (hCube : SKSharp.Twig.Cube b C)
    (π : Measure (SKSharp.Twig.PairZ)) (hOrd : SKSharp.Twig.Ord b π)
    (e : SKSharp.Twig.Arm 1) :
    SKSharp.Twig.Pay (SKSharp.Twig.selected b π) (SKSharp.Twig.ordL b e)
      ((max 1 (64*(2:ℝ)^k*C))*b.L^2*(b.r^4*b.A^(-(3/100:ℝ)))) := by
  let χ := SKSharp.Twig.selected b π
  have hχπ : χ ≤ π := by
    dsimp [χ,SKSharp.Twig.selected]
    exact SKSharp.UpperFlank.selectedPairList_le _ _ _ _ _ _
  have hGeom : SKSharp.UpperFlank.ActualOrderedGeometry b.D
      (earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U)
      (earlyLongKeep b.D b.h f.K.far f.C) b.H b.W (nativeNearHeight b.D) π := hOrd
  have : IsFiniteMeasure π := hGeom.finite
  have : IsFiniteMeasure χ := isFiniteMeasure_of_le _ hχπ
  let ζ : Measure Level := χ.map Prod.snd
  have hζη : ζ ≤ b.η :=
    (Measure.map_mono hχπ measurable_snd).trans
      (hGeom.earlier.trans Measure.restrict_le_self)
  have : IsFiniteMeasure ζ := by dsimp [ζ]; infer_instance

  have hmass : ζ.real univ ≤ 2 := by
    have h1 : ζ univ ≤ 1 :=
      (hζη univ).trans ((earlyLongOriginal_sub_cdf b univ).trans
        ((Measure.restrict_le_self univ).trans (freeMeasure_mass b.D)))
    have h2 : ζ.real univ ≤ 1 := by
      unfold Measure.real
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (h1.trans_eq ENNReal.ofReal_one.symm)
    linarith
  have hmass0 : 0 ≤ ζ.real univ := measureReal_nonneg

  obtain ⟨hM3int,hM3bd⟩ := hCube ζ hζη
  let a : Level → ℝ := fun q => SKSharp.Path.replicaMoment b.D q 1 3
  have ha0 : ∀ q, 0 ≤ a q := fun q => replicaMoment_nonneg b.D q 3
  have hM3bd' : ∫ q, a q ∂ζ ≤ C*b.L^2/b.M := by
    have : listAbs ζ a = ∫ q, a q ∂ζ := by
      unfold listAbs
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => abs_of_nonneg (ha0 q))
    rw [← this]; exact hM3bd
  obtain ⟨hgInt,hgBd⟩ := holder_two_thirds ζ ha0 hM3int
  let g : Level → ℝ := fun q => a q^(2/3:ℝ)
  let K : ℝ := 32*SKSharp.Twig.rate k 0*b.H^2
  have hK0 : 0 ≤ K := by
    have : 0 ≤ SKSharp.Twig.rate k 0 := by unfold SKSharp.Twig.rate; positivity
    positivity
  have hgχ : Integrable (fun z : SKSharp.Twig.PairZ => g z.2) χ :=
    (integrable_map_measure hgInt.aestronglyMeasurable measurable_snd.aemeasurable).1 hgInt

  have hpt : ∀ᵐ z ∂χ, |SKSharp.Twig.ordL b e z| ≤ K*g z.2 := by
    filter_upwards [twig_ordL_pointwise b k hSlope hSum hRaw π hOrd e] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left (replicaMoment_two_le_three b.D z.2) hK0)

  have hPair : ∀ᵐ z ∂χ, z.2 < z.1 :=
    (hGeom.pair.filter_mono (ae_mono hχπ)).mono fun z hz => hz.1
  have hGm : ∀ y, Measurable fun z : SKSharp.Twig.PairZ => SKSharp.Twig.clipG b z.2 y := by
    intro y
    exact (clip_measurable b.D b.ht.1 b.H _ _).comp measurable_snd
  have hm1 : AEStronglyMeasurable (fun z : SKSharp.Twig.PairZ =>
      SKSharp.Twig.group b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.2 z.2) χ :=
    hBorel SKSharp.Twig.PairZ 1 e (fun z _ => z.2) (fun z => SKSharp.Twig.clipG b z.2)
      (fun z => z.2) (fun z => z.2) (fun _ => measurable_snd) hGm measurable_snd measurable_snd χ
      (Filter.Eventually.of_forall fun z => ⟨monotone_const, fun _ => ⟨le_rfl,le_rfl⟩⟩)
  have hm2 : AEStronglyMeasurable (fun z : SKSharp.Twig.PairZ =>
      SKSharp.Twig.group b e (fun _ => z.2) (SKSharp.Twig.clipG b z.2) z.1 z.2) χ :=
    hBorel SKSharp.Twig.PairZ 1 e (fun z _ => z.2) (fun z => SKSharp.Twig.clipG b z.2)
      (fun z => z.1) (fun z => z.2) (fun _ => measurable_snd) hGm measurable_fst measurable_snd χ
      (hPair.mono fun z hz => ⟨monotone_const, fun _ => ⟨hz.le,le_rfl⟩⟩)
  have hmeas : AEStronglyMeasurable (SKSharp.Twig.ordL b e) χ := hm1.sub hm2
  have hInt : Integrable (SKSharp.Twig.ordL b e) χ :=
    Integrable.mono' (hgχ.const_mul K) hmeas (hpt.mono fun z hz => by
      rw [Real.norm_eq_abs]; exact hz)
  refine ⟨hInt,?_⟩
  have h1 : listAbs χ (SKSharp.Twig.ordL b e) ≤ ∫ z, K*g z.2 ∂χ :=
    integral_mono_ae hInt.abs (hgχ.const_mul K) hpt
  have h2 : ∫ z, K*g z.2 ∂χ = K*∫ q, g q ∂ζ := by
    rw [integral_const_mul, integral_map measurable_snd.aemeasurable hgInt.aestronglyMeasurable]
  have h3 : ∫ q, g q ∂ζ ≤ (C*b.L^2/b.M)^(2/3:ℝ)*(ζ.real univ)^(1/3:ℝ) := by
    refine hgBd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hmass0 _))
    exact Real.rpow_le_rpow (integral_nonneg ha0) hM3bd' (by norm_num)
  calc listAbs χ (SKSharp.Twig.ordL b e) ≤ K*∫ q, g q ∂ζ := h1.trans_eq h2
    _ ≤ K*((C*b.L^2/b.M)^(2/3:ℝ)*(ζ.real univ)^(1/3:ℝ)) := mul_le_mul_of_nonneg_left h3 hK0
    _ ≤ _ := twig_final_scale b k C hC _ hmass0 hmass

public theorem TwigOrdScalar : SKSharp.Twig.OrdScalarStatement := by
  intro f k C hC
  refine ⟨max 1 (64*(2:ℝ)^k*C), le_max_left _ _, Filter.Eventually.of_forall fun n b _ => ?_⟩
  intro hBorel hSum hSlope hRaw hCube π hOrd e
  exact twig_main b k C hC hBorel hSum hSlope hRaw hCube π hOrd e

end SKSharp.Short.Proofs
