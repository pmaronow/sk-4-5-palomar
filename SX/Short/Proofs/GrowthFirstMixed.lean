module
public import SX.Short.Statements.GrowthPartition

namespace SKSharp.Short.Proofs

open scoped Classical
open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal Topology

noncomputable section

private lemma meas_clip {α : Type*} [MeasurableSpace α] (H : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => SKUpper.clip H (f x)) := by
  have hc : Continuous (SKUpper.clip H) := by
    unfold SKUpper.clip
    fun_prop
  exact Measurable.comp (g := SKUpper.clip H) (f := f) hc.measurable hf

private lemma meas_raw {T : Type} [MeasurableSpace T] (D : SKUpper.Trial)
    {q : T → SKUpper.Level} (hq : Measurable q) :
    Measurable (fun x : SKUpper.Sample D × T => SKSharp.UpperFlank.rawPlanted D (q x.2) x.1) :=
  Measurable.comp (g := Function.uncurry (SKSharp.UpperFlank.rawPlanted D))
    (f := fun x : SKUpper.Sample D × T => (q x.2, x.1))
    (SKSharp.UpperFlank.rawPlanted_joint D) ((hq.comp measurable_snd).prodMk measurable_fst)

private lemma meas_cm {T : Type} [MeasurableSpace T] (D : SKUpper.Trial) (hρ : 0 < D.ρ)
    (H : ℝ) {q : T → SKUpper.Level} (hq : Measurable q) :
    Measurable (fun x : SKUpper.Sample D × T => SKSharp.UpperFlank.clipMeanAt D H (q x.2)) :=
  Measurable.comp (g := SKSharp.UpperFlank.clipMeanAt D H) (f := fun x : SKUpper.Sample D × T => q x.2)
    (SKSharp.UpperFlank.clipMeanAt_measurable D hρ H) (hq.comp measurable_snd)

private lemma meas_cm1 {T : Type} [MeasurableSpace T] (D : SKUpper.Trial) (hρ : 0 < D.ρ)
    (H : ℝ) {q : T → SKUpper.Level} (hq : Measurable q) :
    Measurable (fun z => SKSharp.UpperFlank.clipMeanAt D H (q z)) :=
  Measurable.comp (g := SKSharp.UpperFlank.clipMeanAt D H) (f := q)
    (SKSharp.UpperFlank.clipMeanAt_measurable D hρ H) hq

private lemma var_sub_le_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    variance (fun ω => f ω - g ω) μ ≤ 2 * variance f μ + 2 * variance g μ := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hgi : Integrable g μ := hg.integrable one_le_two
  have hmeas : AEMeasurable (fun ω => f ω - g ω) μ := hf.aemeasurable.sub hg.aemeasurable
  have hsub : ∫ ω, (f ω - g ω) ∂μ = (∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ := integral_sub hfi hgi
  have hA : Integrable (fun ω => (f ω - ∫ x, f x ∂μ) ^ 2) μ :=
    (hf.sub (memLp_const _)).integrable_sq
  have hB : Integrable (fun ω => (g ω - ∫ x, g x ∂μ) ^ 2) μ :=
    (hg.sub (memLp_const _)).integrable_sq
  have hAB : Integrable (fun ω => (f ω - g ω - ((∫ x, f x ∂μ) - ∫ x, g x ∂μ)) ^ 2) μ :=
    ((hf.sub hg).sub (memLp_const _)).integrable_sq
  have hmono : ∫ ω, (f ω - g ω - ((∫ x, f x ∂μ) - ∫ x, g x ∂μ)) ^ 2 ∂μ ≤
      ∫ ω, (2 * (f ω - ∫ x, f x ∂μ) ^ 2 + 2 * (g ω - ∫ x, g x ∂μ) ^ 2) ∂μ :=
    integral_mono hAB ((hA.const_mul 2).add (hB.const_mul 2)) fun ω => by
      nlinarith [sq_nonneg ((f ω - ∫ x, f x ∂μ) + (g ω - ∫ x, g x ∂μ))]
  rw [integral_add (hA.const_mul 2) (hB.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  have e1 : variance (fun ω => f ω - g ω) μ =
      ∫ ω, (f ω - g ω - ((∫ x, f x ∂μ) - ∫ x, g x ∂μ)) ^ 2 ∂μ := by
    rw [variance_eq_integral hmeas, hsub]
  rw [e1, variance_eq_integral hf.aemeasurable, variance_eq_integral hg.aemeasurable]
  linarith

private lemma mul_abs_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x| * |y| ≤ 1 := by
  nlinarith [abs_nonneg x, abs_nonneg y]

private lemma phys_prob (D : SKUpper.Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private lemma param_integral_memLp {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [IsFiniteMeasure μ]
    (G : Ω × T → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ x z, |G (x, z)| ≤ C) :
    (∀ x, Integrable (fun z => G (x, z)) μ) ∧ MemLp (fun x => ∫ z, G (x, z) ∂μ) 2 P := by
  have hint : ∀ x, Integrable (fun z => G (x, z)) μ := fun x =>
    Integrable.of_bound (C := C)
      (hG.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC x z)
  refine ⟨hint, MemLp.of_bound
    (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    (C * μ.real univ) (Eventually.of_forall fun x => ?_)⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => G (x, z)) (C := C)
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC x z)
  simpa [Real.norm_eq_abs] using h

private lemma prod4_le {x y z w B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ B)
    (hw : |w| ≤ 4) (hB : 0 ≤ B) : |x * y * z * w| ≤ 4 * B := by
  rw [abs_mul, abs_mul, abs_mul]
  have h1 : |x| * |y| ≤ 1 := mul_abs_le_one hx hy
  have h2 : |x| * |y| * |z| ≤ 1 * B := mul_le_mul h1 hz (abs_nonneg _) zero_le_one
  have h3 : |x| * |y| * |z| * |w| ≤ 1 * B * 4 :=
    mul_le_mul h2 hw (abs_nonneg _) (by linarith)
  linarith

private lemma clip_abs_le_of (H x : ℝ) (hH : 0 ≤ H) : |SKUpper.clip H x| ≤ H := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hH).trans hH) (min_le_left _ _)⟩

private lemma clipMean_abs_le (D : SKUpper.Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    |SKSharp.UpperFlank.clipMeanAt D H q| ≤ H := by
  have := phys_prob D
  have h := norm_integral_le_of_norm_le_const (μ := physicalLaw D)
    (f := fun z => SKSharp.UpperFlank.pairClipAt D H q z) (C := H)
    (Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using SKSharp.UpperFlank.pairClipAt_abs_le D hH q z)
  simpa [SKSharp.UpperFlank.clipMeanAt, Real.norm_eq_abs] using h

private lemma le_cdf_of_pin {D : SKUpper.Trial} {v : ℝ} {y : Level}
    (h : y ∈ SKSharp.UpperFlank.pinCarrier D v) : v ≤ cdf D y := by
  unfold SKSharp.UpperFlank.pinCarrier at h
  exact h.2.2

private lemma pointwise_alg (a g X cm r H W F c : ℝ) (hH : H ≠ 0)
    (h : H * W * F = g * (X * r - cm * r) + H * W * c) :
    a * (H * W * F) = (a * g * X * r - H * (a * g * (cm / H) * r)) + a * (H * W * c) := by
  have e : H * (a * g * (cm / H) * r) = a * g * cm * r := by
    field_simp
  rw [h, e]
  ring

private lemma fam_U {T : Type} [MeasurableSpace T] (D : SKUpper.Trial) {H : ℝ} (hH : 0 ≤ H)
    (η : Measure T) [IsFiniteMeasure η] {q t : T → Level} (hq : Measurable q)
    (ht : Measurable t) (a g : T → ℝ) (ha : Measurable a) (hg : Measurable g)
    (haB : ∀ z, |a z| ≤ 1) (hg1 : ∀ z, |g z| ≤ 1) :
    (∀ p, Integrable (fun z => a z * g z * SKUpper.clip H
        (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p) η) ∧
    MemLp (fun p => ∫ z, a z * g z * SKUpper.clip H
        (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p ∂η)
      2 (physicalLaw D) := by
  have := phys_prob D
  have hAa : Measurable (fun x : SKUpper.Sample D × T => a x.2) := ha.comp measurable_snd
  have hGg : Measurable (fun x : SKUpper.Sample D × T => g x.2) := hg.comp measurable_snd
  have hC : Measurable (fun x : SKUpper.Sample D × T =>
      SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q x.2) x.1)) :=
    meas_clip H (meas_raw D hq)
  have hG : Measurable (fun x : SKUpper.Sample D × T => a x.2 * g x.2 *
      SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q x.2) x.1) *
      SKSharp.UpperFlank.rawPlanted D (t x.2) x.1) :=
    ((hAa.mul hGg).mul hC).mul (meas_raw D ht)
  exact param_integral_memLp (physicalLaw D) η _ hG (4 * H)
    (fun x z => prod4_le (haB z) (hg1 z) (clip_abs_le_of H _ hH)
      (SKSharp.UpperFlank.rawPlanted_bound D _ _) hH)

private lemma fam_X {T : Type} [MeasurableSpace T] (D : SKUpper.Trial) {H : ℝ}
    (hH : 0 < H) (hρ : 0 < D.ρ) (η : Measure T) [IsFiniteMeasure η] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) (a g : T → ℝ) (ha : Measurable a)
    (hg : Measurable g) (haB : ∀ z, |a z| ≤ 1) (hg1 : ∀ z, |g z| ≤ 1) :
    (∀ p, Integrable (fun z => a z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p) η) ∧
    MemLp (fun p => ∫ z, a z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p ∂η) 2 (physicalLaw D) := by
  have := phys_prob D
  have hAa : Measurable (fun x : SKUpper.Sample D × T => a x.2) := ha.comp measurable_snd
  have hGg : Measurable (fun x : SKUpper.Sample D × T => g x.2) := hg.comp measurable_snd
  have hG : Measurable (fun x : SKUpper.Sample D × T => a x.2 * g x.2 *
      (SKSharp.UpperFlank.clipMeanAt D H (q x.2) / H) *
      SKSharp.UpperFlank.rawPlanted D (t x.2) x.1) :=
    ((hAa.mul hGg).mul ((meas_cm D hρ H hq).div_const H)).mul (meas_raw D ht)
  have hXb : ∀ z, |SKSharp.UpperFlank.clipMeanAt D H (q z) / H| ≤ 1 := fun z => by
    rw [abs_div, abs_of_pos hH, div_le_one hH]
    exact clipMean_abs_le D hH.le (q z)
  exact param_integral_memLp (physicalLaw D) η _ hG (4 * 1)
    (fun x z => prod4_le (haB z) (hg1 z) (hXb z)
      (SKSharp.UpperFlank.rawPlanted_bound D _ _) zero_le_one)

private lemma fam_K {T : Type} [MeasurableSpace T] {H W Cc : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W)
    (η χ : Measure T) (hηχ : η ≤ χ) [IsFiniteMeasure η] (c a : T → ℝ) (ha : Measurable a)
    (hc : Measurable c) (haB : ∀ z, |a z| ≤ 1) (hcB : ∀ᵐ z ∂χ, |c z| ≤ Cc) :
    Integrable (fun z => a z * (H * W * c z)) η := by
  have hHW0 : 0 ≤ H * W := mul_nonneg hH hW
  have hae : ∀ᵐ z ∂η, ‖a z * (H * W * c z)‖ ≤ H * W * |Cc| :=
    (Filter.Eventually.filter_mono (ae_mono hηχ) hcB).mono fun z hz => by
      have h1 : |c z| ≤ |Cc| := hz.trans (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hHW0]
      calc |a z| * (H * W * |c z|) ≤ 1 * (H * W * |Cc|) :=
            mul_le_mul (haB z) (mul_le_mul_of_nonneg_left h1 hHW0)
              (mul_nonneg hHW0 (abs_nonneg _)) zero_le_one
        _ = H * W * |Cc| := one_mul _
  exact Integrable.of_bound (C := H * W * |Cc|)
    ((ha.mul (measurable_const.mul hc)).aestronglyMeasurable) hae

set_option maxHeartbeats 1000000 in
private lemma core_partition {T I : Type} [MeasurableSpace T] [Fintype I]
    (D : SKUpper.Trial) (hD : MomentTrial D) (hρ : 0 < D.ρ) {v : ℝ} (hv : 0 < v)
    (χ : Measure T) [IsFiniteMeasure χ] (hMass : χ.real univ ≤ 2 * v)
    {q t : T → Level} (hq : Measurable q) (ht : Measurable t)
    (h₁ : χ.map q ≤ freeMeasure D) (h₂ : χ.map t ≤ freeMeasure D)
    (hCar : ∀ᵐ z ∂χ, t z ∈ SKSharp.UpperFlank.pinCarrier D v)
    {W H A L : ℝ} (hW : 0 < W) (hH : 0 < H) (hHW : H ≤ W) (hA : 1 ≤ A)
    (hMixed : SKSharp.UpperFlank.weightedMixedMoment D χ q t W 2 ≤
      L * A ^ (1/200 : ℝ) / clockMass D.N D.β D.ρ)
    {F : T → SKUpper.Sample D → ℝ} {g c : T → ℝ} {Cc : ℝ}
    (hF : ∀ z p, H * W * F z p = g z * (SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q z) p) *
        SKSharp.UpperFlank.rawPlanted D (t z) p -
        SKSharp.UpperFlank.clipMeanAt D H (q z) * SKSharp.UpperFlank.rawPlanted D (t z) p) +
        H * W * c z)
    (hg : Measurable g) (hg1 : ∀ z, |g z| ≤ 1) (hc : Measurable c)
    (hcB : ∀ᵐ z ∂χ, |c z| ≤ Cc)
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i, η i) ≤ χ)
    (a : I → T → ℝ) (ha : ∀ i, Measurable (a i)) (haB : ∀ i z, |a i z| ≤ 1) :
    (∀ i p, Integrable (fun z => a i z * (H * W * F z p)) (η i)) ∧
    (∀ i, MemLp (fun p => ∫ z, a i z * (H * W * F z p) ∂(η i)) 2 (physicalLaw D)) ∧
    (∑ i, variance (fun p => ∫ z, a i z * (H * W * F z p) ∂(η i)) (physicalLaw D)) ≤
      2 * ((8 * (L + 8)) * (W * A ^ (1/400 : ℝ)) ^ 2 / clockMass D.N D.β D.ρ) +
        2 * H ^ 2 * (64 / clockMass D.N D.β D.ρ) := by
  have hηχ : ∀ i, η i ≤ χ := fun i => by
    refine Measure.le_iff'.2 fun s => ?_
    have h1 : η i s ≤ ∑ j, η j s :=
      Finset.single_le_sum (f := fun j => η j s) (fun j _ => zero_le) (Finset.mem_univ i)
    have h2 : (∑ j, η j) s ≤ χ s := Measure.le_iff'.1 hDom s
    rw [Measure.finsetSum_apply] at h2
    exact h1.trans h2
  have hCM : Measurable (fun z => SKSharp.UpperFlank.clipMeanAt D H (q z)) :=
    meas_cm1 D hρ H hq
  have hwB : ∀ i z, |a i z * g z| ≤ 1 := fun i z => by
    rw [abs_mul]
    exact mul_abs_le_one (haB i z) (hg1 z)
  have hCMH : ∀ z, |SKSharp.UpperFlank.clipMeanAt D H (q z)| ≤ H :=
    fun z => clipMean_abs_le D hH.le (q z)
  have hXb : ∀ z, |SKSharp.UpperFlank.clipMeanAt D H (q z) / H| ≤ 1 := fun z => by
    rw [abs_div, abs_of_pos hH, div_le_one hH]
    exact hCMH z
  have hXw : ∀ i z, |a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H)| ≤ 1 :=
    fun i z => by
      rw [abs_mul]
      exact mul_abs_le_one (hwB i z) (hXb z)
  have hU := fun i => fam_U D hH.le (η i) hq ht (a i) g (ha i) hg (haB i) hg1
  have hX := fun i => fam_X D hH hρ (η i) hq ht (a i) g (ha i) hg (haB i) hg1
  have hKint : ∀ i, Integrable (fun z => a i z * (H * W * c z)) (η i) := fun i =>
    fam_K hH.le hW.le (η i) χ (hηχ i) c (a i) (ha i) hc (haB i) hcB

  have hdec : ∀ i p z, a i z * (H * W * F z p) =
      (a i z * g z * SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q z) p) *
          SKSharp.UpperFlank.rawPlanted D (t z) p -
        H * (a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
          SKSharp.UpperFlank.rawPlanted D (t z) p)) + a i z * (H * W * c z) :=
    fun i p z => pointwise_alg _ _ _ _ _ _ _ _ _ hH.ne' (hF z p)
  have hintegrable : ∀ i p, Integrable (fun z => a i z * (H * W * F z p)) (η i) := by
    intro i p
    have h2 : Integrable (fun z => H * (a i z * g z *
        (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p)) (η i) :=
      ((hX i).1 p).const_mul H
    exact (((hU i).1 p).sub h2 |>.add (hKint i)).congr
      (Eventually.of_forall fun z => (hdec i p z).symm)
  have hJ : ∀ i p, ∫ z, a i z * (H * W * F z p) ∂(η i) =
      (∫ z, a i z * g z * SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q z) p) *
          SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i)) -
        H * (∫ z, a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
          SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i)) +
        ∫ z, a i z * (H * W * c z) ∂(η i) := by
    intro i p
    have h1 := (hU i).1 p
    have h2 : Integrable (fun z => H * (a i z * g z *
        (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p)) (η i) :=
      ((hX i).1 p).const_mul H
    have h3 := hKint i
    calc ∫ z, a i z * (H * W * F z p) ∂(η i)
        = ∫ z, ((a i z * g z * SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q z) p) *
            SKSharp.UpperFlank.rawPlanted D (t z) p -
            H * (a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
              SKSharp.UpperFlank.rawPlanted D (t z) p)) +
            a i z * (H * W * c z)) ∂(η i) := by
          congr 1
          funext z
          exact hdec i p z
      _ = (∫ z, (a i z * g z * SKUpper.clip H (SKSharp.UpperFlank.rawPlanted D (q z) p) *
            SKSharp.UpperFlank.rawPlanted D (t z) p -
            H * (a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
              SKSharp.UpperFlank.rawPlanted D (t z) p)) ∂(η i)) +
          ∫ z, a i z * (H * W * c z) ∂(η i) := integral_add (h1.sub h2) h3
      _ = _ := by
          rw [integral_sub h1 h2, integral_const_mul]

  have hVJ : ∀ i, variance (fun p => ∫ z, a i z * (H * W * F z p) ∂(η i)) (physicalLaw D) =
      variance (fun p => (∫ z, a i z * g z * SKUpper.clip H
          (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
          ∂(η i)) - H * (∫ z, a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
          SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i))) (physicalLaw D) := by
    intro i
    have hfun : (fun p => ∫ z, a i z * (H * W * F z p) ∂(η i)) =
        fun p => ((∫ z, a i z * g z * SKUpper.clip H
          (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
          ∂(η i)) - H * (∫ z, a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
          SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i))) +
          ∫ z, a i z * (H * W * c z) ∂(η i) :=
      funext fun p => hJ i p
    rw [hfun]
    exact variance_add_const (((hU i).2.sub ((hX i).2.const_mul H)).aestronglyMeasurable) _
  have hsplit : ∀ i, variance (fun p => (∫ z, a i z * g z * SKUpper.clip H
        (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
        ∂(η i)) - H * (∫ z, a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i))) (physicalLaw D) ≤
      2 * variance (fun p => ∫ z, a i z * g z * SKUpper.clip H
          (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
          ∂(η i)) (physicalLaw D) +
      2 * (H ^ 2 * variance (fun p => ∫ z, a i z * g z *
          (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
          SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i)) (physicalLaw D)) := by
    intro i
    have h1 := var_sub_le_two (hU i).2 ((hX i).2.const_mul H)
    rw [variance_const_mul] at h1
    exact h1

  have hB1 : ∑ i, variance (fun p => ∫ z, a i z * g z * SKUpper.clip H
        (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
        ∂(η i)) (physicalLaw D) ≤
      (8 * (L + 8)) * (W * A ^ (1/400 : ℝ)) ^ 2 / clockMass D.N D.β D.ρ :=
    SKSharp.UpperFlank.mixed_partition_seed D hD hv χ hMass η hDom hq ht h₁ h₂ hCar hW hH.le hHW
      hA hMixed (fun i z => a i z * g z) (fun i => (ha i).mul hg) (fun i p => hwB i p)
  have hCarU : ∀ᵐ z ∂χ, v ≤ cdf D (t z) := hCar.mono fun z hz => le_cdf_of_pin hz
  have hB2 : ∑ i, variance (fun p => ∫ z, a i z * g z *
        (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i)) (physicalLaw D) ≤
      64 / clockMass D.N D.β D.ρ :=
    SKSharp.UpperFlank.unary_partition_seed D hD hv χ hMass η hDom ht h₂ hCarU
      LipschitzWith.id rfl (fun i => ((ha i).mul hg).mul (hCM.div_const H)) (fun i z => hXw i z)
  have hsum : ∑ i, variance (fun p => (∫ z, a i z * g z * SKUpper.clip H
        (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
        ∂(η i)) - H * (∫ z, a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
        SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i))) (physicalLaw D) ≤
      2 * ((8 * (L + 8)) * (W * A ^ (1/400 : ℝ)) ^ 2 / clockMass D.N D.β D.ρ) +
        2 * H ^ 2 * (64 / clockMass D.N D.β D.ρ) := by
    calc _ ≤ ∑ i, (2 * variance (fun p => ∫ z, a i z * g z * SKUpper.clip H
            (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
            ∂(η i)) (physicalLaw D) +
          2 * (H ^ 2 * variance (fun p => ∫ z, a i z * g z *
            (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
            SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i)) (physicalLaw D))) :=
          Finset.sum_le_sum fun i _ => hsplit i
      _ = 2 * ∑ i, variance (fun p => ∫ z, a i z * g z * SKUpper.clip H
            (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
            ∂(η i)) (physicalLaw D) +
          2 * (H ^ 2 * ∑ i, variance (fun p => ∫ z, a i z * g z *
            (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
            SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i)) (physicalLaw D)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ((8 * (L + 8)) * (W * A ^ (1/400 : ℝ)) ^ 2 / clockMass D.N D.β D.ρ) +
          2 * H ^ 2 * (64 / clockMass D.N D.β D.ρ) := by
          have h1 := mul_le_mul_of_nonneg_left hB1 (by norm_num : (0:ℝ) ≤ 2)
          have h2 := mul_le_mul_of_nonneg_left hB2 (by positivity : (0:ℝ) ≤ 2 * H ^ 2)
          linarith [h1, h2]
  refine ⟨hintegrable, fun i => ?_, ?_⟩
  · have hfun : (fun p => ∫ z, a i z * (H * W * F z p) ∂(η i)) =
        fun p => ((∫ z, a i z * g z * SKUpper.clip H
          (SKSharp.UpperFlank.rawPlanted D (q z) p) * SKSharp.UpperFlank.rawPlanted D (t z) p
          ∂(η i)) - H * (∫ z, a i z * g z * (SKSharp.UpperFlank.clipMeanAt D H (q z) / H) *
          SKSharp.UpperFlank.rawPlanted D (t z) p ∂(η i))) +
          ∫ z, a i z * (H * W * c z) ∂(η i) :=
      funext fun p => hJ i p
    rw [hfun]
    exact ((hU i).2.sub ((hX i).2.const_mul H)).add (memLp_const _)
  · rw [Finset.sum_congr rfl fun i _ => hVJ i]
    exact hsum

private lemma sum_two_poly (h : ℕ) (hh : h = 2) (c : Fin (h + 1) → ℝ) (v : Fin h → ℝ) :
    ∑ i : Fin (h + 1), c i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
        (fun j => i.val ≤ j.val ∧ j.val < h), v j =
      c ⟨0, by omega⟩ * (v ⟨0, by omega⟩ * v ⟨1, by omega⟩) + c ⟨1, by omega⟩ * v ⟨1, by omega⟩ +
        c ⟨2, by omega⟩ := by
  subst hh
  simp [Fin.sum_univ_three, Finset.prod_filter, Fin.prod_univ_two]

private lemma planted_two {p : SKSharp.GrowthSetup} {N : ℕ} {R : SKSharp.GrowthRow p N}
    (w : SKSharp.GrowthInput R) (hm : R.m = 0) (hseed : w.seed = 2) (hwh : w.h = 2)
    (hexp : ∀ z t, w.planted z t = w.poly z (fun i => w.newSlot z i t))
    (z : p.T) (t : SKUpper.Sample R.D) :
    w.planted z t =
      ((SKUpper.clip R.H (SKSharp.UpperFlank.rawPlanted R.D (R.q z) t) -
          SKSharp.UpperFlank.clipMeanAt R.D R.H (R.q z)) / R.H) *
        (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u ⟨1, by omega⟩) z) t / R.W) +
      w.coeff z ⟨2, by omega⟩ := by
  have hh : R.m + w.seed = 2 := by omega
  have hclip : w.clipped = true := (w.kind.resolve_left (by omega)).2
  have hu0 : w.u ⟨0, by omega⟩ = none := w.start _ rfl
  have hpoly : w.poly z (fun i => w.newSlot z i t) =
      w.coeff z ⟨0, by omega⟩ * (w.newSlot z ⟨0, by omega⟩ t * w.newSlot z ⟨1, by omega⟩ t) +
        w.coeff z ⟨1, by omega⟩ * w.newSlot z ⟨1, by omega⟩ t + w.coeff z ⟨2, by omega⟩ := by
    unfold SKSharp.GrowthInput.poly SKSharp.GrowthInput.range
    exact sum_two_poly (R.m + w.seed) hh (w.coeff z) (fun j => w.newSlot z j t)
  have c0 : w.coeff z ⟨0, by omega⟩ = 1 := by
    simp [SKSharp.GrowthInput.coeff]
  have c1 : w.coeff z ⟨1, by omega⟩ = 0 := by
    simp [SKSharp.GrowthInput.coeff, hseed]
  have s0 : w.newSlot z ⟨0, by omega⟩ t =
      (SKUpper.clip R.H (SKSharp.UpperFlank.rawPlanted R.D (R.q z) t) -
        SKSharp.UpperFlank.clipMeanAt R.D R.H (R.q z)) / R.H := by
    have e : R.mark (w.u ⟨0, by omega⟩) z = R.q z := by
      rw [hu0]
      rfl
    simp [SKSharp.GrowthInput.newSlot, SKSharp.GrowthInput.slot,
      SKSharp.GrowthInput.flag, SKSharp.shortGrowthSlot, e, hclip]
  have s1 : w.newSlot z ⟨1, by omega⟩ t =
      SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u ⟨1, by omega⟩) z) t / R.W := by
    simp [SKSharp.GrowthInput.newSlot, SKSharp.GrowthInput.slot,
      SKSharp.GrowthInput.flag, SKSharp.shortGrowthSlot, hclip]
  rw [hexp z t, hpoly, c0, c1, s0, s1]
  ring

private lemma zero_identity {p : SKSharp.GrowthSetup} {N : ℕ} {R : SKSharp.GrowthRow p N}
    (w : SKSharp.GrowthInput R) (hm : R.m = 0) (hseed : w.seed = 2) (hwh : w.h = 2)
    (hexp : ∀ z t, w.planted z t = w.poly z (fun i => w.newSlot z i t))
    (hHne : R.H ≠ 0) (hWne : R.W ≠ 0) (z : p.T) (t : SKUpper.Sample R.D) :
    R.H * R.W * w.zero z t =
      (if w.times z ∈ w.weak then (1:ℝ) else 0) *
        (SKUpper.clip R.H (SKSharp.UpperFlank.rawPlanted R.D (R.q z) t) *
            SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u ⟨1, by omega⟩) z) t -
          SKSharp.UpperFlank.clipMeanAt R.D R.H (R.q z) *
            SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u ⟨1, by omega⟩) z) t) +
      R.H * R.W * (if w.times z ∈ w.weak then w.coeff z ⟨2, by omega⟩ else 0) := by
  by_cases hz : w.times z ∈ w.weak
  · simp only [SKSharp.GrowthInput.zero, hz, ↓reduceIte, one_mul]
    rw [planted_two w hm hseed hwh hexp z t]
    field_simp
  · simp [SKSharp.GrowthInput.zero, hz]

private lemma price_eventually (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, 16 * (SKSharp.Sides.price 0 j + 8) + 128 ≤ SKSharp.Sides.price 0 k := by
  rw [Filter.eventually_atTop]
  refine ⟨j + 9, fun k hk => ?_⟩
  have hp : ∀ n : ℕ, SKSharp.Sides.price 0 n = (2:ℝ) ^ n := fun n => by
    simp [SKSharp.Sides.price]
  rw [hp, hp]
  have h1 : (2:ℝ) ^ (j + 9) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  rw [pow_add] at h1
  norm_num at h1
  nlinarith

end

public theorem GrowthFirstMixed : SKSharp.GrowthFirstMixedStatement := by
  unfold SKSharp.GrowthFirstMixedStatement SKSharp.GrowthNext
  intro p j
  filter_upwards [price_eventually j] with k hk
  refine Filter.Eventually.of_forall (fun N R hFR => ?_)
  obtain ⟨⟨hData, -⟩, hMix⟩ := hFR
  obtain ⟨hBase, hBlocks⟩ := hData
  obtain ⟨⟨hScales, hRanks⟩, -⟩ := hBase
  obtain ⟨⟨hExp, hChart⟩, -, -, hCoef⟩ := hBlocks
  obtain ⟨-, -, -, -, hMom, hr, -, hA, hv, hHpos, hHW, hMpos, -⟩ := hScales
  obtain ⟨-, -, -, -, hζfree, hPin, -, hMass, hAct⟩ := hRanks
  show R.m = 0 → ∀ w : SKSharp.GrowthInput R, w.seed = 2 →
    SKSharp.ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped
  intro hm w hseed
  have hclip : w.clipped = true := (w.kind.resolve_left (by omega)).2
  have hWpos : 0 < R.W := by
    show 0 < R.r * R.A ^ (89/100:ℝ)
    exact mul_pos hr (Real.rpow_pos_of_pos (by linarith) _)
  have hPk : SKSharp.Sides.price R.m k = SKSharp.Sides.price 0 k := by rw [hm]
  have hPj : R.price j = SKSharp.Sides.price 0 j := by
    show SKSharp.Sides.price R.m j = _
    rw [hm]
  have hq : Measurable R.q := R.list.markMeas
  have hwh : w.h = 2 := by
    show R.m + w.seed = 2
    omega
  have hact1 := hAct (w.u ⟨1, by omega⟩) (w.active _)
  have hmix1 := hMix (w.u ⟨1, by omega⟩) (w.mixed ⟨1, by omega⟩ hseed rfl)
  have ht : Measurable (R.mark (w.u ⟨1, by omega⟩)) := hact1.1
  have h₂ : R.χ.map (R.mark (w.u ⟨1, by omega⟩)) ≤ SKUpper.freeMeasure R.D :=
    hact1.2.trans hζfree
  have h₁ : R.χ.map R.q ≤ SKUpper.freeMeasure R.D := (hAct none trivial).2.trans hζfree
  have hCar : ∀ᵐ z ∂(R.χ), R.mark (w.u ⟨1, by omega⟩) z ∈
      SKSharp.UpperFlank.pinCarrier R.D R.v :=
    ae_of_ae_map ht.aemeasurable (p := fun y => y ∈ SKSharp.UpperFlank.pinCarrier R.D R.v)
      (Filter.Eventually.filter_mono (ae_mono hact1.2) hPin)
  have hHne : R.H ≠ 0 := hHpos.ne'
  have hWne : R.W ≠ 0 := hWpos.ne'
  have hexp : ∀ z t, w.planted z t = w.poly z (fun i => w.newSlot z i t) :=
    fun z t => (hExp w z).2.2.2 t
  have hg : Measurable (fun z => if w.times z ∈ w.weak then (1:ℝ) else 0) :=
    Measurable.ite ((hChart w).2.1.preimage (hChart w).1) measurable_const measurable_const
  have hg1 : ∀ z, |(if w.times z ∈ w.weak then (1:ℝ) else 0)| ≤ 1 := fun z => by
    split_ifs <;> simp
  have hc : Measurable (fun z => if w.times z ∈ w.weak then w.coeff z ⟨2, by omega⟩ else 0) :=
    (hChart w).2.2.2.1 ⟨2, by omega⟩
  have hcB : ∀ᵐ z ∂(R.χ),
      |(if w.times z ∈ w.weak then w.coeff z ⟨2, by omega⟩ else 0)| ≤ R.price j :=
    (hCoef w).mono fun z hz => by
      by_cases hzw : w.times z ∈ w.weak
      · simp only [hzw, ↓reduceIte]
        have h2 : |w.coeff z ⟨2, by omega⟩| ≤ ∑ i, |w.coeff z i| :=
          Finset.single_le_sum (f := fun i => |w.coeff z i|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ _)
        exact h2.trans hz.1
      · simp only [hzw, ↓reduceIte, abs_zero]
        exact (SKSharp.Sides.price_pos R.m j).le
  have hF := fun z t => zero_identity w hm hseed hwh hexp hHne hWne z t
  refine ⟨(hChart w).2.2.2.2, ?_⟩
  intro I _ η hη hDom a ha haB
  have hηf : ∀ i, IsFiniteMeasure (η i) := hη
  have hχf := R.χfin
  have hcore := core_partition R.D hMom w.ht.1 hv R.χ hMass hq ht h₁ h₂ hCar hWpos hHpos hHW hA
    hmix1 (F := w.zero) (g := fun z => if w.times z ∈ w.weak then (1:ℝ) else 0)
    (c := fun z => if w.times z ∈ w.weak then w.coeff z ⟨2, by omega⟩ else 0)
    (Cc := R.price j) hF hg hg1 hc hcB η hDom a ha haB
  dsimp only
  simp only [hm, hseed, ↓reduceIte]
  refine ⟨hcore.1, hcore.2.1, le_trans hcore.2.2 ?_⟩
  have hMpos' : 0 < clockMass R.D.N R.D.β R.D.ρ := hMpos
  have hAq : (R.A ^ (1/400:ℝ)) ^ 2 = R.A ^ (1/200:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hA1 : (1:ℝ) ≤ R.A ^ (1/200:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hH2 : R.H ^ 2 ≤ (R.W * R.A ^ (1/400:ℝ)) ^ 2 := by
    rw [mul_pow, hAq]
    have h0 : R.H ^ 2 ≤ R.W ^ 2 := pow_le_pow_left₀ hHpos.le hHW 2
    nlinarith [mul_le_mul_of_nonneg_left hA1 (sq_nonneg R.W)]
  have hP : 16 * (R.price j + 8) + 128 ≤ SKSharp.Sides.price 0 k := by
    rw [hPj]
    exact hk
  have hX0 : 0 ≤ (R.W * R.A ^ (1/400:ℝ)) ^ 2 := sq_nonneg _
  calc 2 * ((8 * (R.price j + 8)) * (R.W * R.A ^ (1/400:ℝ)) ^ 2 /
        clockMass R.D.N R.D.β R.D.ρ) + 2 * R.H ^ 2 * (64 / clockMass R.D.N R.D.β R.D.ρ)
      = (16 * (R.price j + 8) * (R.W * R.A ^ (1/400:ℝ)) ^ 2 + 128 * R.H ^ 2) /
          clockMass R.D.N R.D.β R.D.ρ := by
        field_simp
        ring
    _ ≤ (16 * (R.price j + 8) * (R.W * R.A ^ (1/400:ℝ)) ^ 2 +
          128 * (R.W * R.A ^ (1/400:ℝ)) ^ 2) / clockMass R.D.N R.D.β R.D.ρ :=
        div_le_div_of_nonneg_right (by linarith) hMpos'.le
    _ = (16 * (R.price j + 8) + 128) * (R.W * R.A ^ (1/400:ℝ)) ^ 2 /
          clockMass R.D.N R.D.β R.D.ρ := by ring
    _ ≤ SKSharp.Sides.price 0 k * (R.W * R.A ^ (1/400:ℝ)) ^ 2 /
          clockMass R.D.N R.D.β R.D.ρ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP hX0) hMpos'.le

end SKSharp.Short.Proofs
