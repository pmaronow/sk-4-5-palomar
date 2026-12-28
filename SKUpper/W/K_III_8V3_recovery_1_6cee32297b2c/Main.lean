module

public import SKUpper.Geometry.Extraction
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.II.MeanBinTails
public import SKUpper.Definitions.Response
public import SKUpper.Statements.III.PortableLegacyPremises
public import SKUpper.Statements.III.FullInputRecoveryV3Parts
public import QuantitativeFollowup.FreeMeasureContact
public import QuantitativeFollowup.VectorSelfOverlapMoments
public import QuantitativePaper.VectorConditionalReplicaMoments
public import QuantitativePaper.VectorReplicaDefectMeasurability

@[expose] public section

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal

namespace SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

theorem clip_alg {ι : Type*} [Fintype ι] (hclip : SKPortable.ClipRecoveryStatement)
    (w : ι → ℝ) (hw0 : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ, w σ = 1) (ov : ι → ι → ℝ)
    (E T S : ℝ) (hT : 0 ≤ T) (hS : S = ∑ σ, ∑ τ, w σ * w τ * ov σ τ) :
    (S - E) * (S - E) - (S - E) * (∑ σ, ∑ τ, w σ * w τ * SKUpper.clip T (ov σ τ - E)) ≤
      2 * (∑ σ, ∑ τ, w σ * w τ * (ov σ τ - S)^2) +
        (if T/2 < |S - E| then 2 * (S - E)^2 else 0) := by
  set c := S - E with hc
  have hww : ∑ σ, ∑ τ, w σ * w τ = 1 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hw1, mul_one]
  have hcsum : c = ∑ σ, ∑ τ, w σ * w τ * (ov σ τ - E) := by
    have : ∑ σ, ∑ τ, w σ * w τ * (ov σ τ - E) =
        (∑ σ, ∑ τ, w σ * w τ * ov σ τ) - E * ∑ σ, ∑ τ, w σ * w τ := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
    rw [this, hww, ← hS, mul_one]
  have key : c * c - c * (∑ σ, ∑ τ, w σ * w τ * SKUpper.clip T (ov σ τ - E)) =
      ∑ σ, ∑ τ, w σ * w τ *
        (-(c * (SKPortable.clip T (c + (ov σ τ - S)) - (c + (ov σ τ - S))))) := by
    have h2 : ∀ σ τ, c + (ov σ τ - S) = ov σ τ - E := fun σ τ => by rw [hc]; ring
    simp only [h2]
    have h3 : ∀ σ τ, w σ * w τ * (-(c * (SKPortable.clip T (ov σ τ - E) - (ov σ τ - E)))) =
        c * (w σ * w τ * (ov σ τ - E)) - c * (w σ * w τ * SKUpper.clip T (ov σ τ - E)) :=
      fun σ τ => by
        change w σ * w τ * (-(c * (SKUpper.clip T (ov σ τ - E) - (ov σ τ - E)))) = _
        ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hcsum]
  rw [key]
  have hb : ∀ σ τ, w σ * w τ *
      (-(c * (SKPortable.clip T (c + (ov σ τ - S)) - (c + (ov σ τ - S))))) ≤
      2 * (w σ * w τ * (ov σ τ - S)^2) + w σ * w τ * (if T/2 < |c| then 2 * c^2 else 0) := by
    intro σ τ
    have h := hclip T c (ov σ τ - S) hT
    have hw : 0 ≤ w σ * w τ := mul_nonneg (hw0 σ) (hw0 τ)
    have := mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans h) hw
    nlinarith
  calc _ ≤ ∑ σ, ∑ τ, (2 * (w σ * w τ * (ov σ τ - S)^2) +
        w σ * w τ * (if T/2 < |c| then 2 * c^2 else 0)) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hb σ τ
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]

theorem P_prob (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _

abbrev Kend (D : Trial) (q : Level) (z : Sample D) :
    Measure (QuantitativePaper.Configuration D.N) :=
  QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
    (oldTimeBound D) q
    (z.1.1, QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      (q:ℝ).toNNReal z.1)

theorem w_eq (D : Trial) (q : Level) (z : Sample D) (σ : QuantitativePaper.Configuration D.N) :
    jointSpinWeight D q z σ = (Kend D q z).real {σ} := rfl

theorem w_nonneg (D : Trial) (q : Level) (z : Sample D)
    (σ : QuantitativePaper.Configuration D.N) :
    0 ≤ jointSpinWeight D q z σ := measureReal_nonneg

theorem w_sum (D : Trial) (q : Level) (z : Sample D) :
    ∑ σ, jointSpinWeight D q z σ = 1 := by
  have h := integral_fintype (μ := Kend D q z) (f := fun _ => (1:ℝ)) (integrable_const _)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  simpa only [w_eq] using h.symm

theorem w_le_one (D : Trial) (q : Level) (z : Sample D)
    (σ : QuantitativePaper.Configuration D.N) :
    jointSpinWeight D q z σ ≤ 1 := by
  rw [← w_sum D q z]
  exact Finset.single_le_sum (fun τ _ => w_nonneg D q z τ) (Finset.mem_univ σ)

theorem w_mean (D : Trial) (hρ : 0 < D.ρ) (q : Level) : ∀ᵐ z ∂physicalLaw D, ∀ i : Fin D.N,
    ∑ σ, jointSpinWeight D q z σ * Paper.spinSign (σ i) =
      (QuantitativePaper.vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D)
        q z.1) i := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hβ : D.β ≠ 0 := D.positiveBeta.ne'
  have h1 := ae_all_iff.mpr fun i =>
    QuantitativePaper.vectorConditionalTerminalSpinKernel_first_moment (n := D.N)
      D.profile.val D.β (oldTime D) D.s hβ ht q i
  have h2 := QuantitativeFollowup.vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  filter_upwards [h1, h2] with z hz hK i
  have h := hz i
  rw [hK, integral_fintype (Integrable.of_finite)] at h
  rw [← h]
  simp only [w_eq, smul_eq_mul]

theorem self_eq (D : Trial) (q : Level) (z : Sample D)
    (hm : ∀ i : Fin D.N, ∑ σ, jointSpinWeight D q z σ * Paper.spinSign (σ i) =
      (QuantitativePaper.vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D)
        q z.1) i) :
    selfOverlap D q z = ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
      QuantitativePaper.overlap D.N σ τ := by
  set w := jointSpinWeight D q z
  change ‖QuantitativePaper.vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D)
        q z.1‖^2/(D.N:ℝ) = _
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← hm]
  unfold QuantitativePaper.overlap
  have e1 : ∀ i : Fin D.N, (∑ σ, w σ * Paper.spinSign (σ i)) ^ 2 =
      ∑ σ, ∑ τ, w σ * w τ * (Paper.spinSign (σ i) * Paper.spinSign (τ i)) := by
    intro i
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
  simp only [e1]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem abs_wsum_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ σ, 0 ≤ w σ)
    (hw1 : ∑ σ, w σ = 1) (f : ι → ι → ℝ) (B : ℝ) (hf : ∀ σ τ, |f σ τ| ≤ B) :
    |∑ σ, ∑ τ, w σ * w τ * f σ τ| ≤ B := by
  have hww : ∑ σ, ∑ τ, w σ * w τ = 1 := by
    simp only [← Finset.mul_sum, hw1, mul_one]
  calc _ ≤ ∑ σ, |∑ τ, w σ * w τ * f σ τ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, ∑ τ, w σ * w τ * B := Finset.sum_le_sum fun σ _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hw0 σ) (hw0 τ))]
        exact mul_le_mul_of_nonneg_left (hf σ τ) (mul_nonneg (hw0 σ) (hw0 τ))
    _ = B := by simp only [← Finset.sum_mul, hww, one_mul]

theorem intP (D : Trial) {f : Sample D → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ z, |f z| ≤ C) : Integrable f (physicalLaw D) := by
  haveI := P_prob D
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using h z)

theorem S_bounds (D : Trial) (q : Level) (z : Sample D) :
    0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
  QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize _ _ _ _ q z

theorem mS (D : Trial) : Measurable (fun p : Level × Sample D => selfOverlap D p.1 p.2) :=
  ((QuantitativePaper.measurable_vectorMeasureSpinMean_joint (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).norm.pow_const 2).div_const _

theorem mSq (D : Trial) (q : Level) : Measurable (selfOverlap D q) :=
  QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q

theorem mE (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _).measurable

theorem E_eq (D : Trial) (q : Level) :
    ∫ z, selfOverlap D q z ∂physicalLaw D = expectedSelfOverlap D q :=
  QuantitativeFollowup.integral_vectorSelfOverlap_eq_mean D.positiveSize _ _ _ _ _ q

theorem E_bounds (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 := by
  haveI := P_prob D
  rw [← E_eq]
  have hi : Integrable (selfOverlap D q) (physicalLaw D) :=
    intP D (mSq D q) 1 fun z => by
      rw [abs_le]; constructor <;> linarith [S_bounds D q z]
  constructor
  · exact integral_nonneg fun z => (S_bounds D q z).1
  · calc _ ≤ ∫ _z, (1:ℝ) ∂physicalLaw D :=
          integral_mono hi (integrable_const _) fun z => (S_bounds D q z).2
      _ = 1 := by simp

theorem c_abs (D : Trial) (q : Level) (z : Sample D) : |centeredSelf D q z| ≤ 1 := by
  unfold centeredSelf
  rw [abs_le]; constructor <;> linarith [S_bounds D q z, E_bounds D q]

theorem mc (D : Trial) : Measurable (fun p : Level × Sample D => centeredSelf D p.1 p.2) :=
  (mS D).sub ((mE D).comp measurable_fst)

theorem clip_cont (T : ℝ) : Continuous (SKUpper.clip T) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clip_abs (T x : ℝ) (hT : 0 ≤ T) : |SKUpper.clip T x| ≤ T := by
  unfold SKUpper.clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem T_nonneg (D : Trial) : 0 ≤ endpointWidth D.N :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem mpc (D : Trial) (hJ : JointSpinVersionStatement) (hρ : 0 < D.ρ) :
    Measurable (fun p : Level × Sample D => pairClip D p.1 p.2) := by
  unfold pairClip
  refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
  exact (((hJ D hρ).1 σ).mul ((hJ D hρ).1 τ)).mul
    ((clip_cont _).measurable.comp (measurable_const.sub ((mE D).comp measurable_fst)))

theorem pc_abs (D : Trial) (q : Level) (z : Sample D) : |pairClip D q z| ≤ endpointWidth D.N :=
  abs_wsum_le _ (w_nonneg D q z) (w_sum D q z) _ _ fun σ τ => clip_abs _ _ (T_nonneg D)

theorem mG (D : Trial) (hJ : JointSpinVersionStatement) (hρ : 0 < D.ρ) :
    Measurable (fun p : Level × Sample D => ∑ σ, ∑ τ, jointSpinWeight D p.1 p.2 σ *
      jointSpinWeight D p.1 p.2 τ * (QuantitativePaper.overlap D.N σ τ - selfOverlap D p.1 p.2)^2) := by
  refine Finset.measurable_sum _ fun σ _ => Finset.measurable_sum _ fun τ _ => ?_
  exact (((hJ D hρ).1 σ).mul ((hJ D hρ).1 τ)).mul ((measurable_const.sub (mS D)).pow_const 2)

theorem ov_S_sq (D : Trial) (q : Level) (z : Sample D) (σ τ : QuantitativePaper.Configuration D.N) :
    |(QuantitativePaper.overlap D.N σ τ - selfOverlap D q z)^2| ≤ 4 := by
  have h1 := abs_le.mp (QuantitativePaper.abs_vectorOverlap_le_one D.positiveSize σ τ)
  have h2 := S_bounds D q z
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem thermal_eq (D : Trial) (q : Level) : physicalThermalSquare D q =
    ∫ z, ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
      (QuantitativePaper.overlap D.N σ τ - selfOverlap D q z)^2 ∂physicalLaw D := by
  haveI := QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)
  have h2 := QuantitativeFollowup.vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  unfold physicalThermalSquare replicaLaw QuantitativePaper.vectorConditionalReplicaLaw
  rw [Measure.integral_compProd]
  · refine integral_congr_ae ?_
    filter_upwards [h2] with z hK
    rw [Kernel.prod_apply, hK, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul]
    rfl
  · apply Integrable.of_bound (C := 4)
    · refine Measurable.aestronglyMeasurable ?_
      exact (((measurable_of_finite (fun p : QuantitativePaper.Configuration D.N ×
          QuantitativePaper.Configuration D.N => QuantitativePaper.overlap D.N p.1 p.2)).comp
          measurable_snd).sub
        ((QuantitativeFollowup.measurable_vectorSelfOverlap _ _ _ _ q).comp measurable_fst)).pow_const 2
    · exact ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using ov_S_sq D q x.1 x.2.1 x.2.2

theorem mfix {D : Trial} {g : Level × Sample D → ℝ} (hg : Measurable g) (q : Level) :
    Measurable (fun z : Sample D => g (q, z)) :=
  Measurable.comp (g := g) (f := fun z : Sample D => (q, z)) hg measurable_prodMk_left

theorem mcq (D : Trial) (q : Level) : Measurable (centeredSelf D q) :=
  (mSq D q).sub measurable_const

theorem c_int (D : Trial) (q : Level) : Integrable (centeredSelf D q) (physicalLaw D) :=
  intP D (mcq D q) 1 (c_abs D q)

theorem c_mean (D : Trial) (q : Level) : ∫ z, centeredSelf D q z ∂physicalLaw D = 0 := by
  haveI := P_prob D
  unfold centeredSelf
  rw [integral_sub (intP D (mSq D q) 1 fun z => by
      rw [abs_le]; constructor <;> linarith [S_bounds D q z]) (integrable_const _),
    E_eq]
  simp

theorem perq (D : Trial) (hρ : 0 < D.ρ) (hJ : JointSpinVersionStatement)
    (hclip : SKPortable.ClipRecoveryStatement) (q : Level) :
    (∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) - clippedCovariance D q q ≤
      2 * physicalThermalSquare D q +
      2 * ∫ z, (if endpointWidth D.N / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2
        else 0) ∂physicalLaw D := by
  haveI := P_prob D
  set T := endpointWidth D.N with hTdef
  have hT : 0 ≤ T := T_nonneg D
  have mpcq : Measurable (pairClip D q) := mfix (mpc D hJ hρ) q
  have mGq := mfix (mG D hJ hρ) q
  have hcpc : Integrable (fun z => centeredSelf D q z * pairClip D q z) (physicalLaw D) :=
    intP D ((mcq D q).mul mpcq) (1 * T) fun z => by
      rw [abs_mul]
      exact mul_le_mul (c_abs D q z) (pc_abs D q z) (abs_nonneg _) zero_le_one
  have hc2 : Integrable (fun z => centeredSelf D q z ^ 2) (physicalLaw D) :=
    intP D ((mcq D q).pow_const 2) 1 fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := abs_le.mp (c_abs D q z)
      nlinarith
  have hCv : clippedCovariance D q q = ∫ z, centeredSelf D q z * pairClip D q z ∂physicalLaw D := by
    unfold clippedCovariance projectedClip
    simp only [mul_sub]
    rw [integral_sub hcpc ((c_int D q).mul_const _), integral_mul_const, c_mean, zero_mul,
      sub_zero]
  have mite : Measurable (fun z => if T / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2
      else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (mcq D q).abs) ((mcq D q).pow_const 2)
      measurable_const
  have hite : Integrable (fun z => if T / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2
      else 0) (physicalLaw D) :=
    intP D mite 1 fun z => by
      have := abs_le.mp (c_abs D q z)
      split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
      · simp
  have hGi : Integrable (fun z => ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
      (QuantitativePaper.overlap D.N σ τ - selfOverlap D q z)^2) (physicalLaw D) :=
    intP D mGq 4 fun z =>
      abs_wsum_le _ (w_nonneg D q z) (w_sum D q z) _ _ fun σ τ => ov_S_sq D q z σ τ
  rw [hCv, ← integral_sub hc2 hcpc, thermal_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hGi.const_mul 2) (hite.const_mul 2)]
  · refine integral_mono_ae (hc2.sub hcpc) ((hGi.const_mul _).add (hite.const_mul _)) ?_
    filter_upwards [w_mean D hρ q] with z hz
    have hS := self_eq D q z hz
    have h := clip_alg hclip (jointSpinWeight D q z) (w_nonneg D q z) (w_sum D q z)
      (QuantitativePaper.overlap D.N) (expectedSelfOverlap D q) T (selfOverlap D q z) hT hS
    have e : (if T / 2 < |centeredSelf D q z| then 2 * centeredSelf D q z ^ 2 else 0) =
        2 * (if T / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2 else 0) := by
      split_ifs <;> simp
    rw [← e]
    refine le_of_eq_of_le ?_ (h.trans_eq rfl)
    unfold centeredSelf pairClip
    ring

theorem mint (D : Trial) {g : Level × Sample D → ℝ} (hg : Measurable g) :
    Measurable (fun q : Level => ∫ z, g (q, z) ∂physicalLaw D) := by
  haveI := P_prob D
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem intQ {μ : Measure Level} [IsFiniteMeasure μ] {f : Level → ℝ} (hf : Measurable f)
    (C : ℝ) (h : ∀ q, |f q| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun q => by simpa only [Real.norm_eq_abs] using h q)

theorem absint_le (D : Trial) {f : Sample D → ℝ} (C : ℝ) (h : ∀ z, |f z| ≤ C) :
    |∫ z, f z ∂physicalLaw D| ≤ C := by
  haveI := P_prob D
  have := norm_integral_le_of_norm_le_const (μ := physicalLaw D) (f := f) (C := C)
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using h z)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this

theorem mV (D : Trial) : Measurable (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) :=
  mint D ((mc D).pow_const 2)

theorem V_abs (D : Trial) (q : Level) : |∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D| ≤ 1 :=
  absint_le D 1 fun z => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := abs_le.mp (c_abs D q z)
    nlinarith

theorem mCv (D : Trial) (hJ : JointSpinVersionStatement) (hρ : 0 < D.ρ) :
    Measurable (fun q => clippedCovariance D q q) := by
  have hcm : Measurable (clipMean D) := mint D (mpc D hJ hρ)
  exact mint D ((mc D).mul ((mpc D hJ hρ).sub (hcm.comp measurable_fst)))

theorem Cv_abs (D : Trial) (q : Level) : |clippedCovariance D q q| ≤ 2 * endpointWidth D.N := by
  have hcm : |clipMean D q| ≤ endpointWidth D.N := absint_le D _ (pc_abs D q)
  refine absint_le D _ fun z => ?_
  unfold projectedClip
  rw [abs_mul]
  have h1 := c_abs D q z
  have h2 : |pairClip D q z - clipMean D q| ≤ 2 * endpointWidth D.N :=
    (abs_sub _ _).trans (by linarith [pc_abs D q z])
  calc _ ≤ 1 * (2 * endpointWidth D.N) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem mTh (D : Trial) (hJ : JointSpinVersionStatement) (hρ : 0 < D.ρ) :
    Measurable (fun q => physicalThermalSquare D q) := by
  simp only [thermal_eq]
  exact mint D (mG D hJ hρ)

theorem Th_abs (D : Trial) (q : Level) : |physicalThermalSquare D q| ≤ 4 := by
  rw [thermal_eq]
  exact absint_le D 4 fun z =>
    abs_wsum_le _ (w_nonneg D q z) (w_sum D q z) _ _ fun σ τ => ov_S_sq D q z σ τ

theorem Th_nonneg (D : Trial) (q : Level) : 0 ≤ physicalThermalSquare D q :=
  integral_nonneg fun _ => sq_nonneg _

theorem mLg (D : Trial) : Measurable (fun q => longitudinal D q) := by
  have h1 := QuantitativePaper.measurable_vectorMeasureOverlapScore_joint (n := D.N) D.profile.val
    D.β (oldTime D) (oldTimeBound D)
  exact mint D ((h1.sub ((mS D).div_const 2)).pow_const 2)

theorem Lg_abs (D : Trial) (q : Level) : |longitudinal D q| ≤ 4 :=
  absint_le D 4 fun z => by
    have h1 := abs_le.mp (QuantitativePaper.vectorMeasureOverlapScore_bound (n := D.N)
      D.profile.val D.β (oldTime D) (oldTimeBound D) q z)
    have h2 := S_bounds D q z
    unfold centeredScore
    change |(QuantitativePaper.vectorMeasureOverlapScore D.profile.val D.β (oldTime D)
      (oldTimeBound D) q z - selfOverlap D q z / 2) ^ 2| ≤ 4
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith

theorem Lg_nonneg (D : Trial) (q : Level) : 0 ≤ longitudinal D q :=
  integral_nonneg fun _ => sq_nonneg _

def tailF (D : Trial) (q : Level) : ℝ :=
  ∫ z, (if endpointWidth D.N / 2 < |centeredSelf D q z| then centeredSelf D q z ^ 2 else 0)
    ∂physicalLaw D

theorem mTl (D : Trial) : Measurable (tailF D) := by
  unfold tailF
  exact mint D (Measurable.ite (measurableSet_lt measurable_const (mc D).abs)
    ((mc D).pow_const 2) measurable_const)

theorem Tl_abs (D : Trial) (q : Level) : |tailF D q| ≤ 1 :=
  absint_le D 1 fun z => by
    have := abs_le.mp (c_abs D q z)
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    · simp

theorem Tl_nonneg (D : Trial) (q : Level) : 0 ≤ tailF D q :=
  integral_nonneg fun z => by
    dsimp only
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

theorem mtail (D : Trial) (b : Bool) : Measurable (fun q => ∫ z in {z | endpointWidth D.N / 2 <
    (if b then 1 else -1) * centeredSelf D q z}, centeredSelf D q z ^ 2 ∂physicalLaw D) := by
  have e : ∀ q, (∫ z in {z | endpointWidth D.N / 2 <
      (if b then 1 else -1) * centeredSelf D q z}, centeredSelf D q z ^ 2 ∂physicalLaw D) =
      ∫ z, (if endpointWidth D.N / 2 < (if b then (1:ℝ) else -1) * centeredSelf D q z then
        centeredSelf D q z ^ 2 else 0) ∂physicalLaw D := by
    intro q
    have hm : MeasurableSet {z | endpointWidth D.N / 2 <
        (if b then (1:ℝ) else -1) * centeredSelf D q z} :=
      measurableSet_lt measurable_const (measurable_const.mul (mcq D q))
    rw [← integral_indicator hm]
    rfl
  simp only [e]
  exact mint D (Measurable.ite (measurableSet_lt measurable_const
    (measurable_const.mul (mc D))) ((mc D).pow_const 2) measurable_const)

theorem tail_abs (D : Trial) (b : Bool) (q : Level) : |∫ z in {z | endpointWidth D.N / 2 <
    (if b then 1 else -1) * centeredSelf D q z}, centeredSelf D q z ^ 2 ∂physicalLaw D| ≤ 1 := by
  haveI := P_prob D
  have hi : Integrable (fun z => centeredSelf D q z ^ 2) (physicalLaw D) :=
    intP D ((mcq D q).pow_const 2) 1 fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := abs_le.mp (c_abs D q z)
      nlinarith
  rw [abs_of_nonneg (setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun _ => sq_nonneg _))]
  calc _ ≤ ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D :=
        setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)
    _ ≤ 1 := (le_abs_self _).trans (V_abs D q)

theorem Tl_split (D : Trial) (q : Level) : tailF D q =
    (∫ z in {z | endpointWidth D.N / 2 < (if true then 1 else -1) * centeredSelf D q z},
      centeredSelf D q z ^ 2 ∂physicalLaw D) +
    (∫ z in {z | endpointWidth D.N / 2 < (if false then 1 else -1) * centeredSelf D q z},
      centeredSelf D q z ^ 2 ∂physicalLaw D) := by
  haveI := P_prob D
  have hT := T_nonneg D
  have hi : Integrable (fun z => centeredSelf D q z ^ 2) (physicalLaw D) :=
    intP D ((mcq D q).pow_const 2) 1 fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := abs_le.mp (c_abs D q z)
      nlinarith
  have m1 : MeasurableSet {z | endpointWidth D.N / 2 <
      (if true then (1:ℝ) else -1) * centeredSelf D q z} :=
    measurableSet_lt measurable_const (measurable_const.mul (mcq D q))
  have m2 : MeasurableSet {z | endpointWidth D.N / 2 <
      (if false then (1:ℝ) else -1) * centeredSelf D q z} :=
    measurableSet_lt measurable_const (measurable_const.mul (mcq D q))
  rw [← integral_indicator m1, ← integral_indicator m2,
    ← integral_add (hi.indicator m1) (hi.indicator m2)]
  unfold tailF
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Set.indicator_apply, Set.mem_setOf_eq, if_true, Bool.false_eq_true, if_false,
    one_mul, neg_one_mul]
  by_cases h1 : endpointWidth D.N / 2 < centeredSelf D q z
  · have h2 : ¬ endpointWidth D.N / 2 < -centeredSelf D q z := by linarith
    have h3 : endpointWidth D.N / 2 < |centeredSelf D q z| := h1.trans_le (le_abs_self _)
    simp [h1, h2, h3]
  · by_cases h2 : endpointWidth D.N / 2 < -centeredSelf D q z
    · have h3 : endpointWidth D.N / 2 < |centeredSelf D q z| := h2.trans_le (neg_le_abs _)
      simp [h1, h2, h3]
    · have h3 : ¬ endpointWidth D.N / 2 < |centeredSelf D q z| := by
        rw [lt_abs]; push_neg; exact ⟨le_of_not_gt h1, le_of_not_gt h2⟩
      simp [h1, h2, h3]

theorem T_pos (D : Trial) : 0 < endpointWidth D.N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _

theorem T_le_one (D : Trial) : endpointWidth D.N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast D.positiveSize) (by norm_num)

theorem bins_exist (D : Trial) (E : ExtractionInput) (A v : ℝ) (hA : 0 < A) (hv : 0 < v)
    (hmean : ∀ x ∈ E.cuts.meanHull, ∀ y ∈ E.cuts.meanHull, |x - y| ≤ A * v)
    (hH : E.cuts.meanHull = ∅ ∨ ∃ a b, E.cuts.meanHull = Icc a b) :
    ∃ bins : List (Set ℝ), RecoveryBinsOn D E bins ∧
      (bins.length : ℝ) ≤ (8 * A + 3) * (1 + v / endpointWidth D.N) := by
  have hT : 0 < endpointWidth D.N := T_pos D
  set T := endpointWidth D.N with hTdef
  have hbound : 0 ≤ (8*A+3) * (1 + v/T) := by positivity
  rcases hH with hH | ⟨a, b, hH⟩
  · refine ⟨[], ⟨?_, ?_, ?_⟩, by simpa using hbound⟩
    · simp [hH]
    · simp
    · intro j; exact j.elim0
  · set h := T / 8 with hh
    have hpos : 0 < h := by positivity
    let B : ℕ → Set ℝ := fun j => Icc a b ∩ Ico (a + (j:ℝ) * h) (a + ((j:ℝ) + 1) * h)
    refine ⟨(List.range (⌊(b - a) / h⌋₊ + 1)).map B, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hH]
      ext x
      simp only [Set.mem_iUnion, List.mem_map, List.mem_range, exists_prop]
      constructor
      · rintro ⟨J, ⟨j, -, rfl⟩, hx⟩; exact hx.1
      · intro hx
        refine ⟨B ⌊(x - a) / h⌋₊, ⟨⌊(x - a) / h⌋₊, ?_, rfl⟩, hx, ?_, ?_⟩
        · have : ⌊(x - a) / h⌋₊ ≤ ⌊(b - a) / h⌋₊ :=
            Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hx.2]) hpos.le)
          omega
        · have h0 : 0 ≤ (x - a) / h := div_nonneg (by linarith [hx.1]) hpos.le
          have h1 := Nat.floor_le h0
          have h2 := (le_div_iff₀ hpos).mp h1
          linarith
        · have h1 := Nat.lt_floor_add_one ((x - a) / h)
          have h2 := (div_lt_iff₀ hpos).mp h1
          linarith
    · intro J hJ
      simp only [List.mem_map, List.mem_range] at hJ
      obtain ⟨j, -, rfl⟩ := hJ
      refine ⟨measurableSet_Icc.inter measurableSet_Ico,
        Set.ordConnected_Icc.inter Set.ordConnected_Ico, ?_⟩
      intro x hx y hy
      have e : T / 8 = h := hh.symm
      rw [abs_le, e]
      constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
    · intro j l hjl
      simp only [List.getElem_map, List.getElem_range]
      rw [Set.disjoint_left]
      rintro x ⟨-, hx1, hx2⟩ ⟨-, hy1, hy2⟩
      apply hjl
      have h1 : (j.val : ℝ) * h < ((l.val : ℝ) + 1) * h := by linarith
      have h2 : (l.val : ℝ) * h < ((j.val : ℝ) + 1) * h := by linarith
      have h1' : (j.val : ℝ) < (l.val : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hpos.le
      have h2' : (l.val : ℝ) < (j.val : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hpos.le
      have h1'' : j.val < l.val + 1 := by exact_mod_cast h1'
      have h2'' : l.val < j.val + 1 := by exact_mod_cast h2'
      exact Fin.ext (by omega)
    · simp only [List.length_map, List.length_range, Nat.cast_add, Nat.cast_one]
      have hvT : 0 ≤ v / T := by positivity
      by_cases hab : a ≤ b
      · have hba : b - a ≤ A * v := by
          have := hmean b (by rw [hH]; exact ⟨hab, le_rfl⟩) a (by rw [hH]; exact ⟨le_rfl, hab⟩)
          exact (le_abs_self _).trans this
        have h0 : 0 ≤ (b - a) / h := div_nonneg (by linarith) hpos.le
        have h1 := Nat.floor_le h0
        have h2 : (b - a) / h ≤ 8 * A * (v / T) := by
          rw [div_le_iff₀ hpos, hh]
          have : 8 * A * (v / T) * (T / 8) = A * v := by field_simp
          linarith
        nlinarith
      · have : ⌊(b - a) / h⌋₊ = 0 :=
          Nat.floor_eq_zero.mpr ((div_neg_of_neg_of_pos (by linarith) hpos).trans one_pos)
        rw [this]
        simp only [Nat.cast_zero, zero_add]
        nlinarith

theorem cdf_premise (D : Trial) (hatom : ∀ q : Level, (freeMeasure D) {q} = 0) :
    ∀ x y : Level, x ≤ y → (freeMeasure D).real (Icc x y) ≤ cdf D y - cdf D x := by
  haveI : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hcdf : ∀ y : Level, (freeMeasure D).real (Iic y) = cdf D y - D.s := fun y =>
    QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s y hs D.profile.property
      y.property
  intro x y hxy
  have hu := measureReal_union_add_inter (μ := freeMeasure D) (s := Icc x y) (t := Iic x)
    measurableSet_Iic
  have e1 : Icc x y ∪ Iic x = Iic y := by
    ext q
    simp only [mem_union, mem_Icc, mem_Iic]
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact h
      · exact h.trans hxy
    · intro h
      by_cases h' : q ≤ x
      · exact Or.inr h'
      · exact Or.inl ⟨le_of_not_ge h', h⟩
  have e2 : Icc x y ∩ Iic x = {x} := by
    ext q
    simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact le_antisymm h2 h1
    · rintro rfl; exact ⟨⟨le_rfl, hxy⟩, le_rfl⟩
  have h0 : (freeMeasure D).real {x} = 0 := by
    rw [measureReal_def, hatom x, ENNReal.toReal_zero]
  rw [e1, e2, h0, hcdf y, hcdf x] at hu
  linarith

theorem mean_ae (D : Trial) (E : ExtractionInput)
    (hcont : occupiedHull E.measure (expectedSelfOverlap D) ⊆ E.cuts.meanHull) :
    ∀ᵐ q ∂E.measure, expectedSelfOverlap D q ∈ E.cuts.meanHull := by
  by_cases h0 : E.measure = 0
  · rw [h0]; simp
  · have hb1 : IsBoundedUnder (· ≤ ·) (ae E.measure) (expectedSelfOverlap D) :=
      isBoundedUnder_of ⟨1, fun q => (E_bounds D q).2⟩
    have hb2 : IsBoundedUnder (· ≥ ·) (ae E.measure) (expectedSelfOverlap D) :=
      isBoundedUnder_of ⟨0, fun q => (E_bounds D q).1⟩
    filter_upwards [ae_le_essSup hb1, ae_essInf_le hb2] with q h1 h2
    apply hcont
    unfold occupiedHull
    rw [if_neg h0]
    exact ⟨h2, h1⟩

theorem core (hExt : ExtractionGeometryStatementV2) (hTh : BandThermalTraceStatement)
    (hMB : MeanBinTailsStatement) (hJ : JointSpinVersionStatement)
    (hclip : III.Portable.ClipRecoveryStatement) : FullInputRecoveryFullMeanBinsV3Statement := by
  intro β A hβ hA
  obtain ⟨CT, hCT0, hCT⟩ := hTh.2 β (by linarith)
  obtain ⟨CM, hCM0, hCM⟩ := hMB β (by linarith)
  refine ⟨2 * CT + 4 * (8 * A + 3) * CM, max CT CM, by positivity,
    le_max_of_le_left hCT0.le, ?_⟩
  intro D K tag E i precision hDβ hdom
  obtain ⟨-, -, hmom, hprec, -, hgap, hatom, -, hmean, sources, po, co, hED⟩ := hdom
  have hED' := hED
  obtain ⟨hEle, hErestr, -, -, -, -, -, -, -, -, -, -, hmeanHull, -, hmeanCont, hgapC, -, -⟩ :=
    hED'
  have hρ : 0 < D.ρ := hmom.2.2.1
  have hN : 2 ≤ D.N := hmom.1
  have hext := hExt D E i precision hN hρ hprec hgap (cdf_premise D hatom) sources po co hED
  intro X π M v T
  have hsnd : π.map Prod.snd ≤ E.measure := hext.2.2.2.1
  have hT : 0 < T := T_pos D
  have hT1 : T ≤ 1 := T_le_one D
  have hv : 0 < v := mul_pos (pow_pos two_pos _) D.floorRange.1
  have hM : 0 < M := mul_pos (by exact_mod_cast D.positiveSize)
    (mul_pos (pow_pos D.positiveBeta 2) hρ)
  set L := logSize D.N with hLdef
  have hL : 1 ≤ L := by
    have : 0 ≤ Real.log (2 + (D.N : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg D.N : (0:ℝ) ≤ D.N)])
    simp only [hLdef, logSize]; linarith
  set k := max CT CM with hk
  set C := 2 * CT + 4 * (8 * A + 3) * CM with hC
  have hLT : L ^ CT ≤ L ^ k := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
  have hLM : L ^ CM ≤ L ^ k := Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)
  have hLk : 0 < L ^ k := Real.rpow_pos_of_pos (by linarith) _

  haveI hfin : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite _ _
  haveI hEfin : IsFiniteMeasure E.measure :=
    isFiniteMeasure_of_le _ (hEle.trans Measure.restrict_le_self)
  set μ₂ := π.map Prod.snd with hμ₂
  haveI hμfin : IsFiniteMeasure μ₂ := isFiniteMeasure_of_le _ hsnd
  haveI hπfin : IsFiniteMeasure π := ⟨by
    have := measure_lt_top μ₂ univ
    rwa [hμ₂, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at this⟩

  have hH : E.cuts.meanHull = ∅ ∨ ∃ a b, E.cuts.meanHull = Icc a b := by
    rw [hmeanHull]
    unfold occupiedHull
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  obtain ⟨bins, hbins, hlen⟩ := bins_exist D E A v hA hv hmean hH
  have htail : ∀ J ∈ bins, ∀ positive : Bool,
      recoveryMeanTail D i J positive ≤ CM * L ^ CM / (M * v) := by
    intro J hJ positive
    obtain ⟨hJm, hJo, hJd⟩ := hbins.2.1 J hJ
    exact (hCM D hDβ hmom) i (T / 2) (by positivity) (by linarith) J hJm hJo
      (fun x hx z hz => (hJd x hx z hz).trans_eq (by ring)) positive

  have hgν : ∀ᵐ q ∂E.measure, multiplierGap D q ≠ 0 := by
    have hGm : MeasurableSet {q : Level | D.ρ / 2 ≤ multiplierGap D q} :=
      measurableSet_le measurable_const hgap
    have h0 : E.measure {q : Level | D.ρ / 2 ≤ multiplierGap D q}ᶜ = 0 := by
      rw [← hErestr, Measure.restrict_apply hGm.compl]
      refine measure_mono_null ?_ measure_empty
      rintro q ⟨hq1, hq2⟩
      exact hq1 (hgapC q hq2).1
    have h1 : ∀ᵐ q ∂E.measure, q ∈ {q : Level | D.ρ / 2 ≤ multiplierGap D q} := ae_iff.mpr h0
    filter_upwards [h1] with q hq
    have : D.ρ / 2 ≤ multiplierGap D q := hq
    exact (by linarith : (0:ℝ) < multiplierGap D q).ne'
  have hgπ : ∀ᵐ z ∂π, multiplierGap D z.2 ≠ 0 :=
    ae_of_ae_map measurable_snd.aemeasurable (ae_mono hsnd hgν)
  have hCvm := mCv D hJ hρ
  have htr : ∫ z, diagonalRecoveryTrace D z ∂π =
      D.ρ * ∫ q, clippedCovariance D q q ∂μ₂ := by
    rw [hμ₂, integral_map measurable_snd.aemeasurable hCvm.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgπ] with z hz
    unfold diagonalRecoveryTrace
    field_simp
  refine ⟨bins, hbins, hlen, ?_, ?_, ?_⟩
  · intro J hJ positive
    refine (htail J hJ positive).trans ?_
    have hCMC : CM ≤ C := by rw [hC]; nlinarith
    gcongr
  · refine Integrable.of_bound ?_ (D.ρ * (2 * T)) (ae_of_all _ fun z => ?_)
    · exact ((measurable_const.div (hgap.comp measurable_snd)).mul
        ((hgap.comp measurable_snd).mul (hCvm.comp measurable_snd))).aestronglyMeasurable
    · unfold diagonalRecoveryTrace
      rw [Real.norm_eq_abs]
      by_cases hg : multiplierGap D z.2 = 0
      · simp only [hg, div_zero, zero_mul, abs_zero]; positivity
      · have e : D.ρ / multiplierGap D z.2 * (multiplierGap D z.2 * clippedCovariance D z.2 z.2)
            = D.ρ * clippedCovariance D z.2 z.2 := by field_simp
        rw [e, abs_mul, abs_of_pos hρ]
        exact mul_le_mul_of_nonneg_left (Cv_abs D z.2) hρ.le
  ·
    have hVi : Integrable (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) μ₂ :=
      intQ (mV D) 1 (V_abs D)
    have hCvi : Integrable (fun q => clippedCovariance D q q) μ₂ := intQ hCvm _ (Cv_abs D)
    have hThi : ∀ (μ : Measure Level) [IsFiniteMeasure μ],
        Integrable (fun q => physicalThermalSquare D q) μ :=
      fun μ _ => intQ (mTh D hJ hρ) 4 (Th_abs D)
    have hTli : ∀ (μ : Measure Level) [IsFiniteMeasure μ], Integrable (tailF D) μ :=
      fun μ _ => intQ (mTl D) 1 (Tl_abs D)
    have step1 : (∫ q, (∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) ∂μ₂) -
        (∫ q, clippedCovariance D q q ∂μ₂) ≤
        2 * (∫ q, physicalThermalSquare D q ∂μ₂) + 2 * ∫ q, tailF D q ∂μ₂ := by
      rw [← integral_sub hVi hCvi, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hThi μ₂).const_mul 2) ((hTli μ₂).const_mul 2)]
      exact integral_mono (hVi.sub hCvi) (((hThi μ₂).const_mul 2).add ((hTli μ₂).const_mul 2))
        fun q => perq D hρ hJ hclip q
    have step2 : ∫ q, physicalThermalSquare D q ∂μ₂ ≤ CT * L ^ CT / (M * v) := by
      have hle : μ₂ ≤ (freeMeasure D).restrict {q : Level | v ≤ cdf D q} :=
        hsnd.trans (hEle.trans (Measure.restrict_mono (fun q hq => hq.1.2.1) le_rfl))
      have hLi : Integrable (fun q => longitudinal D q + physicalThermalSquare D q)
          ((freeMeasure D).restrict {q : Level | v ≤ cdf D q}) :=
        (intQ (mLg D) 4 (Lg_abs D)).add (hThi _)
      calc _ ≤ ∫ q, physicalThermalSquare D q ∂(freeMeasure D).restrict {q : Level | v ≤ cdf D q} :=
            integral_mono_measure hle (ae_of_all _ (Th_nonneg D)) (hThi _)
        _ ≤ ∫ q in {q : Level | v ≤ cdf D q},
              longitudinal D q + physicalThermalSquare D q ∂freeMeasure D :=
            integral_mono (hThi _) hLi fun q => by linarith [Lg_nonneg D q]
        _ ≤ _ := ((hCT D hDβ hmom).2 v hv)
    have step3 : ∫ q, tailF D q ∂μ₂ ≤ (bins.length : ℝ) * (2 * (CM * L ^ CM / (M * v))) := by
      let F : Fin bins.length → Measure Level := fun j => fullRecoveryMeanBin D i (bins[j])
      haveI hF : ∀ j, IsFiniteMeasure (F j) := fun j => by
        simp only [F, fullRecoveryMeanBin]; infer_instance
      have hmeanae := mean_ae D E hmeanCont
      have hHm : MeasurableSet E.cuts.meanHull := by
        rcases hH with h | ⟨a, b, h⟩ <;> rw [h]
        · exact MeasurableSet.empty
        · exact measurableSet_Icc
      have hle : μ₂ ≤ ∑ j, F j := by
        calc μ₂ ≤ E.measure := hsnd
          _ = E.measure.restrict (expectedSelfOverlap D ⁻¹' E.cuts.meanHull) :=
              (Measure.restrict_eq_self_of_ae_mem hmeanae).symm
          _ ≤ ((freeMeasure D).restrict (cdfBand D i ∩ physicalInterior)).restrict
                (expectedSelfOverlap D ⁻¹' E.cuts.meanHull) := Measure.restrict_mono subset_rfl hEle
          _ = (freeMeasure D).restrict (expectedSelfOverlap D ⁻¹' E.cuts.meanHull ∩
                (cdfBand D i ∩ physicalInterior)) := Measure.restrict_restrict ((mE D) hHm)
          _ ≤ (freeMeasure D).restrict (⋃ j : Fin bins.length,
                cdfBand D i ∩ expectedSelfOverlap D ⁻¹' bins[j]) := by
              refine Measure.restrict_mono ?_ le_rfl
              rintro q ⟨hq1, hq2, -⟩
              have hq1' : expectedSelfOverlap D q ∈ ⋃ J ∈ bins, J := by
                rw [hbins.1]; exact hq1
              simp only [Set.mem_iUnion, exists_prop] at hq1'
              obtain ⟨J, hJ, hqJ⟩ := hq1'
              obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hJ
              exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hq2, hqJ⟩
          _ ≤ Measure.sum (fun j : Fin bins.length =>
                (freeMeasure D).restrict (cdfBand D i ∩ expectedSelfOverlap D ⁻¹' bins[j])) :=
              Measure.restrict_iUnion_le
          _ = ∑ j, F j := Measure.sum_fintype _
      calc _ ≤ ∫ q, tailF D q ∂(∑ j, F j) :=
            integral_mono_measure hle (ae_of_all _ (Tl_nonneg D)) (hTli _)
        _ = ∑ j, ∫ q, tailF D q ∂(F j) :=
            integral_finsetSum_measure fun j _ => hTli _
        _ ≤ ∑ _j : Fin bins.length, 2 * (CM * L ^ CM / (M * v)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have e : ∫ q, tailF D q ∂(F j) = recoveryMeanTail D i bins[j] true +
                recoveryMeanTail D i bins[j] false := by
              rw [integral_congr_ae (μ := F j) (ae_of_all _ (Tl_split D)), integral_add (intQ (mtail D true) 1 (tail_abs D true))
                (intQ (mtail D false) 1 (tail_abs D false))]
              rfl
            rw [e]
            have h1 := htail bins[j] (List.getElem_mem j.isLt) true
            have h2 := htail bins[j] (List.getElem_mem j.isLt) false
            linarith
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

    set u := (M * v)⁻¹ with hu
    set w := (M * T)⁻¹ with hw
    have hu0 : 0 < u := inv_pos.mpr (mul_pos hM hv)
    have hw0 : 0 < w := inv_pos.mpr (mul_pos hM hT)
    have huw : (1 + v / T) * u = u + w := by
      rw [hu, hw]; field_simp
    have a1 : CT * L ^ CT / (M * v) ≤ CT * L ^ k * u := by
      rw [div_eq_mul_inv, ← hu]; gcongr
    have a2 : (bins.length : ℝ) * (CM * L ^ CM / (M * v)) ≤
        (8 * A + 3) * CM * L ^ k * (u + w) := by
      rw [div_eq_mul_inv, ← hu, ← huw]
      have : (bins.length : ℝ) * (CM * L ^ CM * u) ≤
          ((8 * A + 3) * (1 + v / T)) * (CM * L ^ k * u) :=
        mul_le_mul hlen (by gcongr) (by positivity) (by positivity)
      linarith
    have a3 : 0 ≤ CT * L ^ k * w := by positivity
    have key : (∫ q, (∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D) ∂μ₂) ≤
        (∫ q, clippedCovariance D q q ∂μ₂) + C * L ^ k * (u + w) := by
      rw [hC]
      nlinarith
    rw [htr]
    calc D.ρ * integratedVariance D μ₂ ≤
          D.ρ * ((∫ q, clippedCovariance D q q ∂μ₂) + C * L ^ k * (u + w)) :=
          mul_le_mul_of_nonneg_left key hρ.le
      _ = _ := by ring

theorem _root_.SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.main :
    SKUpper.ExtractionGeometryStatementV2 → SKUpper.BandThermalTraceStatement →
      SKUpper.MeanBinTailsStatement → SKUpper.JointSpinVersionStatement →
        SKUpper.III.Portable.ClipRecoveryStatement →
          SKUpper.FullInputRecoveryFullMeanBinsV3Statement :=
  fun h1 h2 h3 h4 h5 => core h1 h2 h3 h4 h5

end SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c
