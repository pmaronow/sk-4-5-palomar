module
public import SKUpper.Assemblies.III.ReservedPrivateForkReadoutV6
public import SKUpper.Statements.III.PrivateForkVariance
public import SKUpper.Assemblies.III.ClipEstimates
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.Assemblies.III.ReservedPrivateForkReadoutV6

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped BigOperators

namespace SKUpper

private theorem clip_abs_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |clip b x| ≤ b := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_nonexpansive (b x y : ℝ) :
    |clip b x - clip b y| ≤ |x - y| := by
  have h (u v : ℝ) (huv : u ≤ v) :
      0 ≤ clip b v - clip b u ∧ clip b v - clip b u ≤ v - u := by
    have hm := min_le_min_left b huv
    constructor
    · exact sub_nonneg.mpr (max_le_max_left (-b) hm)
    · unfold clip
      grind
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (by linarith [(h x y hxy).1])]
    linarith [(h x y hxy).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (h y x hyx).1]
    exact (h y x hyx).2

private theorem weightedVariance_le_secondMoment {I : Type} [Fintype I]
    (w f : I → ℝ) (c : ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * (f i - ∑ j, w j * f j) ^ 2) ≤ ∑ i, w i * (f i - c) ^ 2 := by
  let m := ∑ i, w i * f i
  change (∑ i, w i * (f i - m) ^ 2) ≤ ∑ i, w i * (f i - c) ^ 2
  have hm : (∑ i, w i * (f i - m)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_self _
  have he :
      (∑ i, w i * (f i - c) ^ 2) = (∑ i, w i * (f i - m) ^ 2) + (m - c) ^ 2 := by
    calc
      _ = ∑ i, (w i * (f i - m) ^ 2 + w i * (f i - m) * (2 * (m - c)) +
          w i * (m - c) ^ 2) := Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hm, hw, zero_mul, add_zero, one_mul]
  rw [he]
  linarith [sq_nonneg (m - c)]

private theorem cappedClipVariance
    (weighted : ClipEstimatesStatement)
    {I : Type} [Fintype I] (w r : I → ℝ) (x : ℝ) {a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hb : 0 ≤ b) (hba : b ≤ a) :
    (∑ i, w i * ((2 * |x| + a) *
      (clip b (x + r i) - ∑ j, w j * clip b (x + r j))) ^ 2) ≤
      (9 * a) ^ 2 * ∑ i, w i * (r i) ^ 2 := by
  let f := fun i => clip b (x + r i)
  let L := 2 * |x| + a
  have ha := hb.trans hba
  calc
    _ = L ^ 2 * ∑ i, w i * (f i - ∑ j, w j * f j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by dsimp only [f]; ring)
    _ ≤ L ^ 2 * ∑ i, w i * (f i - clip b x) ^ 2 :=
      mul_le_mul_of_nonneg_left (weightedVariance_le_secondMoment w f (clip b x) hsum)
        (sq_nonneg _)
    _ = ∑ i, w i * (L * (f i - clip b x)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ i, w i * ((9 * a) ^ 2 * (r i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [← mul_pow]
      apply sq_le_sq.mpr
      rw [abs_mul, abs_of_nonneg (show 0 ≤ L by dsimp [L]; positivity), abs_mul,
        abs_of_nonneg (show 0 ≤ 9 * a by positivity)]
      have h₁ : |x| * |f i - clip b x| ≤ 4 * b * |r i| := (weighted b hb x (r i)).2
      have h₂ : |f i - clip b x| ≤ |r i| := by
        simpa only [f, add_sub_cancel_left] using clip_nonexpansive b (x + r i) x
      dsimp only [L]
      calc
        _ = 2 * (|x| * |f i - clip b x|) + a * |f i - clip b x| := by ring
        _ ≤ 2 * (4 * b * |r i|) + a * |r i| :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (mul_le_mul_of_nonneg_left h₂ ha)
        _ ≤ (9 * a) * |r i| := by
          have h := mul_le_mul_of_nonneg_right hba (abs_nonneg (r i))
          linarith
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem abs_integral_product_le {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun z => f z ^ 2) μ) (hg : Integrable (fun z => g z ^ 2) μ)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ) :
    Integrable (fun z => f z * g z) μ ∧
    (∫ z, |f z| * |g z| ∂μ) ≤
      Real.sqrt (∫ z, f z ^ 2 ∂μ) * Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
  have hf₂ := (memLp_two_iff_integrable_sq hfm).mpr hf
  have hg₂ := (memLp_two_iff_integrable_sq hgm).mpr hg
  refine ⟨hf₂.integrable_mul hg₂, ?_⟩
  have hconj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
    (Filter.Eventually.of_forall fun z => abs_nonneg (f z))
    (Filter.Eventually.of_forall fun z => abs_nonneg (g z))
    (by simpa [Real.norm_eq_abs] using hf₂.norm)
    (by simpa [Real.norm_eq_abs] using hg₂.norm)
  simpa only [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h

private theorem payoff_of_energy_bounds {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {r c x y : Ω → ℝ} {a b T J : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hT : 0 ≤ T)
    (hr : AEStronglyMeasurable r μ) (hc : AEStronglyMeasurable c μ)
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ)
    (hr₂ : Integrable (fun z => r z ^ 2) μ)
    (hcap₂ : Integrable (fun z => ((2 * |x z| + a) * c z) ^ 2) μ)
    (hover₂ : Integrable (fun z => (max 0 (|y z| - 2 * |x z| - a)) ^ 2) μ)
    (hr_le : (∫ z, r z ^ 2 ∂μ) ≤ T)
    (hcap_le : (∫ z, ((2 * |x z| + a) * c z) ^ 2 ∂μ) ≤ (9 * a) ^ 2 * T)
    (hover_le : (∫ z, (max 0 (|y z| - 2 * |x z| - a)) ^ 2 ∂μ) ≤ J)
    (hclip : ∀ᵐ z ∂μ, |c z| ≤ 2 * b) :
    |∫ z, c z * r z * y z ∂μ| ≤ 9 * a * T + 2 * b * Real.sqrt T * Real.sqrt J := by
  let L := fun z => 2 * |x z| + a
  let e := fun z => max 0 (|y z| - 2 * |x z| - a)
  let f := fun z => L z * c z
  have ha := hb.trans hba
  have hfm : AEMeasurable f μ :=
    (hx.aemeasurable.abs.const_mul 2 |>.add_const a).mul hc.aemeasurable
  have hem : AEMeasurable e μ :=
    aemeasurable_const.max ((hy.aemeasurable.abs.sub (hx.aemeasurable.abs.const_mul 2)).sub_const a)
  obtain ⟨hfi, hf⟩ := abs_integral_product_le (f := r) (g := f) hr₂ hcap₂ hr hfm.aestronglyMeasurable
  obtain ⟨hei, he⟩ := abs_integral_product_le (f := r) (g := e) hr₂ hover₂ hr hem.aestronglyMeasurable
  have hfi' : Integrable (fun z => |r z| * |f z|) μ := by
    simpa only [abs_mul] using hfi.abs
  have hei' : Integrable (fun z => (2 * b) * (|r z| * |e z|)) μ := by
    simpa only [abs_mul] using hei.abs.const_mul (2 * b)
  have hpoint : ∀ᵐ z ∂μ, ‖c z * r z * y z‖ ≤ |r z| * |f z| + (2 * b) * (|r z| * |e z|) := by
    filter_upwards [hclip] with z hz
    have hL : 0 ≤ L z := by dsimp [L]; positivity
    have he₀ : 0 ≤ e z := le_max_left _ _
    have hy' : |y z| ≤ L z + e z := by
      have h := le_max_right 0 (|y z| - 2 * |x z| - a)
      dsimp only [L, e]
      linarith
    simp only [Real.norm_eq_abs, abs_mul, f, abs_of_nonneg hL, abs_of_nonneg he₀]
    calc
      _ ≤ (|c z| * |r z|) * (L z + e z) :=
        mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = |r z| * (L z * |c z|) + |c z| * (|r z| * e z) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hz
        (mul_nonneg (abs_nonneg (r z)) he₀)) _
  have hroot : Real.sqrt ((9 * a) ^ 2 * T) = 9 * a * Real.sqrt T := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h₁ : (∫ z, |r z| * |f z| ∂μ) ≤ 9 * a * T := by
    calc
      _ ≤ Real.sqrt (∫ z, r z ^ 2 ∂μ) * Real.sqrt (∫ z, f z ^ 2 ∂μ) := hf
      _ ≤ Real.sqrt T * Real.sqrt ((9 * a) ^ 2 * T) :=
        mul_le_mul (Real.sqrt_le_sqrt hr_le) (Real.sqrt_le_sqrt hcap_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [hroot, show Real.sqrt T * (9 * a * Real.sqrt T) = 9 * a * (Real.sqrt T)^2 by ring,
          Real.sq_sqrt hT]
  have h₂ : (∫ z, |r z| * |e z| ∂μ) ≤ Real.sqrt T * Real.sqrt J :=
    he.trans (mul_le_mul (Real.sqrt_le_sqrt hr_le) (Real.sqrt_le_sqrt hover_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∫ z, |r z| * |f z| + (2 * b) * (|r z| * |e z|) ∂μ := by
      simpa only [Real.norm_eq_abs, Pi.add_apply] using
        norm_integral_le_of_norm_le (hfi'.add hei') hpoint
    _ = (∫ z, |r z| * |f z| ∂μ) + 2 * b * (∫ z, |r z| * |e z| ∂μ) := by
      rw [integral_add hfi' hei', integral_const_mul]
    _ ≤ _ := by
      rw [mul_assoc (2 * b)]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))

private theorem pairIntegral_eq_sum {S : Type} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν] (f : S × S → ℝ) :
    (∫ z, f z ∂ν.prod ν) = ∑ s, ∑ t, ν.real {s} * ν.real {t} * f (s,t) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
  rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul]
  rfl

private theorem clip_sub_mean_le {I : Type} [Fintype I] (w f : I → ℝ) {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hf : ∀ i, |f i| ≤ b) (i : I) :
    |f i - ∑ j, w j * f j| ≤ 2 * b := by
  have hmean : |∑ j, w j * f j| ≤ b := by
    calc
      _ ≤ ∑ j, |w j * f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, w j * b := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hw j)]
        exact mul_le_mul_of_nonneg_left (hf j) (hw j)
      _ = b := by rw [← Finset.sum_mul, hW, one_mul]
  exact (abs_sub _ _).trans (by linarith only [hf i, hmean])

private theorem nativeClipResidual_norm (D : Trial) (q : Level) (z : Sample D)
    (st : Configuration D.N × Configuration D.N) :
    |clipResidual D q z st.1 st.2| ≤ 2 * signedMesh D := by
  let b := signedMesh D
  have hb : 0 ≤ b := by unfold b signedMesh endpointWidth; positivity
  let ν := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
  let w := fun v : Configuration D.N × Configuration D.N => ν.real {v.1} * ν.real {v.2}
  let f := fun v : Configuration D.N × Configuration D.N =>
    clip b (overlap D.N v.1 v.2 - expectedSelfOverlap D q)
  have hm : pairClip D q z = ∑ v, w v * f v := by
    rw [Fintype.sum_prod_type]
    rfl
  have he : clipResidual D q z st.1 st.2 = f st - ∑ v, w v * f v := by
    unfold clipResidual centeredPairClip projectedClip
    rw [hm]
    change f st - clipMean D q - (_ - clipMean D q) = _
    ring
  rw [he]
  exact clip_sub_mean_le w f (fun _ => by dsimp only [w]; positivity) (pairWeights_sum ν)
    (fun _ => clip_abs_le hb _) st

private theorem protectedPart_private_norm {D : Trial} {H : HistoryTree 4}
    (q : Level) (X : ConnectedSummand H) (z : ObservedTreeSample D.N X.arity 3) :
    |physicalProtectedPart q X z .privateResidual| ≤ 2 * signedMesh D := by
  let ν := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
    (oldTimeBound D) q ((z.1, 0), WithLp.toLp 2 (z.2.2 0))
  let w := fun v : Configuration D.N × Configuration D.N => ν.real {v.1} * ν.real {v.2}
  let f := fun v : Configuration D.N × Configuration D.N =>
    clip (signedMesh D) (overlap D.N v.1 v.2 - expectedSelfOverlap D q)
  let st := (z.2.1 (X.original 2), z.2.1 (X.original 3))
  have hb : 0 ≤ signedMesh D := by unfold signedMesh endpointWidth; positivity
  change |f st - clipMean D q - (∑ s, ∑ t, w (s,t) * (f (s,t) - clipMean D q))| ≤ _
  rw [← Fintype.sum_prod_type (fun v => w v * (f v - clipMean D q))]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change |f st - clipMean D q - ((∑ v, w v * f v) - (∑ v, w v) * clipMean D q)| ≤ _
  rw [pairWeights_sum ν, one_mul, sub_sub_sub_cancel_right]
  exact clip_sub_mean_le w f (fun _ => by dsimp only [w]; positivity) (pairWeights_sum ν)
    (fun _ => clip_abs_le hb _) st

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nativeCappedEnergy
    (joint : JointSpinVersionStatement)
    (weighted : ClipEstimatesStatement) (D : Trial)
    (hρ : 0 < D.ρ) (q : Level) (a : ℝ) (ha : signedMesh D ≤ a) :
    (∫ z, ((2 * |centeredSelf D q z.1| + a) * clipResidual D q z.1 z.2.1 z.2.2) ^ 2
      ∂replicaLaw D q) ≤ (9 * a) ^ 2 * physicalThermalSquare D q := by
  let b := signedMesh D
  have hb : 0 ≤ b := by unfold b signedMesh endpointWidth; positivity
  let μ := physicalLaw D
  let K := terminalKernel D q
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel K := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let ρ := μ ⊗ₘ (K ×ₖ K)
  let _ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (μ ⊗ₘ (K ×ₖ K)))
  let x := centeredSelf D q
  let r := fun z : Sample D × (Configuration D.N × Configuration D.N) =>
    overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1
  let c := fun z : Sample D × (Configuration D.N × Configuration D.N) =>
    clipResidual D q z.1 z.2.1 z.2.2
  have hself : Measurable (selfOverlap D q) := measurable_vectorSelfOverlap
    D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hx : Measurable x := hself.sub_const (expectedSelfOverlap D q)
  have hr : Measurable r := by
    let O := fun st : Configuration D.N × Configuration D.N => overlap D.N st.1 st.2
    have hm : Measurable O := measurable_of_finite O
    change Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      O z.2 - selfOverlap D q z.1)
    exact (hm.comp measurable_snd).sub (hself.comp measurable_fst)
  have hclip : Measurable (clip b) := by
    change Measurable (fun x : ℝ => max (-b) (min b x))
    exact measurable_const.max (measurable_const.min measurable_id)
  have hw (σ : Configuration D.N) : Measurable (fun z => jointSpinWeight D q z σ) := by
    let g : Level × Sample D → ℝ := fun t => jointSpinWeight D t.1 t.2 σ
    have hg : Measurable g := (joint D hρ).1 σ
    change Measurable (g ∘ fun z : Sample D => (q,z))
    exact hg.comp (measurable_const.prodMk measurable_id)
  have hpair : Measurable (pairClip D q) := by
    unfold pairClip
    apply Finset.measurable_sum
    intro σ _
    apply Finset.measurable_sum
    intro τ _
    exact ((hw σ).mul (hw τ)).mul_const _
  have hc : Measurable c := by
    have hO : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
        overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) :=
      (measurable_of_finite (fun st : Configuration D.N × Configuration D.N =>
        overlap D.N st.1 st.2 - expectedSelfOverlap D q)).comp measurable_snd
    have he (z : Sample D × (Configuration D.N × Configuration D.N)) :
        c z = clip b (overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) - pairClip D q z.1 := by
      dsimp [c, clipResidual, centeredPairClip, projectedClip, b, signedMesh]
      ring
    rw [funext he]
    exact (hclip.comp hO).sub (hpair.comp measurable_fst)
  have hr_bdd (z : Sample D × (Configuration D.N × Configuration D.N)) : |r z| ≤ 2 := by
    have hs := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
      (oldTimeBound D) q z.1
    change 0 ≤ selfOverlap D q z.1 ∧ selfOverlap D q z.1 ≤ 1 at hs
    have ht : |overlap D.N z.2.1 z.2.2| ≤ 1 := abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hs.1]
      linarith only [ht, hs.2])
  have hx_bdd (z : Sample D) : |x z| ≤ 1 := by
    have hs := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
      (oldTimeBound D) q z
    have hm := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) q
    change 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 at hs
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at hm
    change |selfOverlap D q z - expectedSelfOverlap D q| ≤ 1
    exact abs_le.mpr ⟨by linarith only [hs.1, hm.2], by linarith only [hs.2, hm.1]⟩
  have hri : Integrable (fun z => r z ^ 2) ρ := by
    apply Integrable.of_bound (hr.pow_const 2).aestronglyMeasurable 4
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h : |r z| ≤ |(2 : ℝ)| := by simpa using hr_bdd z
    nlinarith only [sq_le_sq.mpr h]
  have hci : Integrable (fun z => ((2 * |x z.1| + a) * c z) ^ 2) ρ := by
    have hM := ((((hx.comp measurable_fst).abs.const_mul 2).add_const a).mul hc).pow_const 2
    apply Integrable.of_bound hM.aestronglyMeasurable (((2 + a) * (2 * b)) ^ 2)
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply sq_le_sq.mpr
    have ha₀ := hb.trans ha
    change |(2 * |x z.1| + a) * c z| ≤ |(2 + a) * (2 * b)|
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |x z.1| + a),
      abs_of_nonneg (by positivity : 0 ≤ (2 + a) * (2 * b))]
    have ht : 2 * |x z.1| + a ≤ 2 + a := by linarith only [hx_bdd z.1]
    exact mul_le_mul ht (nativeClipResidual_norm D q z.1 z.2) (abs_nonneg _) (by positivity)
  change (∫ z, ((2 * |x z.1| + a) * c z) ^ 2 ∂(μ ⊗ₘ (K ×ₖ K))) ≤
    (9 * a) ^ 2 * (∫ z, r z ^ 2 ∂(μ ⊗ₘ (K ×ₖ K)))
  rw [Measure.integral_compProd hci, Measure.integral_compProd hri, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact .of_forall fun z => integral_nonneg fun _ => sq_nonneg _
  · exact (hri.integral_compProd).const_mul _
  have hj : ∀ᵐ z ∂μ, ∀ σ, jointSpinWeight D q z σ = (K z).real {σ} :=
    ae_all_iff.mpr ((joint D hρ).2 q)
  filter_upwards [hj] with z hz
  rw [Kernel.prod_apply, pairIntegral_eq_sum (K z), pairIntegral_eq_sum (K z)]
  let w := fun st : Configuration D.N × Configuration D.N => (K z).real {st.1} * (K z).real {st.2}
  have hm : pairClip D q z =
      ∑ st, w st * clip b (x z + r (z, st)) := by
    rw [Fintype.sum_prod_type]
    unfold pairClip
    simp_rw [hz]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
    change w (σ,τ) * clip b (overlap D.N σ τ - expectedSelfOverlap D q) = _
    congr 2
    dsimp [x, r, centeredSelf]
    ring
  have he (st : Configuration D.N × Configuration D.N) :
      c (z, st) = clip b (x z + r (z, st)) -
        ∑ j, w j * clip b (x z + r (z, j)) := by
    unfold c clipResidual centeredPairClip projectedClip
    rw [← hm]
    have h : x z + r (z, st) = overlap D.N st.1 st.2 - expectedSelfOverlap D q := by
      dsimp [x, r, centeredSelf]
      ring
    rw [h]
    change _ - clipMean D q - (_ - clipMean D q) = _
    simp only [b, signedMesh]
    ring
  change (∑ s, ∑ t, w (s,t) * ((2 * |x z| + a) * c (z, s,t)) ^ 2) ≤
    (9 * a) ^ 2 * ∑ s, ∑ t, w (s,t) * r (z, s,t) ^ 2
  rw [← Fintype.sum_prod_type (fun st => w st * ((2 * |x z| + a) * c (z, st)) ^ 2),
    ← Fintype.sum_prod_type (fun st => w st * r (z, st) ^ 2)]
  simp_rw [he]
  exact cappedClipVariance weighted w (fun st => r (z, st)) (x z) (fun st => by
    dsimp only [w]; positivity) (pairWeights_sum (K z)) hb ha

private theorem measurable_enteringSelf (D : Trial) (q : Level) :
    Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) => enteringSelf D q z.1 z.2) := by
  have hparam : Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
      (q, (z.1, (0 : ℝ)), WithLp.toLp 2 z.2)) :=
    measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 _).comp measurable_snd))
  have hg := (measurable_vectorMeasureGradient D.profile.val D.β (oldTime D)
    (oldTimeBound D)).comp hparam
  unfold enteringSelf
  exact (Finset.measurable_sum _ fun i _ => ((EuclideanSpace.proj i).measurable.comp hg).pow_const 2).div_const _

private theorem enteringSelf_range (D : Trial) (q : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) : 0 ≤ enteringSelf D q g x ∧ enteringSelf D q g x ≤ 1 := by
  let G := vectorMeasureGradient D.profile.val D.β (oldTime D) q (g,0) (WithLp.toLp 2 x)
  have hn : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hG := norm_vectorMeasureGradient_le D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (g,0) (WithLp.toLp 2 x)
  change 0 ≤ (∑ i, (G i)^2) / (D.N : ℝ) ∧ (∑ i, (G i)^2) / (D.N : ℝ) ≤ 1
  refine ⟨by positivity, (div_le_one hn).2 ?_⟩
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hG).trans_eq (Real.sq_sqrt hn.le)

private theorem expectedSelfOverlap_range (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem measurable_observation_entrance {m k l : ℕ} (i : Fin l) :
    Measurable (fun z : ObservedTreeSample m k l => (z.1,z.2.2 i)) :=
  measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)

private theorem measurable_physicalPairPart {D : Trial} {k l : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (i : Fin l) (part : OverlapPart) :
    Measurable (fun z : ObservedTreeSample D.N k l =>
      physicalPairPart D G ab z.1 z.2.1 (z.2.2 i) part) := by
  have he := (measurable_enteringSelf D (pairMeet G ab)).comp
    (measurable_observation_entrance (m := D.N) (k := k) i)
  cases part
  · exact he.sub_const _
  · have hm := (measurable_of_finite (fun σ : Fin k → Configuration D.N =>
        overlap D.N (σ ab.1) (σ ab.2))).comp
      (measurable_snd.fst : Measurable (fun z : ObservedTreeSample D.N k l => z.2.1))
    exact hm.sub he

private theorem physicalPairPart_bound {D : Trial} {k l : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (i : Fin l) (z : ObservedTreeSample D.N k l) :
    |physicalPairPart D G ab z.1 z.2.1 (z.2.2 i) .prefix| ≤ 1 ∧
    |physicalPairPart D G ab z.1 z.2.1 (z.2.2 i) .thermal| ≤ 2 := by
  obtain ⟨h₀, h₁⟩ := enteringSelf_range D (pairMeet G ab) z.1 (z.2.2 i)
  obtain ⟨h₂, h₃⟩ := expectedSelfOverlap_range D (pairMeet G ab)
  constructor
  · apply abs_le.mpr
    let t := enteringSelf D (pairMeet G ab) z.1 (z.2.2 i) - expectedSelfOverlap D (pairMeet G ab)
    change -1 ≤ t ∧ t ≤ 1
    dsimp only [t]
    exact ⟨by linarith only [h₀,h₃], by linarith only [h₁,h₂]⟩
  · change |overlap D.N (z.2.1 ab.1) (z.2.1 ab.2) -
      enteringSelf D (pairMeet G ab) z.1 (z.2.2 i)| ≤ 2
    have ho : |overlap D.N (z.2.1 ab.1) (z.2.1 ab.2)| ≤ 1 :=
      abs_vectorOverlap_le_one D.positiveSize _ _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h₀]; linarith only [ho, h₁])

private theorem measurable_protectedPart_private {D : Trial} {H : HistoryTree 4}
    (q : Level) (X : ConnectedSummand H) :
    Measurable (fun z : ObservedTreeSample D.N X.arity 3 =>
      physicalProtectedPart q X z .privateResidual) := by
  have hv : Measurable (protectedValue (D := D) q X) := measurable_of_finite _
  have he := (measurable_enteringClip D q).comp
    (measurable_observation_entrance (m := D.N) (k := X.arity) (0 : Fin 3))
  exact (hv.comp measurable_snd.fst).sub he

private theorem physicalRow_admissible (D : Trial) : AdmissibleRow (physicalRow D) := by
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, D.profile.property,
     fun _ => div_nonneg (mul_nonneg (sq_nonneg _) ht) (Nat.cast_nonneg _), fun _ => ?_⟩
  refine ⟨by simp [physicalRow], fun _ _ h => mul_le_mul_of_nonneg_left h hs, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp (LipschitzWith.subtype_val _)⟩

private theorem physicalSummandLaw_probability {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) : IsProbabilityMeasure (physicalSummandLaw D X 2 3) := by
  let G := X.history.original
  let R := physicalRow D
  have hn := (Marked.normalizedRowLawsV3.1 D.N R (physicalRow_admissible D)).2.2.2.2.2.2.2
  exact Marked.observedTreeLaw_probability R G _ _
    (hn G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)

private theorem integrable_sq_of_abs_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {B : ℝ} (hm : Measurable f) (hB : 0 ≤ B)
    (h : ∀ z, |f z| ≤ B) : Integrable (fun z => f z ^ 2) P := by
  apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B ^ 2)
  refine .of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hB] using h z)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem physicalComponentMoment_of_energies
    (joint : JointSpinVersionStatement) (weighted : ClipEstimatesStatement)
    {D : Trial} (hρ : 0 < D.ρ) {H : HistoryTree 4} (X : ConnectedSummand H)
    (p q : Level) (a : ℝ) (ha : signedMesh D ≤ a) (earlyFirst : Bool) :
    let P := physicalSummandLaw D X 2 3
    let G := X.history.original
    let c := fun z => physicalProtectedPart q X z .privateResidual
    let x := fun z : ObservedTreeSample D.N X.arity 3 =>
      enteringSelf D q z.1 (z.2.2 0) - expectedSelfOverlap D q
    let r := fun z : ObservedTreeSample D.N X.arity 3 =>
      if earlyFirst then physicalPairPart D G X.first z.1 z.2.1 (z.2.2 1) .thermal
      else physicalPairPart D G X.second z.1 z.2.1 (z.2.2 2) .thermal
    let y := fun z : ObservedTreeSample D.N X.arity 3 =>
      if earlyFirst then physicalPairPart D G X.second z.1 z.2.1 (z.2.2 2) .prefix
      else physicalPairPart D G X.first z.1 z.2.1 (z.2.2 1) .prefix
    let capped := fun z => ((2 * |x z| + a) * c z) ^ 2
    let excess := fun z => (max 0 (|y z| - 2 * |x z| - a)) ^ 2
    (∫ z, r z ^ 2 ∂P) = physicalThermalSquare D q →
    (∫ z, capped z ∂P) =
      (∫ z, ((2 * |centeredSelf D q z.1| + a) * clipResidual D q z.1 z.2.1 z.2.2) ^ 2
        ∂replicaLaw D q) →
    (∫ z, excess z ∂P) = reservedOverflowAt D a (p,q) →
    |physicalComponentMoment (D := D) q X (if earlyFirst then .thermal else .prefix)
      (if earlyFirst then .prefix else .thermal) .privateResidual| ≤
      9 * a * thermalMoment D q + 2 * signedMesh D * Real.sqrt (thermalMoment D q) *
        Real.sqrt (reservedOverflowAt D a (p,q)) := by
  intro P G c x r y capped excess hthermal hcap hover
  let _ : IsProbabilityMeasure P := physicalSummandLaw_probability X
  have hb : 0 ≤ signedMesh D := by unfold signedMesh endpointWidth; positivity
  have ha₀ := hb.trans ha
  have hr : Measurable r := by
    cases earlyFirst
    · exact measurable_physicalPairPart (D := D) G X.second (2 : Fin 3) .thermal
    · exact measurable_physicalPairPart (D := D) G X.first (1 : Fin 3) .thermal
  have hy : Measurable y := by
    cases earlyFirst
    · exact measurable_physicalPairPart (D := D) G X.first (1 : Fin 3) .prefix
    · exact measurable_physicalPairPart (D := D) G X.second (2 : Fin 3) .prefix
  have hc : Measurable c := measurable_protectedPart_private q X
  have hx : Measurable x :=
    ((measurable_enteringSelf D q).comp
      (measurable_observation_entrance (m := D.N) (k := X.arity) (0 : Fin 3))).sub_const _
  have hr₂ : Integrable (fun z => r z ^ 2) P := by
    apply integrable_sq_of_abs_bound (B := 2) hr (by norm_num)
    intro z
    cases earlyFirst <;> exact (physicalPairPart_bound _ _ _ z).2
  have hy₁ : ∀ z, |y z| ≤ 1 := by
    intro z
    cases earlyFirst <;> exact (physicalPairPart_bound _ _ _ z).1
  have hx₁ : ∀ z, |x z| ≤ 1 := by
    intro z
    obtain ⟨h₀, h₁⟩ := enteringSelf_range D q z.1 (z.2.2 0)
    obtain ⟨h₂, h₃⟩ := expectedSelfOverlap_range D q
    change |enteringSelf D q z.1 (z.2.2 0) - expectedSelfOverlap D q| ≤ 1
    exact abs_le.mpr ⟨by linarith only [h₀,h₃], by linarith only [h₁,h₂]⟩
  have hcap₂ : Integrable capped P := by
    apply integrable_sq_of_abs_bound ((hx.abs.const_mul 2 |>.add_const a).mul hc)
      (show 0 ≤ (2 + a) * (2 * signedMesh D) by positivity)
    intro z
    change |(2 * |x z| + a) * c z| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |x z| + a)]
    exact mul_le_mul (by linarith only [hx₁ z]) (protectedPart_private_norm q X z)
      (abs_nonneg _) (by positivity)
  have hover₂ : Integrable excess P := by
    have hM : Measurable (fun z => max 0 (|y z| - 2 * |x z| - a)) :=
      measurable_const.max ((hy.abs.sub (hx.abs.const_mul 2)).sub_const a)
    apply integrable_sq_of_abs_bound hM zero_le_one
    intro z
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith only [hy₁ z, abs_nonneg (x z), ha₀])
  have hth : physicalThermalSquare D q ≤ thermalMoment D q :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hm := payoff_of_energy_bounds (a := a) (x := x) (y := y) (r := r) (c := c)
    (T := thermalMoment D q) (J := reservedOverflowAt D a (p,q))
    hb ha (thermalMoment_nonneg D q) hr.aestronglyMeasurable hc.aestronglyMeasurable
    hx.aestronglyMeasurable hy.aestronglyMeasurable hr₂ hcap₂ hover₂
    (hthermal.trans_le hth)
    (hcap.trans_le ((nativeCappedEnergy joint weighted D hρ q a ha).trans
      (mul_le_mul_of_nonneg_left hth (sq_nonneg _))))
    hover.le (.of_forall (protectedPart_private_norm q X))
  have he :
      physicalComponentMoment (D := D) q X (if earlyFirst then .thermal else .prefix)
        (if earlyFirst then .prefix else .thermal) .privateResidual =
      ∫ z, c z * r z * y z ∂P := by
    cases earlyFirst
    · unfold physicalComponentMoment
      apply integral_congr_ae
      exact .of_forall fun _ => mul_right_comm _ _ _
    · rfl
  exact he ▸ hm

theorem privateForkActualMomentV6
    (jointSpin : JointSpinVersionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (hρ : 0 < D.ρ) {H : HistoryTree 4} (X : ConnectedSummand H)
    (p q : Level) (a : ℝ) (ha : signedMesh D ≤ a) (earlyFirst : Bool)
    (protectedDistinct : X.original 2 ≠ X.original 3)
    (protectedMeet : pairMeet X.history.original (X.original 2, X.original 3) = q)
    (earlyDistinct : (X.pair 2 3 (if earlyFirst then 1 else 2)).1 ≠
      (X.pair 2 3 (if earlyFirst then 1 else 2)).2)
    (earlyMeet : pairMeet X.history.original (X.pair 2 3 (if earlyFirst then 1 else 2)) = q)
    (laterMeet : pairMeet X.history.original (X.pair 2 3 (if earlyFirst then 2 else 1)) = p)
    (prefixPair : PrivateForkPrefixPairOnV6 (D := D) X p q (if earlyFirst then 2 else 1)) :
    |physicalComponentMoment (D := D) q X (if earlyFirst then .thermal else .prefix)
      (if earlyFirst then .prefix else .thermal) .privateResidual| ≤
      9 * a * thermalMoment D q + 2 * signedMesh D * Real.sqrt (thermalMoment D q) *
        Real.sqrt (reservedOverflowAt D a (p,q)) := by
  have hT := physicalSummand_thermalSquare_eqV6 dom hρ X 2 3
    (if earlyFirst then 1 else 2) earlyDistinct
  dsimp only at hT
  rw [earlyMeet] at hT
  have hC := privateForkCappedSquare_eqV6 dom hρ X q a protectedDistinct protectedMeet
  have hO := privateForkOverflow_eqV6 X p q a (if earlyFirst then 2 else 1) prefixPair
  apply physicalComponentMoment_of_energies jointSpin clipEstimates_of_deps hρ X p q a ha earlyFirst
  · cases earlyFirst <;> exact hT
  · exact hC
  · cases earlyFirst
    · change pairMeet X.history.original X.first = p at laterMeet
      simpa only [Bool.false_eq_true, ite_false, ite_true, physicalPairPart, laterMeet] using hO
    · change pairMeet X.history.original X.second = p at laterMeet
      simpa only [Bool.false_eq_true, ite_false, ite_true, physicalPairPart, laterMeet] using hO

end SKUpper
