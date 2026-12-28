module
public import SKUpper.Statements.I.ScalarReferenceComparison
public import FRSB.BrownianCrossRemainder
public import StochasticCalculus.ElementaryIto
public import StochasticCalculus.MartingaleFourthMoment

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory StochasticCalculus Paper SKUpper FRSB
open scoped BigOperators NNReal ENNReal

private theorem integral_cube_gaussian_zero (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) = 0 := by
  let μ : Measure ℝ := gaussianReal 0 v
  have hmem4 : MemLp (fun x : ℝ => x) 4 μ := by
    exact memLp_id_gaussianReal 4
  have hmem2 : MemLp (fun x : ℝ => x) 2 μ := by
    exact memLp_id_gaussianReal 2
  have hsq2 : MemLp (fun x : ℝ => x * x) 2 μ :=
    StochasticCalculus.memLp_two_mul_of_memLp_four hmem4 hmem4
  have hcube : Integrable (fun x : ℝ => x ^ 3) μ := by
    have hprod := hsq2.integrable_mul hmem2
    convert hprod using 1
    funext x
    change x ^ 3 = (x * x) * x
    rw [pow_succ, pow_two]
  have hsym : μ.map (fun x : ℝ => -x) = μ := by
    dsimp [μ]
    rw [gaussianReal_map_neg]
    simp
  have hMP : MeasurePreserving (fun x : ℝ => -x) μ μ :=
    ⟨measurable_neg, hsym⟩
  have hchange : (∫ x : ℝ, x ^ 3 ∂μ) = ∫ x : ℝ, (-x) ^ 3 ∂μ := by
    exact (hMP.integral_comp (Homeomorph.neg ℝ).measurableEmbedding
      (fun x : ℝ => x ^ 3)).symm
  have hneg : (fun x : ℝ => (-x) ^ 3) = fun x => -(x ^ 3) := by
    funext x
    ring
  rw [hneg, integral_neg] at hchange
  linarith

private theorem integral_cube_scaledBrownian_increment (β : ℝ) (a b : ℝ≥0)
    (hab : a ≤ b) :
    (∫ ω : Paper.BrownianSample,
      (β * (Paper.canonicalBrownian b ω - Paper.canonicalBrownian a ω)) ^ 3
        ∂Paper.canonicalBrownianMeasure) = 0 := by
  have hLaw := FRSB.hasLaw_scaledBrownian_increment β a b hab
  calc
    _ = ∫ x : ℝ, x ^ 3 ∂gaussianReal 0
        ((β ^ 2 * ((b : ℝ) - a)).toNNReal) := by
      simpa only [Function.comp_apply] using
        (hLaw.integral_comp (f := fun x : ℝ => x ^ 3) (by fun_prop))
    _ = 0 := integral_cube_gaussian_zero _

section Abstract

private theorem integrable_of_fourfold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f X Y Z D : Ω → ℝ}
    (hf : Integrable (fun ω => X ω * Y ω * Z ω * D ω) P)
    (h : ∀ ω, f ω = X ω * Y ω * Z ω * D ω) : Integrable f P :=
  hf.congr (Filter.Eventually.of_forall fun ω => (h ω).symm)

private theorem integrable_sq_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 4 P) : Integrable (fun ω => X ω ^ 2) P := by
  have hmem : MemLp X 2 P := hX.mono_exponent (by norm_num)
  exact hmem.integrable_sq

private theorem integrable_cube_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 4 P) : Integrable (fun ω => X ω ^ 3) P := by
  have hmem : MemLp X ((3 : ℕ) : ℝ≥0∞) P := hX.mono_exponent (by norm_num)
  have hnorm : Integrable (fun ω => ‖X ω ^ 3‖) P := by
    convert hmem.integrable_norm_pow' using 1
    funext ω
    rw [norm_pow]
  exact (integrable_norm_iff (hX.aestronglyMeasurable.pow 3)).mp hnorm

private theorem integrable_sq_mul_sq_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : Ω → ℝ}
    (hA4 : MemLp A 4 P) (hC4 : MemLp C 4 P) :
    Integrable (fun ω => A ω ^ 2 * C ω ^ 2) P :=
  integrable_of_fourfold (StochasticCalculus.integrable_fourfold_of_memLp_four hA4 hA4 hC4 hC4)
    (fun ω => show A ω ^ 2 * C ω ^ 2 = A ω * A ω * C ω * C ω by ring)

private theorem fourth_expansion_identities {Ω : Type*} (M : MeasurableSpace Ω)
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A C V : Ω → ℝ) (s : ℝ)
    (hA : StronglyMeasurable[M] A) (hC : StronglyMeasurable[M] C)
    (hA4 : MemLp A 4 P) (hC4 : MemLp C 4 P) (hV4 : MemLp V 4 P)
    (hind : ∀ Z : Ω → ℝ, StronglyMeasurable[M] Z → IndepFun V Z P)
    (hV1 : ∫ ω, V ω ∂P = 0) (hV2 : ∫ ω, V ω ^ 2 ∂P = s)
    (hV3 : ∫ ω, V ω ^ 3 ∂P = 0) (hV4v : ∫ ω, V ω ^ 4 ∂P = 3 * s ^ 2) :
    (∫ ω, (A ω + C ω * V ω) ^ 2 ∂P) = (∫ ω, A ω ^ 2 ∂P) + s * ∫ ω, C ω ^ 2 ∂P ∧
    (∫ ω, (A ω + C ω * V ω) ^ 4 ∂P) =
      (∫ ω, A ω ^ 4 ∂P) + 6 * s * (∫ ω, A ω ^ 2 * C ω ^ 2 ∂P) + 3 * s ^ 2 * ∫ ω, C ω ^ 4 ∂P := by
  have hVm : AEStronglyMeasurable V P := hV4.aestronglyMeasurable
  have hAm : AEStronglyMeasurable A P := hA4.aestronglyMeasurable
  have hCm : AEStronglyMeasurable C P := hC4.aestronglyMeasurable
  have hV1L : MemLp V 1 P := hV4.mono_exponent (by norm_num)
  have hVi : Integrable V P := memLp_one_iff_integrable.mp hV1L
  have hV2m : AEStronglyMeasurable (fun ω => V ω ^ 2) P := hVm.pow 2
  have hV3m : AEStronglyMeasurable (fun ω => V ω ^ 3) P := hVm.pow 3
  have hV4m : AEStronglyMeasurable (fun ω => V ω ^ 4) P := hVm.pow 4
  have hV2i : Integrable (fun ω => V ω ^ 2) P := integrable_sq_of_four hV4
  have hV3i : Integrable (fun ω => V ω ^ 3) P := integrable_cube_of_four hV4
  have hV4i : Integrable (fun ω => V ω ^ 4) P :=
    StochasticCalculus.integrable_pow_four_of_memLp_four hV4
  have hA2i : Integrable (fun ω => A ω ^ 2) P := integrable_sq_of_four hA4
  have hA4i : Integrable (fun ω => A ω ^ 4) P :=
    StochasticCalculus.integrable_pow_four_of_memLp_four hA4
  have hC2i : Integrable (fun ω => C ω ^ 2) P := integrable_sq_of_four hC4
  have hC4i : Integrable (fun ω => C ω ^ 4) P :=
    StochasticCalculus.integrable_pow_four_of_memLp_four hC4
  have hACm : AEStronglyMeasurable (fun ω => A ω * C ω) P := hAm.mul hCm
  have hAC2L : MemLp (fun ω => A ω * C ω) 2 P :=
    StochasticCalculus.memLp_two_mul_of_memLp_four hA4 hC4
  have hAC1L : MemLp (fun ω => A ω * C ω) 1 P := hAC2L.mono_exponent (by norm_num)
  have hACi : Integrable (fun ω => A ω * C ω) P := memLp_one_iff_integrable.mp hAC1L
  have hA3Cm : AEStronglyMeasurable (fun ω => A ω ^ 3 * C ω) P := (hAm.pow 3).mul hCm
  have hA2C2m : AEStronglyMeasurable (fun ω => A ω ^ 2 * C ω ^ 2) P := (hAm.pow 2).mul (hCm.pow 2)
  have hAC3m : AEStronglyMeasurable (fun ω => A ω * C ω ^ 3) P := hAm.mul (hCm.pow 3)
  have hA3Ci : Integrable (fun ω => A ω ^ 3 * C ω) P :=
    integrable_of_fourfold (StochasticCalculus.integrable_fourfold_of_memLp_four hA4 hA4 hA4 hC4)
      (fun ω => show A ω ^ 3 * C ω = A ω * A ω * A ω * C ω by ring)
  have hA2C2i : Integrable (fun ω => A ω ^ 2 * C ω ^ 2) P := integrable_sq_mul_sq_of_four hA4 hC4
  have hAC3i : Integrable (fun ω => A ω * C ω ^ 3) P :=
    integrable_of_fourfold (StochasticCalculus.integrable_fourfold_of_memLp_four hA4 hC4 hC4 hC4)
      (fun ω => show A ω * C ω ^ 3 = A ω * C ω * C ω * C ω by ring)

  have hI1 : IndepFun V (fun ω => A ω ^ 3 * C ω) P := hind _ ((hA.pow 3).mul hC)
  have hI2 : IndepFun (fun ω => V ω ^ 2) (fun ω => A ω ^ 2 * C ω ^ 2) P :=
    (hind _ ((hA.pow 2).mul (hC.pow 2))).comp (by fun_prop : Measurable (fun x : ℝ => x ^ 2))
      measurable_id
  have hI3 : IndepFun (fun ω => V ω ^ 3) (fun ω => A ω * C ω ^ 3) P :=
    (hind _ (hA.mul (hC.pow 3))).comp (by fun_prop : Measurable (fun x : ℝ => x ^ 3)) measurable_id
  have hI4 : IndepFun (fun ω => V ω ^ 4) (fun ω => C ω ^ 4) P :=
    (hind _ (hC.pow 4)).comp (by fun_prop : Measurable (fun x : ℝ => x ^ 4)) measurable_id
  have hI5 : IndepFun V (fun ω => A ω * C ω) P := hind _ (hA.mul hC)
  have hI6 : IndepFun (fun ω => V ω ^ 2) (fun ω => C ω ^ 2) P :=
    (hind _ (hC.pow 2)).comp (by fun_prop : Measurable (fun x : ℝ => x ^ 2)) measurable_id

  have hpt2 : ∀ ω, (A ω + C ω * V ω) ^ 2 =
      A ω ^ 2 + 2 * (V ω * (A ω * C ω)) + V ω ^ 2 * C ω ^ 2 := fun ω => by ring
  have hcross : Integrable (fun ω => V ω * (A ω * C ω)) P := hI5.integrable_mul hVi hACi
  have hcross0 : ∫ ω, V ω * (A ω * C ω) ∂P = 0 := by
    rw [hI5.integral_fun_mul_eq_mul_integral hVm hACm, hV1, zero_mul]
  have hV2C2i : Integrable (fun ω => V ω ^ 2 * C ω ^ 2) P := hI6.integrable_mul hV2i hC2i
  have hVC2 : ∫ ω, V ω ^ 2 * C ω ^ 2 ∂P = s * ∫ ω, C ω ^ 2 ∂P := by
    rw [hI6.integral_fun_mul_eq_mul_integral hV2m (hCm.pow 2), hV2]
  have hsplit2 : ∫ ω, (A ω + C ω * V ω) ^ 2 ∂P =
      ∫ ω, (A ω ^ 2 + 2 * (V ω * (A ω * C ω)) + V ω ^ 2 * C ω ^ 2) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hpt2)
  have hb2a : Integrable (fun ω => A ω ^ 2 + 2 * (V ω * (A ω * C ω))) P :=
    hA2i.add (hcross.const_mul 2)
  have hE2 : ∫ ω, (A ω + C ω * V ω) ^ 2 ∂P = (∫ ω, A ω ^ 2 ∂P) + s * ∫ ω, C ω ^ 2 ∂P := by
    rw [hsplit2, integral_add hb2a hV2C2i, integral_add hA2i (hcross.const_mul 2),
      integral_const_mul, hcross0, hVC2]
    ring

  have hpt4 : ∀ ω, (A ω + C ω * V ω) ^ 4 =
      A ω ^ 4 + 4 * (V ω * (A ω ^ 3 * C ω)) + 6 * (V ω ^ 2 * (A ω ^ 2 * C ω ^ 2)) +
        4 * (V ω ^ 3 * (A ω * C ω ^ 3)) + V ω ^ 4 * C ω ^ 4 := fun ω => by ring
  have hb1 : Integrable (fun ω => 4 * (V ω * (A ω ^ 3 * C ω))) P :=
    (hI1.integrable_mul hVi hA3Ci).const_mul 4
  have hb2 : Integrable (fun ω => 6 * (V ω ^ 2 * (A ω ^ 2 * C ω ^ 2))) P :=
    (hI2.integrable_mul hV2i hA2C2i).const_mul 6
  have hb3 : Integrable (fun ω => 4 * (V ω ^ 3 * (A ω * C ω ^ 3))) P :=
    (hI3.integrable_mul hV3i hAC3i).const_mul 4
  have hb4 : Integrable (fun ω => V ω ^ 4 * C ω ^ 4) P := hI4.integrable_mul hV4i hC4i
  have hd1 : Integrable (fun ω => A ω ^ 4 + 4 * (V ω * (A ω ^ 3 * C ω))) P := hA4i.add hb1
  have hd2 : Integrable (fun ω => A ω ^ 4 + 4 * (V ω * (A ω ^ 3 * C ω)) +
      6 * (V ω ^ 2 * (A ω ^ 2 * C ω ^ 2))) P := hd1.add hb2
  have hd3 : Integrable (fun ω => A ω ^ 4 + 4 * (V ω * (A ω ^ 3 * C ω)) +
      6 * (V ω ^ 2 * (A ω ^ 2 * C ω ^ 2)) + 4 * (V ω ^ 3 * (A ω * C ω ^ 3))) P := hd2.add hb3
  have hsplit4 : ∫ ω, (A ω + C ω * V ω) ^ 4 ∂P =
      ∫ ω, (A ω ^ 4 + 4 * (V ω * (A ω ^ 3 * C ω)) + 6 * (V ω ^ 2 * (A ω ^ 2 * C ω ^ 2)) +
        4 * (V ω ^ 3 * (A ω * C ω ^ 3)) + V ω ^ 4 * C ω ^ 4) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hpt4)
  have hX1 : ∫ ω, V ω * (A ω ^ 3 * C ω) ∂P = 0 := by
    rw [hI1.integral_fun_mul_eq_mul_integral hVm hA3Cm, hV1, zero_mul]
  have hX2 : ∫ ω, V ω ^ 2 * (A ω ^ 2 * C ω ^ 2) ∂P = s * ∫ ω, A ω ^ 2 * C ω ^ 2 ∂P := by
    rw [hI2.integral_fun_mul_eq_mul_integral hV2m hA2C2m, hV2]
  have hX3 : ∫ ω, V ω ^ 3 * (A ω * C ω ^ 3) ∂P = 0 := by
    rw [hI3.integral_fun_mul_eq_mul_integral hV3m hAC3m, hV3, zero_mul]
  have hX4 : ∫ ω, V ω ^ 4 * C ω ^ 4 ∂P = 3 * s ^ 2 * ∫ ω, C ω ^ 4 ∂P := by
    rw [hI4.integral_fun_mul_eq_mul_integral hV4m (hCm.pow 4), hV4v]
  have hE4 : ∫ ω, (A ω + C ω * V ω) ^ 4 ∂P =
      (∫ ω, A ω ^ 4 ∂P) + 6 * s * (∫ ω, A ω ^ 2 * C ω ^ 2 ∂P) + 3 * s ^ 2 * ∫ ω, C ω ^ 4 ∂P := by
    rw [hsplit4, integral_add hd3 hb4, integral_add hd2 hb3, integral_add hd1 hb2,
      integral_add hA4i hb1, integral_const_mul, integral_const_mul, integral_const_mul,
      hX1, hX2, hX3, hX4]
    ring
  exact ⟨hE2, hE4⟩

private theorem step_bounds {Ω : Type*} (M : MeasurableSpace Ω)
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A C V : Ω → ℝ) (c s : ℝ) (hs : 0 ≤ s)
    (hA : StronglyMeasurable[M] A) (hC : StronglyMeasurable[M] C)
    (hA4 : MemLp A 4 P) (hC4 : MemLp C 4 P) (hCb : ∀ ω, |C ω| ≤ c) (hV4 : MemLp V 4 P)
    (hind : ∀ Z : Ω → ℝ, StronglyMeasurable[M] Z → IndepFun V Z P)
    (hV1 : ∫ ω, V ω ∂P = 0) (hV2 : ∫ ω, V ω ^ 2 ∂P = s)
    (hV3 : ∫ ω, V ω ^ 3 ∂P = 0) (hV4v : ∫ ω, V ω ^ 4 ∂P = 3 * s ^ 2) :
    (∫ ω, (A ω + C ω * V ω) ^ 2 ∂P) ≤ (∫ ω, A ω ^ 2 ∂P) + s * c ^ 2 ∧
    (∫ ω, (A ω + C ω * V ω) ^ 4 ∂P) ≤
      (∫ ω, A ω ^ 4 ∂P) + 6 * s * c ^ 2 * (∫ ω, A ω ^ 2 ∂P) + 3 * s ^ 2 * c ^ 4 := by
  obtain ⟨hE2, hE4⟩ := fourth_expansion_identities M A C V s hA hC hA4 hC4 hV4 hind hV1 hV2 hV3 hV4v
  have hC2le : ∀ ω, C ω ^ 2 ≤ c ^ 2 := fun ω => by
    rw [← sq_abs (C ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCb ω) 2
  have hC2i : Integrable (fun ω => C ω ^ 2) P := integrable_sq_of_four hC4
  have hCsq : ∫ ω, C ω ^ 2 ∂P ≤ c ^ 2 := by
    have hpt : ∀ ω, C ω ^ 2 ≤ c ^ 2 := hC2le
    have h := integral_mono hC2i (integrable_const (c ^ 2)) hpt
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h
  have hA2i : Integrable (fun ω => A ω ^ 2) P := integrable_sq_of_four hA4
  have hAC2 : ∫ ω, A ω ^ 2 * C ω ^ 2 ∂P ≤ (∫ ω, A ω ^ 2 ∂P) * c ^ 2 := by
    have hL : Integrable (fun ω => A ω ^ 2 * c ^ 2) P := hA2i.mul_const _
    have hpt : ∀ ω, A ω ^ 2 * C ω ^ 2 ≤ A ω ^ 2 * c ^ 2 := fun ω =>
      mul_le_mul_of_nonneg_left (hC2le ω) (sq_nonneg (A ω))
    have h := integral_mono (integrable_sq_mul_sq_of_four hA4 hC4) hL hpt
    rw [integral_mul_const] at h
    exact h
  have hC4le : ∫ ω, C ω ^ 4 ∂P ≤ c ^ 4 := by
    have hC4i : Integrable (fun ω => C ω ^ 4) P :=
      StochasticCalculus.integrable_pow_four_of_memLp_four hC4
    have hpt : ∀ ω, C ω ^ 4 ≤ c ^ 4 := fun ω => by
      have h1 : C ω ^ 4 = (C ω ^ 2) ^ 2 := by ring
      have h2 : c ^ 4 = (c ^ 2) ^ 2 := by ring
      rw [h1, h2]
      exact pow_le_pow_left₀ (sq_nonneg _) (hC2le ω) 2
    have h := integral_mono hC4i (integrable_const (c ^ 4)) hpt
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using h
  constructor
  · rw [hE2]
    have h := mul_le_mul_of_nonneg_left hCsq hs
    linarith
  · rw [hE4]
    have h1 := mul_le_mul_of_nonneg_left hAC2 (by linarith : (0 : ℝ) ≤ 6 * s)
    have h2 := mul_le_mul_of_nonneg_left hC4le (by positivity : (0 : ℝ) ≤ 3 * s ^ 2)
    linarith

private theorem left_sum_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (F : ℕ → MeasurableSpace Ω) (hF : Monotone F) (hFle : ∀ i, F i ≤ ‹MeasurableSpace Ω›)
    (G X : ℕ → Ω → ℝ) (c s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hG : ∀ i, StronglyMeasurable[F i] (G i)) (hGb : ∀ i ω, |G i ω| ≤ c i)
    (hX : ∀ i, StronglyMeasurable[F (i + 1)] (X i))
    (hXind : ∀ i (Z : Ω → ℝ), StronglyMeasurable[F i] Z → IndepFun (X i) Z P)
    (hX4 : ∀ i, MemLp (X i) 4 P)
    (hX1 : ∀ i, ∫ ω, X i ω ∂P = 0) (hX2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = s i)
    (hX3 : ∀ i, ∫ ω, X i ω ^ 3 ∂P = 0) (hX4v : ∀ i, ∫ ω, X i ω ^ 4 ∂P = 3 * s i ^ 2)
    (k : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range k, G i ω * X i ω) ^ 4) P ∧
    (∫ ω, (∑ i ∈ Finset.range k, G i ω * X i ω) ^ 2 ∂P) ≤
      ∑ i ∈ Finset.range k, s i * c i ^ 2 ∧
    (∫ ω, (∑ i ∈ Finset.range k, G i ω * X i ω) ^ 4 ∂P) ≤
      3 * (∑ i ∈ Finset.range k, s i * c i ^ 2) ^ 2 := by
  have hGm4 : ∀ i, MemLp (G i) 4 P := fun i =>
    MemLp.of_bound (((hG i).mono (hFle i)).aestronglyMeasurable) (c i)
      (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hGb i ω)
  have hGX4 : ∀ i, MemLp (fun ω => G i ω * X i ω) 4 P := fun i => by
    refine (hX4 i).of_le_mul (c := c i) ?_ ?_
    · exact ((hG i).mono (hFle i)).aestronglyMeasurable.mul (hX4 i).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω => ?_
      show ‖G i ω * X i ω‖ ≤ c i * ‖X i ω‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hGb i ω)
        (norm_nonneg _)
  have hS4 : ∀ k, MemLp (fun ω => ∑ i ∈ Finset.range k, G i ω * X i ω) 4 P := fun k =>
    memLp_finsetSum (Finset.range k) (fun i _ => hGX4 i)
  have hSm : ∀ k, StronglyMeasurable[F k] (fun ω => ∑ i ∈ Finset.range k, G i ω * X i ω) := by
    intro k
    induction k with
    | zero =>
        have hz : (fun ω => ∑ i ∈ Finset.range 0, G i ω * X i ω) = fun _ => (0 : ℝ) := by
          funext ω
          simp
        rw [hz]
        exact stronglyMeasurable_const
    | succ k ih =>
        have h1 : StronglyMeasurable[F (k + 1)] (fun ω => ∑ i ∈ Finset.range k, G i ω * X i ω) :=
          ih.mono (hF (Nat.le_succ k))
        have h2 : StronglyMeasurable[F (k + 1)] (fun ω => G k ω * X k ω) :=
          ((hG k).mono (hF (Nat.le_succ k))).mul (hX k)
        have h3 : StronglyMeasurable[F (k + 1)]
            (fun ω => (∑ i ∈ Finset.range k, G i ω * X i ω) + G k ω * X k ω) := h1.add h2
        simpa only [Finset.sum_range_succ] using h3
  have key : ∀ k : ℕ, (∫ ω, (∑ i ∈ Finset.range k, G i ω * X i ω) ^ 2 ∂P) ≤
      ∑ i ∈ Finset.range k, s i * c i ^ 2 ∧
      (∫ ω, (∑ i ∈ Finset.range k, G i ω * X i ω) ^ 4 ∂P) ≤
        3 * (∑ i ∈ Finset.range k, s i * c i ^ 2) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        obtain ⟨ih2, ih4⟩ := ih
        have hstep := step_bounds (P := P) (F k) (fun ω => ∑ i ∈ Finset.range k, G i ω * X i ω)
          (G k) (X k) (c k) (s k) (hs k) (hSm k) (hG k) (hS4 k) (hGm4 k) (hGb k) (hX4 k)
          (hXind k) (hX1 k) (hX2 k) (hX3 k) (hX4v k)
        simp only [Finset.sum_range_succ]
        have hd : 0 ≤ s k * c k ^ 2 := mul_nonneg (hs k) (sq_nonneg _)
        have hmid := mul_le_mul_of_nonneg_left ih2
          (by linarith : (0 : ℝ) ≤ 6 * (s k * c k ^ 2))
        have hpoly : 3 * ((∑ i ∈ Finset.range k, s i * c i ^ 2) + s k * c k ^ 2) ^ 2 =
            3 * (∑ i ∈ Finset.range k, s i * c i ^ 2) ^ 2 +
              6 * (s k * c k ^ 2) * (∑ i ∈ Finset.range k, s i * c i ^ 2) +
              3 * (s k ^ 2 * c k ^ 4) := by ring
        constructor
        · linarith [hstep.1, ih2]
        · linarith [hstep.2, ih4, hmid, hpoly]
  exact ⟨integrable_pow_four_of_memLp_four (hS4 k), (key k).1, (key k).2⟩

end Abstract

private noncomputable def gridT (n i : ℕ) : ℝ≥0 := uniformPartitionTime 1 (n + 1) i

private noncomputable def gridP (β : ℝ) (μ : Paper.ParisiMeasure) (n i : ℕ) : ℝ :=
  scalarReferencePrimitive β μ (gridT n i : ℝ)

private noncomputable def gridG (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n i : ℕ) :
    Paper.BrownianSample → ℝ :=
  fun ω => gridP β μ n i * FRSB.stoppedCurvature β hβ (scalarReference β) (gridT n i) ω

private noncomputable def gridX (β : ℝ) (n i : ℕ) : Paper.BrownianSample → ℝ :=
  fun ω => β * (Paper.canonicalBrownian (gridT n (i + 1)) ω -
    Paper.canonicalBrownian (gridT n i) ω)

private theorem gridT_mono (n : ℕ) : Monotone (gridT n) :=
  monotone_uniformPartitionTime_general 1 (n + 1)

private theorem gridT_real_le (n i : ℕ) : (gridT n i : ℝ) ≤ (gridT n (i + 1) : ℝ) :=
  NNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i))

private theorem gridF_mono (n : ℕ) :
    Monotone (fun i => Paper.canonicalBrownianFiltration (gridT n i)) :=
  fun _ _ hij => Paper.canonicalBrownianFiltration.mono (gridT_mono n hij)

private theorem gridF_le (n : ℕ) (i : ℕ) :
    Paper.canonicalBrownianFiltration (gridT n i) ≤
      (inferInstance : MeasurableSpace Paper.BrownianSample) :=
  Paper.canonicalBrownianFiltration.le (gridT n i)

private theorem brownian_adapted :
    StronglyAdapted Paper.canonicalBrownianFiltration Paper.canonicalBrownian := by
  dsimp [Paper.canonicalBrownianFiltration]
  exact Filtration.stronglyAdapted_natural
    (fun t => (Paper.measurable_canonicalBrownian t).stronglyMeasurable)

private theorem gridG_stronglyMeasurable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (n i : ℕ) :
    StronglyMeasurable[Paper.canonicalBrownianFiltration (gridT n i)] (gridG β hβ μ n i) :=
  stronglyMeasurable_const.mul
    (FRSB.stronglyAdapted_stoppedCurvature β hβ (scalarReference β) (gridT n i))

private theorem gridG_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n i : ℕ)
    (ω : Paper.BrownianSample) : |gridG β hβ μ n i ω| ≤ |gridP β μ n i| := by
  have hc : ‖FRSB.stoppedCurvature β hβ (scalarReference β) (gridT n i) ω‖ ≤ 1 := by
    simp only [FRSB.stoppedCurvature, FRSB.parisiSpatialJet_two]
    exact Paper.norm_parisiHessian_le_one_all β (scalarReference β) _
  have hc' : |FRSB.stoppedCurvature β hβ (scalarReference β) (gridT n i) ω| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using hc
  show |gridP β μ n i * FRSB.stoppedCurvature β hβ (scalarReference β) (gridT n i) ω| ≤
    |gridP β μ n i|
  rw [abs_mul]
  calc |gridP β μ n i| * |FRSB.stoppedCurvature β hβ (scalarReference β) (gridT n i) ω|
      ≤ |gridP β μ n i| * 1 := mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
    _ = |gridP β μ n i| := mul_one _

private theorem gridX_stronglyMeasurable (β : ℝ) (n i : ℕ) :
    StronglyMeasurable[Paper.canonicalBrownianFiltration (gridT n (i + 1))] (gridX β n i) := by
  have h1 : StronglyMeasurable[Paper.canonicalBrownianFiltration (gridT n (i + 1))]
      (Paper.canonicalBrownian (gridT n (i + 1))) :=
    brownian_adapted (gridT n (i + 1))
  have h2 : StronglyMeasurable[Paper.canonicalBrownianFiltration (gridT n (i + 1))]
      (Paper.canonicalBrownian (gridT n i)) :=
    (brownian_adapted (gridT n i)).mono
      (Paper.canonicalBrownianFiltration.mono (gridT_mono n (Nat.le_succ i)))
  exact stronglyMeasurable_const.mul (h1.sub h2)

private theorem gridX_hasLaw (β : ℝ) (n i : ℕ) :
    HasLaw (gridX β n i)
      (gaussianReal 0 (β ^ 2 * ((gridT n (i + 1) : ℝ) - gridT n i)).toNNReal)
      Paper.canonicalBrownianMeasure :=
  FRSB.hasLaw_scaledBrownian_increment β (gridT n i) (gridT n (i + 1))
    (gridT_mono n (Nat.le_succ i))

private theorem gridX_memLp (β : ℝ) (n i : ℕ) :
    MemLp (gridX β n i) 4 Paper.canonicalBrownianMeasure :=
  (gridX_hasLaw β n i).hasGaussianLaw.memLp (by norm_num)

private theorem gridX_mean (β : ℝ) (n i : ℕ) :
    ∫ ω, gridX β n i ω ∂Paper.canonicalBrownianMeasure = 0 := by
  have he := (gridX_hasLaw β n i).integral_comp (f := fun x : ℝ => x) (by fun_prop)
  simpa only [Function.comp_apply, integral_id_gaussianReal] using he

private theorem gridX_sq (β : ℝ) (n i : ℕ) :
    ∫ ω, gridX β n i ω ^ 2 ∂Paper.canonicalBrownianMeasure =
      β ^ 2 * ((gridT n (i + 1) : ℝ) - gridT n i) :=
  FRSB.integral_square_scaledBrownian_increment β (gridT n i) (gridT n (i + 1))
    (gridT_mono n (Nat.le_succ i))

private theorem gridX_cube (β : ℝ) (n i : ℕ) :
    ∫ ω, gridX β n i ω ^ 3 ∂Paper.canonicalBrownianMeasure = 0 :=
  integral_cube_scaledBrownian_increment β (gridT n i) (gridT n (i + 1))
    (gridT_mono n (Nat.le_succ i))

private theorem gridX_fourth (β : ℝ) (n i : ℕ) :
    ∫ ω, gridX β n i ω ^ 4 ∂Paper.canonicalBrownianMeasure =
      3 * (β ^ 2 * ((gridT n (i + 1) : ℝ) - gridT n i)) ^ 2 :=
  FRSB.integral_fourth_scaledBrownian_increment β (gridT n i) (gridT n (i + 1))
    (gridT_mono n (Nat.le_succ i))

private theorem gridX_indep (β : ℝ) (n i : ℕ) (Z : Paper.BrownianSample → ℝ)
    (hZ : StronglyMeasurable[Paper.canonicalBrownianFiltration (gridT n i)] Z) :
    IndepFun (gridX β n i) Z Paper.canonicalBrownianMeasure := by
  have hraw := StochasticCalculus.indep_increment_of_natural_adapted
    (Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal)
    (fun t => (Paper.measurable_canonicalBrownian t).stronglyMeasurable)
    (by rfl) (gridT_mono n (Nat.le_succ i)) hZ.aestronglyMeasurable
  exact hraw.comp (by fun_prop : Measurable (fun x : ℝ => β * x)) measurable_id

private theorem leftSum_eq_grid (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ) :
    scalarReferenceWeightedLeftSum β hβ μ n =
      fun ω => ∑ i ∈ Finset.range (n + 1), gridG β hβ μ n i ω * gridX β n i ω := by
  funext ω
  dsimp only [scalarReferenceWeightedLeftSum]
  rw [uniformAdaptedMartingaleLeftSumProcess_terminal]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gridG, gridX, gridP, gridT, Paper.canonicalDiracShiftMartingale,
    Paper.canonicalBrownian_zero, zero_add, sub_zero]
  ring

private theorem grid_clock (β : ℝ) (μ : Paper.ParisiMeasure) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        β ^ 2 * ((gridT n (i + 1) : ℝ) - gridT n i) * |gridP β μ n i| ^ 2 =
      β ^ 2 * scalarReferenceWeightedClock β μ n := by
  unfold scalarReferenceWeightedClock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gridT, gridP, sq_abs]
  ring

private theorem scalarReferenceWeightedLeftSumFourth_bound (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (n : ℕ) :
    Integrable (fun ω => (scalarReferenceWeightedLeftSum β hβ μ n ω) ^ 4)
        Paper.canonicalBrownianMeasure ∧
      (∫ ω, (scalarReferenceWeightedLeftSum β hβ μ n ω) ^ 4
        ∂Paper.canonicalBrownianMeasure) ≤
        6 * β ^ 4 * scalarReferenceWeightedClock β μ n ^ 2 := by
  have hs : ∀ i, 0 ≤ β ^ 2 * ((gridT n (i + 1) : ℝ) - gridT n i) := fun i =>
    mul_nonneg (sq_nonneg β) (sub_nonneg.mpr (gridT_real_le n i))
  have hmom := left_sum_moments (P := Paper.canonicalBrownianMeasure)
    (fun i => Paper.canonicalBrownianFiltration (gridT n i)) (gridF_mono n) (gridF_le n)
    (gridG β hβ μ n) (gridX β n) (fun i => |gridP β μ n i|)
    (fun i => β ^ 2 * ((gridT n (i + 1) : ℝ) - gridT n i)) hs
    (gridG_stronglyMeasurable β hβ μ n) (gridG_bound β hβ μ n)
    (gridX_stronglyMeasurable β n)
    (fun i Z hZ => gridX_indep β n i Z hZ)
    (gridX_memLp β n) (gridX_mean β n) (gridX_sq β n) (gridX_cube β n) (gridX_fourth β n)
    (n + 1)
  obtain ⟨hint, _, hb⟩ := hmom
  have hfun := leftSum_eq_grid β hβ μ n
  simp only [hfun]
  refine ⟨hint, ?_⟩
  have hb' : (∫ ω, (∑ i ∈ Finset.range (n + 1), gridG β hβ μ n i ω * gridX β n i ω) ^ 4
      ∂Paper.canonicalBrownianMeasure) ≤
      3 * (β ^ 2 * scalarReferenceWeightedClock β μ n) ^ 2 := by
    rw [← grid_clock β μ n]
    exact hb
  have hsq : (β ^ 2 * scalarReferenceWeightedClock β μ n) ^ 2 =
      β ^ 4 * scalarReferenceWeightedClock β μ n ^ 2 := by ring
  have hnn : 0 ≤ β ^ 4 * scalarReferenceWeightedClock β μ n ^ 2 := by positivity
  linarith [hb', hsq, hnn]

public theorem SKUpper.W.K_I_3_2d_cab38d6f4023.main :
    SKUpper.ScalarReferenceWeightedLeftSumFourthStatement := by
  intro β hβ hβ0 μ n
  exact scalarReferenceWeightedLeftSumFourth_bound β hβ0 μ n

end
