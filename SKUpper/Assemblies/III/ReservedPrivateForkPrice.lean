module
public import SKUpper.Assemblies.III.ReservedClassFourV2
public import SKUpper.Assemblies.III.SignedOriginalThermalV4

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

set_option maxHeartbeats 1200000 in
private theorem classFour_selector (strict : Bool) (O Q : TestedOrigin)
    (a b : OverlapPart) (P : ProtectedPart) :
    componentClass strict O Q a b P = some 3 ↔
      strict = true ∧ P = .privateResidual ∧
        ((O = .earlier ∧ Q = .later ∧ a = .thermal ∧ b = .prefix) ∨
          (O = .later ∧ Q = .earlier ∧ a = .prefix ∧ b = .thermal)) := by
  cases strict <;> cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;>
    simp [componentClass]

private theorem withinMoveIntegral_zero (D : Trial) {k : ℕ} (H : HistoryTree k) :
    withinMoveIntegral (D := D) H (fun _ => 0) = 0 := by
  classical
  simp [withinMoveIntegral, rankedSourceEvaluation]

private theorem classFour_valueWith (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (strict : Bool) : componentClassValueWith D q A strict 3 =
    sourcePrefactor D true * A.integral (fun u v =>
      let X := A.summand u v
      let O := X.history.testedOrigin X.first
      let Q := X.history.testedOrigin X.second
      scalarSourceCumulant D X 0 1 *
        ((if strict = true ∧ O = .later ∧ Q = .earlier then
            physicalComponentMoment (D := D) q X .prefix .thermal .privateResidual else 0) +
          (if strict = true ∧ O = .earlier ∧ Q = .later then
            physicalComponentMoment (D := D) q X .thermal .prefix .privateResidual else 0))) := by
  classical
  unfold componentClassValueWith
  congr 2
  funext u v
  simp [classFour_selector]

private theorem classFour_value_zero_of_not_lt (D : Trial) (p q : Level) (h : ¬ q < p) :
    componentClassValue D p q 3 = 0 := by
  classical
  unfold componentClassValue
  split
  · simp [h, classFour_valueWith, ConnectedAppends.integral, withinMoveIntegral_zero]
  · rfl

private theorem classFour_integrand (D : Trial) (z : Level × Level) :
    signedClassIntegrand D 3 z = -componentClassValue D z.1 z.2 3 := by
  have ht := classFour_value_zero_of_not_lt D z.2 z.2 (lt_irrefl _)
  by_cases h : z.1 = z.2
  · simp [signedClassIntegrand, h, ht]
  · have h₁ : (3 : Fin 13) ≠ 11 := by decide
    have h₂ : (3 : Fin 13) ≠ 12 := by decide
    simp [signedClassIntegrand, h, h₁, h₂, ht]

private theorem orderedOverflow_nonneg (D : Trial) (π : Measure (Level × Level)) (a : ℝ) :
    0 ≤ orderedOverflow D π a := by
  unfold orderedOverflow
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

private theorem signedMesh_nonneg (D : Trial) : 0 ≤ signedMesh D := by
  unfold signedMesh endpointWidth
  positivity

private theorem signedMass_pos (D : Trial) (hρ : 0 < D.ρ) : 0 < signedMass D := by
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hβ := D.positiveBeta
  unfold signedMass clockMass fieldSpeed
  positivity

private theorem classFour_integrable {D : Trial} {π : Measure (Level × Level)}
    (h : Marked.PairedExteriorDomainV2 D π (fun z => componentClassValue D z.1 z.2 3)
      (fun z => componentClassValue D z.2 z.2 3)) :
    Integrable (fun z => responseWeight D z * signedClassIntegrand D 3 z) π := by
  refine h.2.2.1.neg.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [responseWeight, classFour_integrand]

private theorem abs_integral_le_withDensity_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} {f d g : Ω → ℝ} (hf : Integrable f π)
    (hg : AEMeasurable g π) (hgn : ∀ z, 0 ≤ g z)
    (hgi : Integrable g (π.withDensity fun z => ENNReal.ofReal (d z)))
    (hbound : ∀ᵐ z ∂π, |f z| ≤ d z * g z) :
    |∫ z, f z ∂π| ≤ ∫ z, g z ∂(π.withDensity fun z => ENNReal.ofReal (d z)) := by
  let b := fun z => ENNReal.ofReal (|f z| / g z)
  have hb : AEMeasurable b π := (hf.abs.aemeasurable.div hg).ennreal_ofReal
  have hbd : b ≤ᵐ[π] fun z => ENNReal.ofReal (d z) := by
    filter_upwards [hbound] with z hz
    by_cases hgz : g z = 0
    · simp [b, hgz]
    · exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (lt_of_le_of_ne (hgn z) (Ne.symm hgz))).2 hz)
  have hproduct : (fun z => ENNReal.ofReal |f z|) =ᵐ[π]
      b * (fun z => ENNReal.ofReal (g z)) := by
    filter_upwards [hbound] with z hz
    by_cases hgz : g z = 0
    · have hfz : |f z| = 0 := by simpa [hgz] using hz
      simp [b, hgz, hfz]
    · simp [b, ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) (hgn z)), hgz]
  have hfinite : (∫⁻ z, ENNReal.ofReal (g z) ∂(π.withDensity fun z => ENNReal.ofReal (d z)))
      ≠ ⊤ := by
    simpa only [hasFiniteIntegral_iff_norm, Real.norm_of_nonneg (hgn _), lt_top_iff_ne_top]
      using hgi.hasFiniteIntegral
  calc
    |∫ z, f z ∂π| ≤ ∫ z, |f z| ∂π := abs_integral_le_integral_abs
    _ = (∫⁻ z, ENNReal.ofReal |f z| ∂π).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        hf.abs.aestronglyMeasurable
    _ = (∫⁻ z, ENNReal.ofReal (g z) ∂π.withDensity b).toReal := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hb hg.ennreal_ofReal, lintegral_congr_ae hproduct]
    _ ≤ (∫⁻ z, ENNReal.ofReal (g z) ∂(π.withDensity fun z => ENNReal.ofReal (d z))).toReal :=
      ENNReal.toReal_mono hfinite (lintegral_mono' (withDensity_mono hbd) le_rfl)
    _ = _ := (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgn)
      hgi.aestronglyMeasurable).symm

def reservedOverflowAt (D : Trial) (a : ℝ) (z : Level × Level) : ℝ :=
  ∫ y, (max 0 (|centeredSelf D z.1 y| - 2 * |centeredSelf D z.2 y| - a)) ^ 2 ∂physicalLaw D

private theorem centeredSelf_joint_measurable (D : Trial) :
    Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) := by
  have hcenterAtLevel : Measurable (fun z : Level × Sample D =>
      selfOverlap D z.1 z.2 - (z.1 : ℝ)) :=
    QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap
      (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun z : Level × Sample D => (z.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hself : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) := by
    simpa only [sub_add_cancel] using hcenterAtLevel.fun_add hq
  have hmean : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D)).measurable
  exact hself.sub (hmean.comp measurable_fst)

private theorem centeredSelf_abs_le_one (D : Trial) (q : Level) (y : Sample D) :
    |centeredSelf D q y| ≤ 1 := by
  have hs : 0 ≤ selfOverlap D q y ∧ selfOverlap D q y ≤ 1 :=
    QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize
      D.profile.val D.β (oldTime D) (oldTimeBound D) q y
  have hm : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  change |selfOverlap D q y - expectedSelfOverlap D q| ≤ 1
  exact abs_le.mpr ⟨by linarith [hs.1, hm.2], by linarith [hs.2, hm.1]⟩

private theorem measurable_comp_with_snd {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × γ → ℝ} {p : β → α} (hf : Measurable f) (hp : Measurable p) :
    Measurable (fun z : β × γ => f (p z.1, z.2)) := by
  have hpair : Measurable (fun z : β × γ => (p z.1, z.2)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  change Measurable (f ∘ fun z : β × γ => (p z.1, z.2))
  exact hf.comp hpair

private theorem overflowAt_measurable (D : Trial) (a : ℝ) : Measurable (reservedOverflowAt D a) := by
  let : IsProbabilityMeasure (physicalLaw D) := QuantitativePaper.vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hl := measurable_comp_with_snd (γ := Sample D) (centeredSelf_joint_measurable D)
    (show Measurable (Prod.fst : Level × Level → Level) from measurable_fst)
  have hr := measurable_comp_with_snd (γ := Sample D) (centeredSelf_joint_measurable D)
    (show Measurable (Prod.snd : Level × Level → Level) from measurable_snd)
  have hf : Measurable (fun z : (Level × Level) × Sample D =>
      (max 0 (|centeredSelf D z.1.1 z.2| - 2 * |centeredSelf D z.1.2 z.2| - a)) ^ 2) :=
    (measurable_const.max ((hl.abs.sub (hr.abs.const_mul 2)).sub_const a)).pow_const 2
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := physicalLaw D)).measurable

private theorem overflowAt_norm_le_one (D : Trial) {a : ℝ} (ha : 0 ≤ a) (z : Level × Level) :
    ‖reservedOverflowAt D a z‖ ≤ 1 := by
  let : IsProbabilityMeasure (physicalLaw D) := QuantitativePaper.vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let u := fun y => max 0 (|centeredSelf D z.1 y| - 2 * |centeredSelf D z.2 y| - a)
  have h (y : Sample D) : ‖u y ^ 2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_one₀ (le_max_left 0 _)
    apply max_le zero_le_one
    linarith only [ha, centeredSelf_abs_le_one D z.1 y, abs_nonneg (centeredSelf D z.2 y)]
  have hi := norm_integral_le_of_norm_le_const (μ := physicalLaw D) (C := 1)
    (Filter.Eventually.of_forall h)
  simpa only [reservedOverflowAt, u, probReal_univ, mul_one] using hi

private theorem overflowAt_integrable (D : Trial) (π : Measure (Level × Level))
    [IsFiniteMeasure π] {a : ℝ} (ha : 0 ≤ a) : Integrable (reservedOverflowAt D a) π :=
  Integrable.of_bound (overflowAt_measurable D a).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (overflowAt_norm_le_one D ha))

private theorem integrate_sqrt_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : ∀ z, 0 ≤ f z) (hgn : ∀ z, 0 ≤ g z) :
    Integrable (fun z => Real.sqrt (f z) * Real.sqrt (g z)) μ ∧
    (∫ z, Real.sqrt (f z) * Real.sqrt (g z) ∂μ) ≤
      Real.sqrt (∫ z, f z ∂μ) * Real.sqrt (∫ z, g z ∂μ) := by
  have hlp {u : Ω → ℝ} (hi : Integrable u μ) (hn : ∀ z, 0 ≤ u z) :
      MemLp (fun z => Real.sqrt (u z)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hi.aemeasurable.sqrt.aestronglyMeasurable)).2
    simpa only [Real.sq_sqrt (hn _)] using hi
  have hf₂ := hlp hf hfn
  have hg₂ := hlp hg hgn
  refine ⟨hf₂.integrable_mul hg₂, ?_⟩
  have hconj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg (f z))
    (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg (g z)) (by simpa using hf₂)
    (by simpa using hg₂)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
  simp only [Real.rpow_natCast, Real.sq_sqrt (hfn _), Real.sq_sqrt (hgn _)] at h
  simpa only [Nat.cast_ofNat, Real.sqrt_eq_rpow] using h

private theorem reservedClassFour_cone_of_pointwise {D : Trial} {K : Constants D.β}
    {tag : TrialClass} {i : ℕ} {π : Measure (Level × Level)} {C G B a : ℝ}
    {thermal : Level → ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hd : ReservedExteriorDomainV2 D K tag i π C G) (ha : signedMesh D ≤ a)
    (hthermal : Measurable thermal) (hthermal_nonneg : ∀ q, 0 ≤ thermal q)
    (hthermal_int : Integrable thermal ((freeMeasure D).restrict (cdfBand D i)))
    (hthermal_bound : (∫ q in cdfBand D i, thermal q ∂freeMeasure D) ≤
      B / (signedMass D * signedBand D i))
    (hpoint : ∀ᵐ z ∂π, |responseWeight D z * signedClassIntegrand D 3 z| ≤
      (|responseWeight D z| * classFourUnsignedMass D z.1 z.2) *
        (9 * a * thermal z.2 + 2 * signedMesh D * Real.sqrt (thermal z.2) *
          Real.sqrt (reservedOverflowAt D a z))) :
    |signedClassIntegral D 3 π| ≤ (9 * C * B) * reservedCone D i π a := by
  rcases hd with ⟨_, hρ, hv, _, _, _, hpa, hμ_le, _, hμ_snd⟩
  let v := signedBand D i
  let M := signedMass D
  let T := signedMesh D
  let μ := classFourVariation D i π
  let ν := (freeMeasure D).restrict (cdfBand D i)
  let X := fun z : Level × Level => thermal z.2
  let Y := reservedOverflowAt D a
  let J := orderedOverflow D π a
  have hM : 0 < M := signedMass_pos D hρ
  have hT : 0 ≤ T := signedMesh_nonneg D
  have ha₀ : 0 ≤ a := hT.trans ha
  have hJ : 0 ≤ J := orderedOverflow_nonneg D π a
  have hX : ∀ z, 0 ≤ X z := fun z => hthermal_nonneg z.2
  have hY : ∀ z, 0 ≤ Y z := fun _ => integral_nonneg fun _ => sq_nonneg _
  have hpaired := hpa 3 (by simp)
  let : IsFiniteMeasure π := hpaired.1
  have hoverflow_int := overflowAt_integrable D π ha₀
  have hscaled {Ω : Type} [MeasurableSpace Ω] {η : Measure Ω} {f : Ω → ℝ}
      (h : Integrable f η) : Integrable f (ENNReal.ofReal C • η) :=
    (integrable_smul_measure (by simpa using hC) ENNReal.ofReal_ne_top).mpr h
  have hsnd_int := (hscaled hthermal_int).mono_measure hμ_snd
  have hXi : Integrable X μ := hsnd_int.comp_measurable measurable_snd
  have hYi : Integrable Y μ := (hscaled hoverflow_int).mono_measure hμ_le
  have hXI : (∫ z, X z ∂μ) ≤ C * (B / (M * v)) := by
    calc
      (∫ z, X z ∂μ) = ∫ q, thermal q ∂μ.map Prod.snd :=
        (integral_map measurable_snd.aemeasurable hthermal.aestronglyMeasurable).symm
      _ ≤ ∫ q, thermal q ∂(ENNReal.ofReal C • ν) :=
        integral_mono_measure hμ_snd (Filter.Eventually.of_forall hthermal_nonneg)
          (hscaled hthermal_int)
      _ = C * (∫ q, thermal q ∂ν) := by simp [integral_smul_measure, ENNReal.toReal_ofReal hC.le]
      _ ≤ C * (B / (M * v)) := mul_le_mul_of_nonneg_left hthermal_bound hC.le
  have hYI : (∫ z, Y z ∂μ) ≤ C * J := by
    calc
      (∫ z, Y z ∂μ) ≤ ∫ z, Y z ∂(ENNReal.ofReal C • π) :=
        integral_mono_measure hμ_le (Filter.Eventually.of_forall hY) (hscaled hoverflow_int)
      _ = C * J := by simp [integral_smul_measure, ENNReal.toReal_ofReal hC.le, J,
        Y, reservedOverflowAt, orderedOverflow]
  obtain ⟨hprod_int, hprod⟩ := integrate_sqrt_product hXi hYi hX hY
  let f := fun z => responseWeight D z * signedClassIntegrand D 3 z
  let d := fun z : Level × Level => |responseWeight D z| * classFourUnsignedMass D z.1 z.2 / v
  let g := fun z => v * (9 * a * X z + 2 * T * (Real.sqrt (X z) * Real.sqrt (Y z)))
  have hF : Integrable f π := classFour_integrable hpaired
  have hGi : Integrable g μ := ((hXi.const_mul _).add (hprod_int.const_mul _)).const_mul _
  have hG : AEMeasurable g π :=
    aemeasurable_const.mul ((aemeasurable_const.mul (hthermal.comp measurable_snd).aemeasurable).add
      (aemeasurable_const.mul ((hthermal.comp measurable_snd).aemeasurable.sqrt.mul
        hoverflow_int.aemeasurable.sqrt)))
  have hgn : ∀ z, 0 ≤ g z := fun z => mul_nonneg hv.le (add_nonneg
    (mul_nonneg (by positivity) (hX z)) (mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  have hfg : ∀ᵐ z ∂π, |f z| ≤ d z * g z := by
    filter_upwards [hpoint] with z hz
    dsimp [d, g]
    rw [← mul_assoc, div_mul_cancel₀ _ hv.ne']
    simpa only [f, X, Y, T, mul_assoc] using hz
  have hAbs : |signedClassIntegral D 3 π| ≤ ∫ z, g z ∂μ :=
    abs_integral_le_withDensity_of_ae hF hG hgn hGi hfg
  have hroot : v * (Real.sqrt (C * (B / (M * v))) * Real.sqrt (C * J)) =
      C * Real.sqrt B * Real.sqrt (v * J / M) := by
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    have hdiv : 0 ≤ B / (M * v) := by positivity
    have hs : v ^ 2 * ((B / (M * v)) * J) = B * (v * J / M) := by
      field_simp [hM.ne', hv.ne']
    calc
      _ = (Real.sqrt C * Real.sqrt C) * (v * Real.sqrt ((B / (M * v)) * J)) := by
        rw [Real.sqrt_mul hC.le, Real.sqrt_mul hC.le, Real.sqrt_mul hdiv]
        ring
      _ = C * (v * Real.sqrt ((B / (M * v)) * J)) := by rw [Real.mul_self_sqrt hC.le]
      _ = C * Real.sqrt (v ^ 2 * ((B / (M * v)) * J)) := by
        rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
      _ = C * Real.sqrt B * Real.sqrt (v * J / M) := by
        rw [hs, Real.sqrt_mul hB₀, mul_assoc]
  have hcap : v * (9 * a * (C * (B / (M * v)))) = 9 * C * B * (a / M) := by
    have hcancel : v * (B / (M * v)) = B / M := by
      apply (eq_div_iff hM.ne').2
      calc
        (v * (B / (M * v))) * M = (B / (M * v)) * (M * v) := by ring
        _ = B := div_mul_cancel₀ _ (mul_ne_zero hM.ne' hv.ne')
    calc
      _ = 9 * a * C * (v * (B / (M * v))) := by ring
      _ = _ := by rw [hcancel]; ring
  calc
    |signedClassIntegral D 3 π| ≤ ∫ z, g z ∂μ := hAbs
    _ = v * (9 * a * (∫ z, X z ∂μ) + 2 * T *
        (∫ z, Real.sqrt (X z) * Real.sqrt (Y z) ∂μ)) := by
      rw [show g = fun z => v * (9 * a * X z + 2 * T * (Real.sqrt (X z) * Real.sqrt (Y z))) from rfl,
        integral_const_mul, integral_add (hXi.const_mul _) (hprod_int.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ v * (9 * a * (C * (B / (M * v))) + 2 * T *
        (Real.sqrt (C * (B / (M * v))) * Real.sqrt (C * J))) := by
      gcongr
      exact hprod.trans (mul_le_mul (Real.sqrt_le_sqrt hXI) (Real.sqrt_le_sqrt hYI)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 9 * C * B * (a / M) + 2 * T * (C * Real.sqrt B * Real.sqrt (v * J / M)) := by
      rw [mul_add, hcap, show v * (2 * T *
        (Real.sqrt (C * (B / (M * v))) * Real.sqrt (C * J))) = 2 * T *
          (v * (Real.sqrt (C * (B / (M * v))) * Real.sqrt (C * J))) by ring, hroot]
    _ ≤ (9 * C * B) * reservedCone D i π a := by
      have hs : Real.sqrt B ≤ B := Real.sqrt_le_self_iff.mpr (Or.inr hB)
      have hmul := mul_le_mul_of_nonneg_right hs
        (show 0 ≤ T * C * Real.sqrt (v * J / M) by positivity)
      have hn : 0 ≤ B * (T * C * Real.sqrt (v * J / M)) := by positivity
      change _ ≤ (9 * C * B) * (a / M + T * Real.sqrt (v * J / M))
      nlinarith only [hmul, hn]

def ReservedPrivateForkNativePayoffStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
    (π : Measure (Level × Level)) (a C G : ℝ),
    ReservedExteriorDomainV2 D K tag i π C G → signedMesh D ≤ a →
    ∀ᵐ z ∂π, |componentClassValue D z.1 z.2 3| ≤
      classFourUnsignedMass D z.1 z.2 *
        (9 * a * thermalMoment D z.2 + 2 * signedMesh D *
          Real.sqrt (thermalMoment D z.2) * Real.sqrt (reservedOverflowAt D a z))

theorem reservedClassFourV2_of_nativePayoff
    (native : ReservedPrivateForkNativePayoffStatement)
    (thermal : BandThermalTraceStatement) (slope : PenalizedSlopeStatement) :
    ReservedGroupsClassFourPrivateForkV2Statement := by
  intro β C G P hβ hC hG hP
  obtain ⟨B, hB, hthermal⟩ := thermal.2 β (by linarith)
  let B₀ := max 1 B
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  have hB₀p : 0 < B₀ := zero_lt_one.trans_le hB₀
  refine ⟨9 * C * B₀, B, by positivity, hB.le, ?_⟩
  intro D K tag i π a hD hd ha
  have hSection := hd.1
  have hTrial := momentTrial_of_sourceDomain slope ⟨hSection.1, hSection.2.1, hSection⟩
  have hv := hd.2.2.1
  have hM := signedMass_pos D hd.2.1
  have hLog : 1 ≤ logSize D.N := by
    unfold logSize
    have hN : 0 ≤ (D.N : ℝ) := Nat.cast_nonneg _
    linarith [Real.log_nonneg (show 1 ≤ 2 + (D.N : ℝ) by linarith)]
  have hBall := one_le_mul_of_one_le_of_one_le hB₀ (Real.one_le_rpow hLog hB.le)
  have hCompare : cdfBand D i ⊆ {q : Level | signedBand D i ≤ cdf D q} :=
    fun _ hq => hq.2.1
  have hBudget : (∫ q in cdfBand D i, thermalMoment D q ∂freeMeasure D) ≤
      (B₀ * logSize D.N ^ B) / (signedMass D * signedBand D i) := calc
    _ ≤ ∫ q in {q : Level | signedBand D i ≤ cdf D q}, thermalMoment D q ∂freeMeasure D :=
      setIntegral_mono_set (thermalMoment_integrable D hd.2.1).restrict
        (.of_forall (thermalMoment_nonneg D)) (.of_forall hCompare)
    _ ≤ B * logSize D.N ^ B / (signedMass D * signedBand D i) :=
      (hthermal D hD hTrial).2 _ hv
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (mul_nonneg hM.le hv.le)
  have hPoint : ∀ᵐ z ∂π, |responseWeight D z * signedClassIntegrand D 3 z| ≤
      (|responseWeight D z| * classFourUnsignedMass D z.1 z.2) *
        (9 * a * thermalMoment D z.2 + 2 * signedMesh D * Real.sqrt (thermalMoment D z.2) *
          Real.sqrt (reservedOverflowAt D a z)) := by
    filter_upwards [native D K tag i π a C G hd ha] with z hz
    simpa only [abs_mul, classFour_integrand, abs_neg, mul_assoc] using
      mul_le_mul_of_nonneg_left hz (abs_nonneg (responseWeight D z))
  have hCone := reservedClassFour_cone_of_pointwise hC hBall hd ha
    (thermalMoment_measurable D hd.2.1) (thermalMoment_nonneg D)
    (thermalMoment_integrable D hd.2.1).restrict hBudget hPoint
  have hPrice : 9 * C * (B₀ * logSize D.N ^ B) = (9 * C * B₀) * logSize D.N ^ B := by ring
  rw [hPrice] at hCone
  exact hCone.trans (le_add_of_nonneg_right (by unfold signedPrecisionError; positivity))

theorem reservedClassFour_of_nativePayoff (native : ReservedPrivateForkNativePayoffStatement)
    (thermal : BandThermalTraceStatement) (slope : PenalizedSlopeStatement) :
    ReservedGroupsClassFourPrivateForkStatement :=
  reservedClassFour_of_v2 (reservedClassFourV2_of_nativePayoff native thermal slope)

end SKUpper
