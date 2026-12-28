module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.V.OrderedWindowIdentityParts

open MeasureTheory Set
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

namespace SKUpperAux

abbrev Ωd (D : SKUpper.Trial) := NullMeasurableSpace (SKUpper.Sample D) (SKUpper.physicalLaw D)

theorem measurable_completion_id {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) :
    @Measurable (NullMeasurableSpace Ω P) Ω inferInstance m (fun z => z) :=
  fun s hs => MeasurableSet.nullMeasurableSet (μ := P) hs

theorem ae_completion_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : Ω → Prop) :
    (∀ᵐ z : NullMeasurableSpace Ω P ∂P.completion, p z) ↔ ∀ᵐ z ∂P, p z := Iff.rfl

theorem norm_sq_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (hy : ∀ i, |y i| ≤ 1) :
    ‖y‖ ^ 2 ≤ n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hy i)
    _ = n := by simp

theorem abs_score_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ)
    (hy : ∀ i, |y i| ≤ 1) (hw : ∀ i, |w i| ≤ 1) :
    |(∑ i, y i * w i - ‖y‖ ^ 2 / 2) / n| ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : |∑ i, y i * w i| ≤ n := by
    calc |∑ i, y i * w i| ≤ ∑ i, |y i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_one₀ (hy i) (abs_nonneg _) (hw i)
      _ = n := by simp
  have h2 := norm_sq_le y hy
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2, sq_nonneg ‖y‖]

theorem self_le_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (hy : ∀ i, |y i| ≤ 1) :
    |‖y‖ ^ 2 / n| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  exact div_le_one_of_le₀ (norm_sq_le y hy) (Nat.cast_nonneg _)

theorem integrable_of_abs_le {α : Type*} {mα : MeasurableSpace α} (ν : Measure α)
    [IsFiniteMeasure ν] (g : α → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ p, |g p| ≤ C) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC p)

theorem setIntegral_affine_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ) (a b : ℝ)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ z in s, (a * f z + b) ∂μ = ∫ z in s, (a * μ[f | m] z + b) ∂μ := by
  rw [integral_add ((hf.restrict (s := s)).const_mul a) (integrable_const b),
    integral_add (((integrable_condExp (m := m) (μ := μ) (f := f)).restrict (s := s)).const_mul a)
      (integrable_const b),
    integral_const_mul, integral_const_mul, setIntegral_condExp hm hf hs]

theorem condExp_score {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (Y Z : Ω → EuclideanSpace ℝ (Fin n)) (σ : Fin n → Ω → ℝ)
    (hY : StronglyMeasurable[m] Y) (hYb : ∀ z i, |Y z i| ≤ 1)
    (hσ : ∀ i, Measurable (σ i)) (hσb : ∀ z i, |σ i z| ≤ 1)
    (hproj : ∀ i, μ[σ i | m] =ᵐ[μ] fun z => Z z i) :
    μ[fun z => (∑ i, Y z i * σ i z - ‖Y z‖ ^ 2 / 2) / n | m] =ᵐ[μ]
      fun z => (∑ i, Y z i * Z z i - ‖Y z‖ ^ 2 / 2) / n := by
  have hYi : ∀ i, StronglyMeasurable[m] (fun z => Y z i) := by
    intro i
    letI := m
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp
      hY.measurable).stronglyMeasurable
  have hYim : ∀ i, Measurable (fun z => Y z i) := fun i => ((hYi i).mono hm).measurable
  have hYsm : StronglyMeasurable[m] (fun z => ‖Y z‖ ^ 2 / 2) := by
    letI := m
    exact ((hY.measurable.norm.pow_const 2).div_const 2).stronglyMeasurable
  have hσi : ∀ i, Integrable (σ i) μ := fun i =>
    integrable_of_abs_le μ _ (hσ i) 1 (fun z => hσb z i)
  have hpi : ∀ i, Integrable (fun z => Y z i * σ i z) μ := fun i =>
    integrable_of_abs_le μ _ ((hYim i).mul (hσ i)) 1 (fun z => by
      rw [abs_mul]; exact mul_le_one₀ (hYb z i) (abs_nonneg _) (hσb z i))
  have hA : Integrable (fun z => ∑ i, Y z i * σ i z) μ :=
    integrable_finsetSum _ fun i _ => hpi i
  have hB : Integrable (fun z => ‖Y z‖ ^ 2 / 2) μ :=
    integrable_of_abs_le μ _ (hYsm.mono hm).measurable n (fun z => by
      rw [abs_of_nonneg (by positivity)]
      linarith [norm_sq_le (Y z) (hYb z), sq_nonneg ‖Y z‖])
  have hprod : ∀ i, μ[fun z => Y z i * σ i z | m] =ᵐ[μ] fun z => Y z i * Z z i := by
    intro i
    have h1 : μ[fun z => Y z i * σ i z | m] =ᵐ[μ] fun z => Y z i * μ[σ i | m] z :=
      condExp_mul_of_stronglyMeasurable_left (hYi i) (hpi i) (hσi i)
    filter_upwards [h1, hproj i] with z h1 h2
    rw [h1, h2]
  have hsum : μ[fun z => ∑ i, Y z i * σ i z | m] =ᵐ[μ] fun z => ∑ i, Y z i * Z z i := by
    have h := condExp_finsetSum (μ := μ) (s := Finset.univ)
      (f := fun i z => Y z i * σ i z) (fun i _ => hpi i) m
    have heq : (∑ i ∈ Finset.univ, fun z => Y z i * σ i z) =
        fun z => ∑ i, Y z i * σ i z := by
      ext z; simp [Finset.sum_apply]
    rw [heq] at h
    filter_upwards [h, ae_all_iff.2 hprod] with z hz hz'
    rw [hz, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hz' i
  have hBce : μ[fun z => ‖Y z‖ ^ 2 / 2 | m] = fun z => ‖Y z‖ ^ 2 / 2 :=
    condExp_of_stronglyMeasurable hm hYsm hB
  have hfeq : (fun z => (∑ i, Y z i * σ i z - ‖Y z‖ ^ 2 / 2) / n) =
      (n : ℝ)⁻¹ • ((fun z => ∑ i, Y z i * σ i z) - fun z => ‖Y z‖ ^ 2 / 2) := by
    ext z; simp [div_eq_inv_mul]
  rw [hfeq]
  filter_upwards [condExp_smul (μ := μ) (n : ℝ)⁻¹
      ((fun z => ∑ i, Y z i * σ i z) - fun z => ‖Y z‖ ^ 2 / 2) m,
    condExp_sub hA hB m, hsum] with z h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, hBce, smul_eq_mul, div_eq_inv_mul]

theorem setIntegral_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (Y Z : Ω → EuclideanSpace ℝ (Fin n)) (hY : StronglyMeasurable[m] Y) (hZ : Measurable Z)
    (hYb : ∀ z i, |Y z i| ≤ 1) (hZb : ∀ z i, |Z z i| ≤ 1)
    (hproj : ∀ i, μ[fun z => Z z i | m] =ᵐ[μ] fun z => Y z i)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ z in s, ‖Y z‖ ^ 2 / n ∂μ ≤ ∫ z in s, ‖Z z‖ ^ 2 / n ∂μ := by
  have hZi : ∀ i, Measurable (fun z => Z z i) := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp hZ
  have hce := condExp_score hm μ Y Y (fun i z => Z z i) hY hYb hZi (fun z i => hZb z i) hproj
  have hYm : Measurable Y := (hY.mono hm).measurable
  have hgi : Integrable (fun z => (∑ i, Y z i * Z z i - ‖Y z‖ ^ 2 / 2) / n) μ :=
    integrable_of_abs_le μ _
      (((Finset.measurable_sum _ fun i _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp hYm).mul
          (hZi i)).sub ((hYm.norm.pow_const 2).div_const 2)).div_const _) 2
      (fun z => abs_score_le (Y z) (fun i => Z z i) (hYb z) (hZb z))
  have h1 : ∫ z in s, ‖Y z‖ ^ 2 / n ∂μ =
      ∫ z in s, (2 * μ[fun z => (∑ i, Y z i * Z z i - ‖Y z‖ ^ 2 / 2) / n | m] z + 0) ∂μ := by
    apply setIntegral_congr_ae (hm s hs)
    filter_upwards [hce] with z hz _
    rw [hz, EuclideanSpace.real_norm_sq_eq]
    simp only [← pow_two]
    ring
  rw [h1, ← setIntegral_affine_condExp hm μ _ hgi 2 0 hs]
  refine setIntegral_mono_on (hgi.integrableOn.const_mul 2 |>.add (integrable_const 0))
    (integrable_of_abs_le μ _ ((hZ.norm.pow_const 2).div_const _) 1
      (fun z => self_le_one (Z z) (hZb z))).integrableOn (hm s hs) (fun z _ => ?_)
  have key : 2 * ∑ i, Y z i * Z z i - ‖Y z‖ ^ 2 ≤ ‖Z z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h0 : 0 ≤ ∑ i, (Z z i - Y z i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : ∑ i, (Z z i - Y z i) ^ 2 =
        ∑ i, Z z i ^ 2 - 2 * ∑ i, Y z i * Z z i + ∑ i, Y z i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [show 2 * ((∑ i, Y z i * Z z i - ‖Y z‖ ^ 2 / 2) / (n : ℝ)) + 0 =
      (2 * ∑ i, Y z i * Z z i - ‖Y z‖ ^ 2) / n by ring]
  gcongr

end SKUpperAux

public theorem SKUpper.orderedFlankConditionalSelfOverlap_of_spinMomentsBrackets
    (h : SpinMomentsBracketsStatement) (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {l r : Level} (hlr : l ≤ r) {s : Set (Sample D)}
    (hs : MeasurableSet[augmentedPast (physicalLaw D) (observedPast D) l] s) :
    let μ : Measure (NullMeasurableSpace (Sample D) (physicalLaw D)) := (physicalLaw D).completion
    ∫ z in s, selfOverlap D l z ∂μ ≤ ∫ z in s, selfOverlap D r z ∂μ := by
  obtain ⟨F, hF, -, -, -, hMart, -, -⟩ := h.2.2.2 D hN hρ
  have hMoments := (h.1 D hN hρ).2
  haveI hP : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let μ : Measure (SKUpperAux.Ωd D) := (physicalLaw D).completion
  haveI : IsProbabilityMeasure μ :=
    ⟨(Measure.completion_apply (physicalLaw D) Set.univ).trans measure_univ⟩
  have hPP : ∀ (q : Level) (f : Sample D → ℝ), physicalProjection D q f = μ[f | F q] := by
    intro q f; rw [hF q]; rfl
  have hXm : ∀ q r : Level, q ≤ r →
      StronglyMeasurable[F r] (fun z : SKUpperAux.Ωd D => spinMean D q z.1) :=
    fun q r hqr => (hMart.stronglyAdapted q).mono (F.mono hqr)
  have hXb : ∀ (q : Level) (z : SKUpperAux.Ωd D) (i : Fin D.N), |spinMean D q z.1 i| ≤ 1 :=
    fun q z i => QuantitativePaper.vectorMeasureSpinMean_component_bound _ _ _ _ q z.1 i
  have hσproj : ∀ (q : Level) (i : Fin D.N),
      μ[(fun z : SKUpperAux.Ωd D => Paper.spinSign (z.2 i)) | F q] =ᵐ[μ]
        fun z => spinMean D q z.1 i := by
    intro q i
    have hp : physicalProjection D q (fun z : Sample D => Paper.spinSign (z.2 i)) =ᵐ[physicalLaw D]
        fun z => spinMean D q z.1 i := (hMoments q i i).2.2.1
    rw [hPP] at hp
    exact (SKUpperAux.ae_completion_iff (physicalLaw D) _).2 hp
  have hXproj : ∀ l' r : Level, l' ≤ r → ∀ i : Fin D.N,
      μ[(fun z : SKUpperAux.Ωd D => spinMean D r z.1 i) | F l'] =ᵐ[μ]
        fun z => spinMean D l' z.1 i := by
    intro l' r hlr i
    have h1 : μ[(fun z : SKUpperAux.Ωd D => spinMean D r z.1 i) | F l'] =ᵐ[μ]
        μ[μ[(fun z : SKUpperAux.Ωd D => Paper.spinSign (z.2 i)) | F r] | F l'] :=
      condExp_congr_ae (hσproj r i).symm
    exact h1.trans ((condExp_condExp_of_le (F.mono hlr) (F.le r)).trans (hσproj l' i))
  have hSub : ∀ l' r : Level, l' ≤ r → ∀ s : Set (SKUpperAux.Ωd D), MeasurableSet[F l'] s →
      ∫ z in s, selfOverlap D l' z ∂μ ≤ ∫ z in s, selfOverlap D r z ∂μ := by
    intro l' r hlr s hs
    exact SKUpperAux.setIntegral_sq_le (F.le l') μ (fun z : SKUpperAux.Ωd D => spinMean D l' z.1)
      (fun z => spinMean D r z.1) (hXm l' l' le_rfl)
      ((hXm r r le_rfl).measurable.mono (F.le r) le_rfl)
      (fun z i => hXb l' z i) (fun z i => hXb r z i) (hXproj l' r hlr) hs
  exact hSub l r hlr s ((hF l).symm ▸ hs)

public theorem SKUpper.orderedFlankScoreProjection_of_spinMomentsBrackets
    (h : SpinMomentsBracketsStatement) (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q r : Level) (hqr : q ≤ r) :
    physicalProjection D r (spinScore D q) =ᵐ[physicalLaw D]
      fun z => (∑ i, spinMean D q z.1 i * spinMean D r z.1 i -
        ‖spinMean D q z.1‖ ^ 2 / 2) / D.N := by
  obtain ⟨F, hF, -, -, -, hMart, -, -⟩ := h.2.2.2 D hN hρ
  have hMoments := (h.1 D hN hρ).2
  haveI hP : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let μ : Measure (SKUpperAux.Ωd D) := (physicalLaw D).completion
  haveI : IsProbabilityMeasure μ :=
    ⟨(Measure.completion_apply (physicalLaw D) Set.univ).trans measure_univ⟩
  have hPP : ∀ (q : Level) (f : Sample D → ℝ), physicalProjection D q f = μ[f | F q] := by
    intro q f; rw [hF q]; rfl
  have hid := SKUpperAux.measurable_completion_id (physicalLaw D)
  have hXm : ∀ q r : Level, q ≤ r →
      StronglyMeasurable[F r] (fun z : SKUpperAux.Ωd D => spinMean D q z.1) :=
    fun q r hqr => (hMart.stronglyAdapted q).mono (F.mono hqr)
  have hXb : ∀ (q : Level) (z : SKUpperAux.Ωd D) (i : Fin D.N), |spinMean D q z.1 i| ≤ 1 :=
    fun q z i => QuantitativePaper.vectorMeasureSpinMean_component_bound _ _ _ _ q z.1 i
  have hσm : ∀ i : Fin D.N, Measurable (fun z : SKUpperAux.Ωd D => Paper.spinSign (z.2 i)) :=
    fun i => (measurable_of_finite
      (fun σ : QuantitativePaper.Configuration D.N => Paper.spinSign (σ i))).comp
        (measurable_snd.comp hid)
  have hσproj : ∀ (q : Level) (i : Fin D.N),
      μ[(fun z : SKUpperAux.Ωd D => Paper.spinSign (z.2 i)) | F q] =ᵐ[μ]
        fun z => spinMean D q z.1 i := by
    intro q i
    have hp : physicalProjection D q (fun z : Sample D => Paper.spinSign (z.2 i)) =ᵐ[physicalLaw D]
        fun z => spinMean D q z.1 i := (hMoments q i i).2.2.1
    rw [hPP] at hp
    exact (SKUpperAux.ae_completion_iff (physicalLaw D) _).2 hp
  have hScoreCE : ∀ q r : Level, q ≤ r →
      μ[(fun z : SKUpperAux.Ωd D => spinScore D q z) | F r] =ᵐ[μ]
        fun z => (∑ i, spinMean D q z.1 i * spinMean D r z.1 i -
          ‖spinMean D q z.1‖ ^ 2 / 2) / D.N := by
    intro q r hqr
    exact SKUpperAux.condExp_score (F.le r) μ (fun z : SKUpperAux.Ωd D => spinMean D q z.1)
      (fun z => spinMean D r z.1) (fun i z => Paper.spinSign (z.2 i)) (hXm q r hqr)
      (fun z i => hXb q z i) hσm (fun z i => (Paper.abs_spinSign _).le) (hσproj r)
  rw [hPP]
  exact (SKUpperAux.ae_completion_iff (physicalLaw D) _).1 (hScoreCE q r hqr)
