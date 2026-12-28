module
public import SX.Short.Statements.OrderedBase

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private theorem sc_amgm {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) :
    Real.sqrt T ≤ T / (2 * τ) + τ / 2 := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  rw [div_add_div _ _ (mul_pos two_pos hτ).ne' two_pos.ne',
    le_div_iff₀ (mul_pos (mul_pos two_pos hτ) two_pos)]
  nlinarith [sq_nonneg (Real.sqrt T - τ), Real.sqrt_nonneg T]

private theorem sc_sqrt_half {T : ℝ} (hT : 0 ≤ T) : Real.sqrt T ≤ (T + 1) / 2 := by
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  nlinarith [sq_nonneg (Real.sqrt T - 1)]

private theorem sc_listAbs_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : ∀ q, 0 ≤ f q) : UpperFlank.listAbs μ f = ∫ q, f q ∂μ := by
  unfold UpperFlank.listAbs
  exact integral_congr_ae (ae_of_all _ fun q => abs_of_nonneg (hf q))

private theorem sc_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → ℝ} (hT : Integrable T μ) (hnn : ∀ q, 0 ≤ T q)
    {τ X a : ℝ} (hτ : 0 < τ) (hX : ∫ q, T q ∂μ ≤ X) (ha : μ.real univ ≤ a) :
    Integrable (fun q => Real.sqrt (T q)) μ ∧
      ∫ q, Real.sqrt (T q) ∂μ ≤ X / (2 * τ) + a * (τ / 2) := by
  have hg : Integrable (fun q => (T q + 1) / 2) μ :=
    (hT.add (integrable_const 1)).div_const 2
  have hsq : Integrable (fun q => Real.sqrt (T q)) μ := by
    refine hg.mono' ?_ (ae_of_all _ fun q => ?_)
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hT.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sc_sqrt_half (hnn q)
  refine ⟨hsq, ?_⟩
  have hamgm : ∫ q, Real.sqrt (T q) ∂μ ≤ ∫ q, (T q / (2 * τ) + τ / 2) ∂μ :=
    integral_mono hsq ((hT.div_const _).add (integrable_const _))
      (fun q => sc_amgm (hnn q) hτ)
  rw [integral_add (hT.div_const _) (integrable_const _), integral_div, integral_const,
    smul_eq_mul] at hamgm
  have h1 : (∫ q, T q ∂μ) / (2 * τ) ≤ X / (2 * τ) :=
    div_le_div_of_nonneg_right hX (by linarith)
  have h2 : μ.real univ * (τ / 2) ≤ a * (τ / 2) :=
    mul_le_mul_of_nonneg_right ha (by linarith)
  linarith

private theorem sc_push {Z : Type*} [MeasurableSpace Z] {χ : Measure Z}
    {e : Z → SKUpper.Level} (he : Measurable e) {g : SKUpper.Level → ℝ}
    (hg : Integrable g (χ.map e)) {c c' : ℝ}
    (hc : UpperFlank.listAbs (χ.map e) g ≤ c) (hcc : c ≤ c') :
    Integrable (fun z => g (e z)) χ ∧ UpperFlank.listAbs χ (fun z => g (e z)) ≤ c' := by
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable he.aemeasurable).1 hg, ?_⟩
  have heq : UpperFlank.listAbs χ (fun z => g (e z)) = UpperFlank.listAbs (χ.map e) g := by
    unfold UpperFlank.listAbs
    exact (integral_map he.aemeasurable hg.abs.aestronglyMeasurable).symm
  rw [heq]
  exact hc.trans hcc

private theorem sc_cost_mk {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {F : SKSharp.ShortOrderedZ → ℝ} {c : ℝ}
    (h1 : Integrable F d.χ) (h2 : UpperFlank.listAbs d.χ F ≤ c) : d.Cost F c := by
  unfold ShortOrderedData.Cost
  exact ⟨h1, h2⟩

private theorem sc_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.v ∧ 0 < x.M := by
  have h1 : (1:ℝ) ≤ x.D.ρ / SKUpper.hardStart x.D.N := x.one
  constructor
  · have hA : (0:ℝ) < x.D.ρ / SKUpper.hardStart x.D.N := by linarith
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) x.high
  · have hsq : 0 ≤ SKUpper.hardStart x.D.N := by
      unfold SKUpper.hardStart
      positivity
    have hs : 0 < SKUpper.hardStart x.D.N := by
      rcases hsq.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : x.D.ρ / SKUpper.hardStart x.D.N = 0 := by rw [← h, div_zero]
        linarith
    have hρ : 0 < x.D.ρ := by
      have hq : 0 < x.D.ρ / SKUpper.hardStart x.D.N := by linarith
      have := mul_pos hq hs
      rwa [div_mul_cancel₀ _ hs.ne'] at this
    have hN : (0:ℝ) < (x.D.N:ℝ) := by exact_mod_cast x.D.positiveSize
    have hβ : 0 < x.D.β := x.D.positiveBeta
    show 0 < (x.D.N:ℝ) * (x.D.β ^ 2 * x.D.ρ)
    exact mul_pos hN (mul_pos (pow_pos hβ 2) hρ)

private theorem sc_alg {C L K M v s : ℝ} (hs : 0 < s) (hv : 0 < v) (hM : s ^ 2 = M)
    (hK : 2 ≤ K) (hCL : C * L ≤ K) :
    C * L / (M * v) / (2 * (K ^ 3 / (2 * v * s))) + 2 * v * ((K ^ 3 / (2 * v * s)) / 2)
      ≤ K ^ 3 / s := by
  subst hM
  have hK0 : 0 < K := by linarith
  have hs' : s ≠ 0 := hs.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hK' : K ≠ 0 := hK0.ne'
  have e1 : C * L / (s ^ 2 * v) / (2 * (K ^ 3 / (2 * v * s))) = C * L / (s * K ^ 3) := by
    field_simp
  have e2 : 2 * v * ((K ^ 3 / (2 * v * s)) / 2) = K ^ 3 / (2 * s) := by
    field_simp
  have h5 : (2:ℝ) ^ 5 ≤ K ^ 5 := by gcongr
  have h6 : 2 * (C * L) ≤ K ^ 6 := by
    have := mul_le_mul_of_nonneg_left h5 hK0.le
    nlinarith
  have e3 : C * L / (s * K ^ 3) ≤ K ^ 3 / (2 * s) := by
    rw [div_le_div_iff₀ (mul_pos hs (pow_pos hK0 3)) (mul_pos two_pos hs)]
    nlinarith [mul_le_mul_of_nonneg_left h6 hs.le]
  have e4 : K ^ 3 / s = K ^ 3 / (2 * s) + K ^ 3 / (2 * s) := by ring
  rw [e1, e2, e4]
  linarith

private theorem sc_prob (D : SKUpper.Trial) : IsProbabilityMeasure (SKUpper.physicalLaw D) :=
  QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _

private theorem sc_mS (D : SKUpper.Trial) :
    Measurable (fun p : SKUpper.Level × SKUpper.Sample D => SKUpper.selfOverlap D p.1 p.2) :=
  ((QuantitativePaper.measurable_vectorMeasureSpinMean_joint (n := D.N) D.profile.val D.β
    (SKUpper.oldTime D) (SKUpper.oldTimeBound D)).norm.pow_const 2).div_const _

private theorem sc_mSq (D : SKUpper.Trial) (q : SKUpper.Level) :
    Measurable (SKUpper.selfOverlap D q) :=
  QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (SKUpper.oldTime D)
    (SKUpper.oldTimeBound D) q

private theorem sc_mE (D : SKUpper.Trial) : Measurable (SKUpper.expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap _ _ _ _ _).measurable

private theorem sc_S_bounds (D : SKUpper.Trial) (q : SKUpper.Level) (z : SKUpper.Sample D) :
    0 ≤ SKUpper.selfOverlap D q z ∧ SKUpper.selfOverlap D q z ≤ 1 :=
  QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize _ _ _ _ q z

private theorem sc_E_eq (D : SKUpper.Trial) (q : SKUpper.Level) :
    ∫ z, SKUpper.selfOverlap D q z ∂SKUpper.physicalLaw D = SKUpper.expectedSelfOverlap D q :=
  QuantitativeFollowup.integral_vectorSelfOverlap_eq_mean D.positiveSize _ _ _ _ _ q

private theorem sc_E_bounds (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.expectedSelfOverlap D q ∧ SKUpper.expectedSelfOverlap D q ≤ 1 := by
  have := sc_prob D
  rw [← sc_E_eq]
  have hi : Integrable (SKUpper.selfOverlap D q) (SKUpper.physicalLaw D) := by
    refine Integrable.of_bound (sc_mSq D q).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sc_S_bounds D q z]
  constructor
  · exact integral_nonneg fun z => (sc_S_bounds D q z).1
  · calc ∫ z, SKUpper.selfOverlap D q z ∂SKUpper.physicalLaw D
        ≤ ∫ _z, (1:ℝ) ∂SKUpper.physicalLaw D :=
          integral_mono hi (integrable_const _) fun z => (sc_S_bounds D q z).2
      _ = 1 := by simp

private theorem sc_c_abs (D : SKUpper.Trial) (q : SKUpper.Level) (z : SKUpper.Sample D) :
    |SKUpper.centeredSelf D q z| ≤ 1 := by
  unfold SKUpper.centeredSelf
  rw [abs_le]
  constructor <;> linarith [sc_S_bounds D q z, sc_E_bounds D q]

private theorem sc_mc (D : SKUpper.Trial) :
    Measurable (fun p : SKUpper.Level × SKUpper.Sample D => SKUpper.centeredSelf D p.1 p.2) :=
  (sc_mS D).sub ((sc_mE D).comp measurable_fst)

private theorem sc_V_meas (D : SKUpper.Trial) :
    Measurable (fun q : SKUpper.Level =>
      ∫ z, SKUpper.centeredSelf D q z ^ 2 ∂SKUpper.physicalLaw D) := by
  have := sc_prob D
  exact ((sc_mc D).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

private theorem sc_abs_int_le_one (D : SKUpper.Trial) (f : SKUpper.Sample D → ℝ)
    (h : ∀ z, |f z| ≤ 1) : |∫ z, f z ∂SKUpper.physicalLaw D| ≤ 1 := by
  have := sc_prob D
  have := norm_integral_le_of_norm_le_const (μ := SKUpper.physicalLaw D) (f := f) (C := 1)
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using h z)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this

private theorem sc_V_bounds (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ (∫ z, SKUpper.centeredSelf D q z ^ 2 ∂SKUpper.physicalLaw D) ∧
      (∫ z, SKUpper.centeredSelf D q z ^ 2 ∂SKUpper.physicalLaw D) ≤ 1 := by
  have := sc_prob D
  have hb : ∀ z, |SKUpper.centeredSelf D q z ^ 2| ≤ 1 := fun z => by
    have h := sc_c_abs D q z
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (SKUpper.centeredSelf D q z), sq_abs (SKUpper.centeredSelf D q z)]
  refine ⟨integral_nonneg fun z => sq_nonneg _, ?_⟩
  exact (le_abs_self _).trans (sc_abs_int_le_one D _ hb)

private theorem sc_T_nonneg (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.physicalThermalSquare D q := by
  unfold SKUpper.physicalThermalSquare
  exact integral_nonneg fun _ => sq_nonneg _

public theorem ShortOrderedPull : SKSharp.ShortOrderedPullStatement := by
  intro s n d k hg hrep htrim C G hC hG hCk hGk hth hcu
  obtain ⟨hv, hM⟩ := sc_pos d.x
  have := hg.finite
  have : IsFiniteMeasure d.x.η := d.x.finiteBand
  have hL : (1:ℝ) ≤ d.L := by
    have := Real.log_nonneg d.x.one
    show (1:ℝ) ≤ 1 + Real.log d.x.A
    linarith
  have hL0 : (0:ℝ) ≤ d.L := by linarith
  have hk : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hg.large
  have hkL : (k:ℝ) ≤ (k:ℝ) * d.L := le_mul_of_one_le_right (by linarith) hL
  have hK2 : (2:ℝ) ≤ (k:ℝ) * d.L := by linarith
  have hend : ∀ b : Bool, Measurable (shortOrderedEnd b) := by
    intro b
    cases b
    · exact measurable_snd
    · exact measurable_fst
  have hη : d.x.η ≤ d.band.η := Measure.restrict_le_self
  have hμ : ∀ b : Bool, d.χ.map (shortOrderedEnd b) ≤ d.band.η :=
    fun b => (hg.dom b).trans hη
  have hμu : ∀ b : Bool, (d.χ.map (shortOrderedEnd b)).real univ = d.χ.real univ := by
    intro b
    simp only [Measure.real, Measure.map_apply (hend b) MeasurableSet.univ, Set.preimage_univ]
  have hMv : 0 < d.x.M * d.x.v := mul_pos hM hv
  have hsM : 0 < Real.sqrt d.x.M := Real.sqrt_pos.2 hM
  have hsM2 : Real.sqrt d.x.M ^ 2 = d.x.M := Real.sq_sqrt hM.le
  have hTnn : ∀ q, 0 ≤ SKUpper.physicalThermalSquare d.D q := fun q => sc_T_nonneg d.D q
  have hVb := sc_V_bounds d.D
  refine ⟨hrep, fun b => And.intro ?_ ?_, fun b => ?_, fun b => ?_, htrim⟩
  ·
    obtain ⟨h1, h2⟩ := hth _ (hμ b)
    obtain ⟨p1, p2⟩ := sc_push (hend b) h1 h2
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCk hL0) hMv.le)
    exact sc_cost_mk d p1 p2
  ·
    obtain ⟨h1, h2⟩ := hth _ (hμ b)
    have hX : ∫ q, SKUpper.physicalThermalSquare d.D q ∂(d.χ.map (shortOrderedEnd b))
        ≤ C * d.L / (d.x.M * d.x.v) :=
      (sc_listAbs_nonneg (μ := d.χ.map (shortOrderedEnd b)) hTnn).symm.trans_le h2
    have hτpos : 0 < ((k:ℝ) * d.L) ^ 3 / (2 * d.x.v * Real.sqrt d.x.M) :=
      div_pos (pow_pos (by linarith) 3) (mul_pos (mul_pos two_pos hv) hsM)
    have ha : (d.χ.map (shortOrderedEnd b)).real univ ≤ 2 * d.x.v :=
      (hμu b).le.trans hg.small
    obtain ⟨hI, hB⟩ := sc_sqrt_integral h1 hTnn hτpos hX ha
    have hsq_le : ∫ q, Real.sqrt (SKUpper.physicalThermalSquare d.D q)
        ∂(d.χ.map (shortOrderedEnd b)) ≤ ((k:ℝ) * d.L) ^ 3 / Real.sqrt d.x.M :=
      hB.trans (sc_alg hsM hv hsM2 hK2 (mul_le_mul_of_nonneg_right hCk hL0))
    have hL1 : UpperFlank.listAbs (d.χ.map (shortOrderedEnd b))
        (fun q => Real.sqrt (SKUpper.physicalThermalSquare d.D q))
        ≤ ((k:ℝ) * d.L) ^ 3 / Real.sqrt d.x.M := by
      rw [sc_listAbs_nonneg (μ := d.χ.map (shortOrderedEnd b))
        (f := fun q => Real.sqrt (SKUpper.physicalThermalSquare d.D q))
        (fun q => Real.sqrt_nonneg _)]
      exact hsq_le
    obtain ⟨p1, p2⟩ := sc_push (hend b) hI hL1 le_rfl
    exact sc_cost_mk d p1 p2
  ·
    obtain ⟨h1, h2⟩ := hcu _ (hμ b)
    obtain ⟨p1, p2⟩ := sc_push (hend b) h1 h2
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGk (sq_nonneg _)) hM.le)
    exact sc_cost_mk d p1 p2
  ·
    have hVm := sc_V_meas d.D
    have hVint : Integrable (fun q => ∫ z, SKUpper.centeredSelf d.D q z ^ 2
        ∂SKUpper.physicalLaw d.D) d.x.η :=
      Integrable.of_bound hVm.aestronglyMeasurable 1
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hVb q).1]
          exact (hVb q).2)
    have hVμ := hVint.mono_measure (hg.dom b)
    have hle : ∫ q, (∫ z, SKUpper.centeredSelf d.D q z ^ 2 ∂SKUpper.physicalLaw d.D)
        ∂(d.χ.map (shortOrderedEnd b)) ≤
        ∫ q, (∫ z, SKUpper.centeredSelf d.D q z ^ 2 ∂SKUpper.physicalLaw d.D) ∂d.x.η :=
      integral_mono_measure (hg.dom b) (ae_of_all _ fun q => (hVb q).1) hVint
    obtain ⟨p1, p2⟩ := sc_push (hend b) hVμ
      (c := SKUpper.integratedVariance d.D d.x.η)
      (by rw [sc_listAbs_nonneg (μ := d.χ.map (shortOrderedEnd b)) (fun q => (hVb q).1)]
          exact hle)
      le_rfl
    exact sc_cost_mk d p1 p2

end SKSharp.Short.Proofs
