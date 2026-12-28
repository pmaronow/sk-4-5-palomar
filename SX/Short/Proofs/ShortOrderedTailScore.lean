module
public import SX.Short.Statements.OrderedBase
public import ShortThermalF2
public import EnergyRoughThermal
public import MovingTrace
public import MovingSecond
public import SKUpper.Assemblies.II.SupportTrace
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Assemblies.II.SpinMeanEvolution
public import SKUpper.W.K_II_4_slope_206324a1540e.Main
public import SKUpper.W.K_II_4_trace_8eac066918e0.Main
public import SKUpper.Assemblies.Native

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Short.Proofs

private theorem support_trace : SKUpper.SupportTraceStatement :=
  SKUpper.supportTrace_of_deps native.spin
    (SKUpper.W.K_II_4_slope_206324a1540e.main SKUpper.spinMomentsBracketsMeanEvolution_of_base)
    (SKUpper.W.K_II_4_trace_8eac066918e0.main native.spin.2.1)

private theorem clockMass_pos_aux (D : SKUpper.Trial) (hD : SKUpper.MomentTrial D) :
    0 < SKUpper.clockMass D.N D.β D.ρ := by
  have hN : 2 ≤ D.N := hD.1
  have hβ : 1 < D.β := hD.2.1
  have hρ : 0 < D.ρ := hD.2.2.1
  have hNpos : (0:ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hβpos : 0 < D.β := by linarith
  unfold SKUpper.clockMass SKUpper.fieldSpeed
  exact mul_pos hNpos (mul_pos (pow_pos hβpos 2) hρ)

private theorem score_le_inv (D : SKUpper.Trial) (hD : SKUpper.MomentTrial D) :
    ∀ᵐ q ∂SKUpper.freeMeasure D,
      SKSharp.Moving.scoreRate D q ≤ (32 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D q)⁻¹ := by
  filter_upwards [Measure.support_mem_ae (μ := SKUpper.freeMeasure D)] with q hq
  have hH := (support_trace D hD q hq).2.2.2.1
  have hc := SKSharp.Thermal.cdf_positive D q
  have hE : SKSharp.Moving.meanEnergy D q ≤ SKSharp.Thermal.scoreEnergy D q :=
    SKSharp.Moving.energy_le_score D hD.1 hD.2.2.1 q
  have hS : SKSharp.Thermal.scoreEnergy D q ≤
      (4 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D q)⁻¹ := by
    show SKUpper.meanHessianSquare D q / SKUpper.cdf D q ≤ _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hH (inv_nonneg.mpr hc.le)
  unfold SKSharp.Moving.scoreRate
  calc 8 * SKSharp.Moving.meanEnergy D q
      ≤ 8 * ((4 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D q)⁻¹) :=
        mul_le_mul_of_nonneg_left (hE.trans hS) (by norm_num)
    _ = (32 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D q)⁻¹ := by ring

private theorem measurable_band (D : SKUpper.Trial) (a b : ℝ) :
    MeasurableSet {z : Level | a ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < b} := by
  have hC : Measurable (fun q : Level => SKUpper.cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  exact (measurableSet_le measurable_const hC).inter (measurableSet_lt hC measurable_const)

private theorem block_le (D : SKUpper.Trial) (v : ℝ) (hv : 0 < v) (N : ℕ) :
    ∫ z in {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ N * v},
      (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D ≤ 2 * (N:ℝ) := by
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hi : Integrable (fun z : Level => (SKUpper.cdf D z)⁻¹) (SKUpper.freeMeasure D) :=
    (SKSharp.Energy.freeCDF_inv_integral D).1
  induction N with
  | zero =>
    have hE : {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ 0 * v} = ∅ := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exfalso
        norm_num at h2
        linarith
      · intro h
        simp at h
    rw [hE, setIntegral_empty]
    norm_num
  | succ N ih =>
    have hp : 0 < (2:ℝ) ^ N * v := by positivity
    have hv1 : v ≤ (2:ℝ) ^ N * v :=
      le_mul_of_one_le_left hv.le (one_le_pow₀ (by norm_num))
    have hle : (2:ℝ) ^ N * v ≤ 2 ^ (N + 1) * v := by
      rw [pow_succ]
      nlinarith
    have hsplit : {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v} =
        {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ N * v} ∪
        {z : Level | 2 ^ N * v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : SKUpper.cdf D z < 2 ^ N * v
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨not_lt.mp h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, lt_of_lt_of_le h2 hle⟩
        · exact ⟨hv1.trans h1, h2⟩
    have hdisj : Disjoint {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ N * v}
        {z : Level | 2 ^ N * v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v} := by
      rw [Set.disjoint_left]
      rintro z ⟨_, h1⟩ ⟨h2, _⟩
      linarith
    have hB : ∫ z in {z : Level | 2 ^ N * v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v},
        (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D ≤ 2 := by
      have h1 : ∫ z in {z : Level | 2 ^ N * v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v},
          (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D ≤
          ∫ z in {z : Level | 2 ^ N * v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v},
          ((2:ℝ) ^ N * v)⁻¹ ∂SKUpper.freeMeasure D :=
        setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
          (measurable_band D _ _) (fun z hz => inv_anti₀ hp hz.1)
      rw [setIntegral_const, smul_eq_mul] at h1
      have hu : 0 ≤ (2:ℝ) ^ (N + 1) * v := by positivity
      have hs : 0 < D.s := D.floorRange.1
      have h2 : (SKUpper.freeMeasure D).real
          {z : Level | 2 ^ N * v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ (N + 1) * v} ≤
          2 ^ (N + 1) * v := by
        calc _ ≤ (SKUpper.freeMeasure D).real {q : Level | SKUpper.cdf D q ≤ 2 ^ (N + 1) * v} :=
              measureReal_mono (fun z hz => le_of_lt hz.2)
          _ ≤ max 0 (2 ^ (N + 1) * v - D.s) := SKSharp.Energy.freeRank_sublevel_mass D _
          _ ≤ 2 ^ (N + 1) * v := max_le hu (by linarith)
      have hne : (2:ℝ) ^ N * v ≠ 0 := hp.ne'
      have hsq : (2:ℝ) ^ (N + 1) * v = 2 * ((2:ℝ) ^ N * v) := by ring
      calc _ ≤ _ := h1
        _ ≤ (2 ^ (N + 1) * v) * ((2:ℝ) ^ N * v)⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 2 := by rw [hsq]; exact mul_inv_cancel_right₀ hne 2
    rw [hsplit, setIntegral_union hdisj (measurable_band D _ _) hi.integrableOn hi.integrableOn]
    have ih' := ih
    push_cast
    linarith [ih', hB]

private theorem two_pow_aux (A : ℝ) (hA : 1 ≤ A) (N : ℕ)
    (hN : 2 * Real.log A + 1 ≤ (N:ℝ) * Real.log 2) : 2 * A ^ 2 ≤ (2:ℝ) ^ N := by
  have hApos : 0 < A := by linarith
  have hpow : (2:ℝ) ^ N = Real.exp ((N:ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have hexp : Real.exp (2 * Real.log A + 1) ≤ Real.exp ((N:ℝ) * Real.log 2) :=
    Real.exp_le_exp.mpr hN
  have hsplit : Real.exp (2 * Real.log A + 1) = A * A * Real.exp 1 := by
    rw [show 2 * Real.log A + 1 = Real.log A + Real.log A + 1 by ring, Real.exp_add, Real.exp_add,
      Real.exp_log hApos]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hAA : 0 ≤ A * A := by positivity
  have h2 : (A * A) * 2 ≤ (A * A) * Real.exp 1 := mul_le_mul_of_nonneg_left he hAA
  rw [hpow]
  calc 2 * A ^ 2 = (A * A) * 2 := by ring
    _ ≤ (A * A) * Real.exp 1 := h2
    _ = Real.exp (2 * Real.log A + 1) := hsplit.symm
    _ ≤ Real.exp ((N:ℝ) * Real.log 2) := hexp

private theorem ceil_le_aux (A : ℝ) (hA : 1 ≤ A) :
    ((⌈(2 * Real.log A + 1) / Real.log 2⌉₊ : ℕ) : ℝ) ≤ 4 * Real.log A + 3 := by
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  have hl2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h
    linarith
  have hl2pos : 0 < Real.log 2 := by linarith
  have hx0 : 0 ≤ (2 * Real.log A + 1) / Real.log 2 :=
    div_nonneg (by linarith) hl2pos.le
  have hlt := Nat.ceil_lt_add_one hx0
  have hxle : (2 * Real.log A + 1) / Real.log 2 ≤ 4 * Real.log A + 2 := by
    rw [div_le_iff₀ hl2pos]
    nlinarith [mul_le_mul_of_nonneg_left hl2 (show (0:ℝ) ≤ 4 * Real.log A + 2 by linarith)]
  linarith

private theorem tail_score (D : SKUpper.Trial) (hD : SKUpper.MomentTrial D) (v A : ℝ)
    (hA : 1 ≤ A) (hv : A ^ (-(501/500:ℝ)) ≤ v) :
    Integrable (SKSharp.Moving.scoreRate D) (SKUpper.freeMeasure D) ∧
    (∫ z in {z : Level | v ≤ SKUpper.cdf D z}, SKSharp.Moving.scoreRate D z ∂SKUpper.freeMeasure D) ≤
      (32 / SKUpper.clockMass D.N D.β D.ρ) *
        (2 * ((⌈(2 * Real.log A + 1) / Real.log 2⌉₊ : ℕ) : ℝ)) := by
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure D) :=
    parisiFreeMeasure_finite D.profile.val D.s
  have hM : 0 < SKUpper.clockMass D.N D.β D.ρ := clockMass_pos_aux D hD
  have hI : Integrable (SKSharp.Moving.scoreRate D) (SKUpper.freeMeasure D) :=
    (SKSharp.Moving.energy_integrable D (SKUpper.freeMeasure D)).const_mul 8
  have hinv := SKSharp.Energy.freeCDF_inv_integral D
  have hApos : 0 < A := by linarith
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hApos _) hv
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈(2 * Real.log A + 1) / Real.log 2⌉₊ := ⟨_, rfl⟩
  rw [← hNdef]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN2 : 2 * A ^ 2 ≤ (2:ℝ) ^ N :=
    two_pow_aux A hA N (by rw [hNdef]; exact (div_le_iff₀ hl2).mp (Nat.le_ceil _))
  have h1 : (A ^ 2)⁻¹ ≤ v := by
    refine le_trans ?_ hv
    rw [Real.rpow_neg hApos.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hApos _)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hA2 : 0 < A ^ 2 := by positivity
  have hbig : 1 < (2:ℝ) ^ N * v := by
    have h2 : (2:ℝ) = 2 * A ^ 2 * (A ^ 2)⁻¹ := (mul_inv_cancel_right₀ hA2.ne' 2).symm
    have h3 : 2 * A ^ 2 * (A ^ 2)⁻¹ ≤ (2:ℝ) ^ N * v :=
      mul_le_mul hN2 h1 (inv_nonneg.mpr hA2.le) (by positivity)
    linarith
  have hsub : {z : Level | v ≤ SKUpper.cdf D z} ⊆
      {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ N * v} := by
    intro z hz
    have hc1 : SKUpper.cdf D z ≤ 1 := Paper.parisiCDF_le_one _ _
    exact ⟨hz, lt_of_le_of_lt hc1 hbig⟩
  have hmono : (∫ z in {z : Level | v ≤ SKUpper.cdf D z}, (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D) ≤
      ∫ z in {z : Level | v ≤ SKUpper.cdf D z ∧ SKUpper.cdf D z < 2 ^ N * v},
        (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D :=
    setIntegral_mono_set hinv.1.integrableOn
      (Filter.Eventually.of_forall fun z => inv_nonneg.mpr (SKSharp.Thermal.cdf_positive D z).le)
      (Filter.Eventually.of_forall fun z hz => hsub hz)
  have hae := score_le_inv D hD
  refine ⟨hI, ?_⟩
  calc (∫ z in {z : Level | v ≤ SKUpper.cdf D z}, SKSharp.Moving.scoreRate D z ∂SKUpper.freeMeasure D)
      ≤ ∫ z in {z : Level | v ≤ SKUpper.cdf D z},
          (32 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D :=
        setIntegral_mono_ae_restrict hI.integrableOn ((hinv.1.const_mul _).integrableOn)
          (ae_restrict_of_ae hae)
    _ = (32 / SKUpper.clockMass D.N D.β D.ρ) *
          ∫ z in {z : Level | v ≤ SKUpper.cdf D z}, (SKUpper.cdf D z)⁻¹ ∂SKUpper.freeMeasure D :=
        integral_const_mul _ _
    _ ≤ (32 / SKUpper.clockMass D.N D.β D.ρ) * (2 * (N:ℝ)) :=
        mul_le_mul_of_nonneg_left (hmono.trans (block_le D v hvpos N))
          (div_nonneg (by norm_num) hM.le)

public theorem ShortOrderedTailScore : SKSharp.ShortOrderedTailScoreStatement := by
  unfold SKSharp.ShortOrderedTailScoreStatement SKSharp.ShortOrderedAlong
  intro s
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => fun d _ hG => ?_
  have hA : 1 ≤ d.x.A := d.x.one
  have hv : d.x.A ^ (-(501/500:ℝ)) ≤ d.x.v := d.x.high
  obtain ⟨hI, hle⟩ := tail_score d.D hG.trial d.x.v d.x.A hA hv
  refine ⟨hI, hle.trans ?_⟩
  have hM : 0 < d.x.M := clockMass_pos_aux d.D hG.trial
  have hN7 : ((⌈(2 * Real.log d.x.A + 1) / Real.log 2⌉₊ : ℕ) : ℝ) ≤ 4 * Real.log d.x.A + 3 :=
    ceil_le_aux d.x.A hA
  have hk' : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hG.large
  have hlog : 0 ≤ Real.log d.x.A := Real.log_nonneg hA
  have hL1 : 1 ≤ 1 + Real.log d.x.A := by linarith
  have hL0 : 0 ≤ 1 + Real.log d.x.A := by linarith
  have hkL : (100000:ℝ) * (1 + Real.log d.x.A) ≤ (k:ℝ) * (1 + Real.log d.x.A) :=
    mul_le_mul_of_nonneg_right hk' hL0
  have hpow : ((100000:ℝ) * (1 + Real.log d.x.A)) ^ 4 ≤ ((k:ℝ) * (1 + Real.log d.x.A)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hkL 4
  have hcube : (1:ℝ) ≤ (1 + Real.log d.x.A) ^ 3 := one_le_pow₀ hL1
  have hL4 : (1 + Real.log d.x.A) ≤ (1 + Real.log d.x.A) ^ 4 := by
    calc (1 + Real.log d.x.A) = (1 + Real.log d.x.A) * 1 := (mul_one _).symm
      _ ≤ (1 + Real.log d.x.A) * (1 + Real.log d.x.A) ^ 3 := mul_le_mul_of_nonneg_left hcube hL0
      _ = (1 + Real.log d.x.A) ^ 4 := by ring
  have hexp : ((100000:ℝ) * (1 + Real.log d.x.A)) ^ 4 = 10 ^ 20 * (1 + Real.log d.x.A) ^ 4 := by
    ring
  have hN : (((⌈(2 * Real.log d.x.A + 1) / Real.log 2⌉₊ : ℕ) : ℝ)) ≤ 7 * (1 + Real.log d.x.A) := by
    linarith
  have hbound : 32 * (2 * ((⌈(2 * Real.log d.x.A + 1) / Real.log 2⌉₊ : ℕ) : ℝ)) ≤
      ((k:ℝ) * (1 + Real.log d.x.A)) ^ 4 := by
    nlinarith [hpow, hexp, hL4, hN, hL0]
  show (32 / d.x.M) * (2 * ((⌈(2 * Real.log d.x.A + 1) / Real.log 2⌉₊ : ℕ) : ℝ)) ≤
    ((k:ℝ) * (1 + Real.log d.x.A)) ^ 4 / d.x.M
  rw [show (32 / d.x.M) * (2 * ((⌈(2 * Real.log d.x.A + 1) / Real.log 2⌉₊ : ℕ) : ℝ)) =
      (32 * (2 * ((⌈(2 * Real.log d.x.A + 1) / Real.log 2⌉₊ : ℕ) : ℝ))) / d.x.M by ring]
  exact div_le_div_of_nonneg_right hbound hM.le

end SKSharp.Short.Proofs
