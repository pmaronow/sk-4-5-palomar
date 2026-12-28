module
public import SKUpper.Assemblies.VI.ReservedScalarTreeReadoutV5
public import Paper.DiracState

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon Set Filter
open scoped NNReal
namespace SKUpper

private theorem scalarLeafSignV5 (D : Trial) (g : Couplings 1) (x : ℝ) :
    (∫ σ : Configuration 1, Paper.spinSign (σ 0) ∂rowGibbs (responseScalarRow D) g (fun _ => x)) =
      Real.tanh x := by
  classical
  let s := fun σ : Configuration 1 => Paper.spinSign (σ 0)
  have henergy (σ : Configuration 1) : rowEnergy (responseScalarRow D) g (fun _ => x) σ = x * s σ := by
    simp [rowEnergy, responseScalarRow, s]
  have density (σ : Configuration 1) :
      0 ≤ Real.exp (rowEnergy (responseScalarRow D) g (fun _ => x) σ) /
        ∑ τ : Configuration 1, Real.exp (rowEnergy (responseScalarRow D) g (fun _ => x) τ) :=
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  unfold rowGibbs
  rw [integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density _), henergy, smul_eq_mul]
  rw [integral_count]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  let e : Configuration 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have num : (∑ σ : Configuration 1, Real.exp (x * s σ) * s σ) =
      ∑ z : Bool, Real.exp (x * Paper.spinSign z) * Paper.spinSign z :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have den : (∑ σ : Configuration 1, Real.exp (x * s σ)) =
      ∑ z : Bool, Real.exp (x * Paper.spinSign z) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [num, den, Fintype.sum_bool, Fintype.sum_bool, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  simp only [Paper.spinSign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
  have hp := Real.exp_pos x
  have hn := Real.exp_pos (-x)
  field_simp
  ring

private theorem scalarLeafProduct_powV5 (L : List (SpinAddress .leaf)) (σ : Configuration 1) :
    reservedScalarSpinProductV5 .leaf L σ = (Paper.spinSign (σ 0)) ^ L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change Paper.spinSign (σ 0) * reservedScalarSpinProductV5 .leaf L σ = _
    rw [ih, List.length_cons, pow_succ']

private theorem scalarSign_rpow (b : Bool) (n : ℕ) :
    Paper.spinSign b ^ n = if n % 2 = 0 then 1 else Paper.spinSign b := by
  have hs : Paper.spinSign b ^ 2 = 1 := by cases b <;> norm_num [Paper.spinSign]
  rw [show n = n % 2 + 2 * (n / 2) from by omega, pow_add, pow_mul, hs, one_pow, mul_one]
  have hn : n % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 from by omega) with h | h
  · simp [h]
  · simp [h]

theorem reservedScalarTreeValue_leafV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (L : List (SpinAddress .leaf)) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q .leaf L x = if L.length % 2 = 0 then 1 else Real.tanh x := by
  let _ : IsProbabilityMeasure (rowGibbs (responseScalarRow D) g (fun _ => x)) :=
    (rows 1 (responseScalarRow D) (responseScalarRow_admissibleV5 D clock mass)).2.2.1 g _
  unfold reservedScalarTreeValueV5
  simp only [treeContinuation]
  simp_rw [scalarLeafProduct_powV5, scalarSign_rpow]
  split_ifs
  · simp
  · exact scalarLeafSignV5 D g x

private theorem scalarTransitionParityV5 (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Level) (hab : a ≤ b) (F : ℝ → ℝ)
    (hF : Measurable F) (c : ℝ) (parity : ∀ x, F (-x) = c * F x) (x : ℝ) :
    scalarTransitionExpectation β μ a b hab F (-x) =
      c * scalarTransitionExpectation β μ a b hab F x := by
  let payoff := fun W : C(Level, ℝ) => F (parisiPhysicalRestartEndpoint β μ a b hab (-x,W))
  have hPay : Measurable payoff := hF.comp
    ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
      (measurable_const.prodMk measurable_id))
  have h := integral_map (μ := Paper.canonicalWienerMeasure)
    (continuous_neg.measurable.aemeasurable : AEMeasurable (fun W : C(Level, ℝ) => -W) _)
    hPay.aestronglyMeasurable
  rw [FRSB.canonicalWienerMeasure_reflection] at h
  change (∫ W, payoff W ∂Paper.canonicalWienerMeasure) = _
  rw [h]
  unfold scalarTransitionExpectation
  rw [← integral_const_mul]
  congr 1
  funext W
  change F (parisiPhysicalRestartEndpoint β μ a b hab (-x,-W)) =
    c * F (parisiPhysicalRestartEndpoint β μ a b hab (x,W))
  rw [reservedScalarRestartEndpoint_reflectV5 β hβ μ a b hab x W, parity]

private theorem lipschitz_scalar_productV5 {F G : ℝ → ℝ} {L K : ℝ≥0} (hF : LipschitzWith L F)
    (hG : LipschitzWith K G) (bF : ∀ x, |F x| ≤ 1) (bG : ∀ x, |G x| ≤ 1) :
    LipschitzWith (L+K) (fun x => F x * G x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_add]
  rw [show F x * G x - F y * G y = (F x - F y) * G x + F y * (G x - G y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, add_mul]
  apply add_le_add
  · refine (mul_le_of_le_one_right (abs_nonneg _) (bG x)).trans ?_
    rw [← Real.dist_eq]
    exact hF.dist_le_mul ..
  · rw [mul_comm |F y|]
    refine (mul_le_of_le_one_right (abs_nonneg _) (bF y)).trans ?_
    rw [← Real.dist_eq]
    exact hG.dist_le_mul ..

private theorem scalarFlowGain_addV5 (β s t : ℝ) :
    reservedScalarFlowGainV5 β s * reservedScalarFlowGainV5 β t =
      reservedScalarFlowGainV5 β (s+t) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, reservedScalarFlowGainV5_coe, reservedScalarFlowGainV5_coe,
    reservedScalarFlowGainV5_coe, ← Real.exp_add, mul_add]

private theorem scalarFlowGain_zeroV5 (β : ℝ) : reservedScalarFlowGainV5 β 0 = 1 := by
  apply NNReal.eq
  rw [reservedScalarFlowGainV5_coe, mul_zero, Real.exp_zero]
  rfl

theorem reservedScalarTreeValue_regularityV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    let β := Real.sqrt (scalarSpeed D)
    let V := reservedScalarTreeValueV5 D g Q T L
    LipschitzWith ((L.length : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q d : ℝ))) V ∧
      (∀ x, V (-x) = (-1 : ℝ)^L.length * V x) := by
  let β := Real.sqrt (scalarSpeed D)
  have hβ : β ≠ 0 := Real.sqrt_ne_zero'.mpr clock.2.2.1
  induction T with
  | leaf =>
    change LipschitzWith ((L.length : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q 0 : ℝ)))
      (reservedScalarTreeValueV5 D g Q .leaf L) ∧ _
    have topR : (Q 0 : ℝ) = 1 := congrArg (fun t : Level => (t : ℝ)) top
    rw [topR, sub_self, scalarFlowGain_zeroV5, mul_one]
    have h (x : ℝ) := reservedScalarTreeValue_leafV5 rows D clock mass g Q L x
    have hn := scalarSign_rpow false L.length
    simp only [Paper.spinSign, Bool.false_eq_true, ite_false] at hn
    by_cases e : L.length % 2 = 0
    · have h' : reservedScalarTreeValueV5 D g Q .leaf L = fun _ => 1 := by
        funext x; simpa only [e, ite_true] using h x
      constructor
      · rw [h']
        exact (LipschitzWith.const (1 : ℝ)).weaken zero_le
      · intro x
        simp only [h', hn, e, ite_true, one_mul]
    · have h' : reservedScalarTreeValueV5 D g Q .leaf L = Real.tanh := by
        funext x; simpa only [e, ite_false] using h x
      have hl : (1 : ℝ≥0) ≤ L.length := by
        have b : 1 ≤ L.length := by omega
        exact_mod_cast b
      simp only [h', hn, e, ite_false, neg_one_mul]
      exact ⟨Paper.lipschitzWith_tanh.weaken hl, Real.tanh_neg⟩
  | @fork d T U ihT ihU =>
    let P := reservedScalarLeftLeavesV5 L
    let S := reservedScalarRightLeavesV5 L
    let gain := reservedScalarFlowGainV5 β (1-(Q d : ℝ))
    obtain ⟨hT, pT⟩ := ihT P
    obtain ⟨hU, pU⟩ := ihU S
    have he : reservedScalarTreeValueV5 D g Q (.fork T U) L = fun x =>
        reservedScalarTreeValueV5 D g Q T P x * reservedScalarTreeValueV5 D g Q U S x :=
      funext (reservedScalarTreeValue_forkV5 rows D clock mass g Q top mono T U L)
    constructor
    · rw [he]
      have h := lipschitz_scalar_productV5 hT hU
        (reservedScalarTreeValue_absV5 rows D clock mass g Q top mono T P)
        (reservedScalarTreeValue_absV5 rows D clock mass g Q top mono U S)
      have hlen : (P.length : ℝ≥0) + (S.length : ℝ≥0) = L.length := by
        exact_mod_cast reservedScalarLeaves_lengthV5 L
      change LipschitzWith ((P.length : ℝ≥0) * gain + (S.length : ℝ≥0) * gain) _ at h
      rw [← add_mul, hlen] at h
      exact h
    · intro x
      rw [he]
      dsimp only
      rw [pT x, pU x, ← reservedScalarLeaves_lengthV5 L, pow_add]
      change ((-1 : ℝ)^P.length * _) * ((-1 : ℝ)^S.length * _) = _
      ring
  | @advance d T ih =>
    obtain ⟨hT, pT⟩ := ih L
    have ha := mono (Nat.le_succ d)
    have he : reservedScalarTreeValueV5 D g Q (.advance T) L =
        scalarTransitionExpectation β (imageProfile D) (Q (d+1)) (Q d) ha
          (reservedScalarTreeValueV5 D g Q T L) :=
      funext (reservedScalarTreeValue_advanceV5 rows D clock mass g Q top mono T L)
    have hB (x : ℝ) : ‖reservedScalarTreeValueV5 D g Q T L x‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact reservedScalarTreeValue_absV5 rows D clock mass g Q top mono T L x
    constructor
    · rw [he]
      have h := reservedScalarTransition_lipschitzV5 β hβ (imageProfile D) (Q (d+1)) (Q d) ha
        (reservedScalarTreeValueV5 D g Q T L) hT hB
      change LipschitzWith (((L.length : ℝ≥0)*reservedScalarFlowGainV5 β (1-(Q d : ℝ))) *
        reservedScalarFlowGainV5 β ((Q d : ℝ)-Q (d+1))) _ at h
      rw [mul_assoc, scalarFlowGain_addV5, show 1-(Q d : ℝ)+((Q d : ℝ)-Q (d+1)) =
        1-(Q (d+1) : ℝ) by ring] at h
      exact h
    · intro x
      rw [he]
      exact scalarTransitionParityV5 β hβ (imageProfile D) (Q (d+1)) (Q d) ha _
        hT.continuous.measurable _ pT x

end SKUpper
