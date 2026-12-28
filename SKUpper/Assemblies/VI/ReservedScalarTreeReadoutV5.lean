module
public import SKUpper.Assemblies.VI.ReservedScalarResponseRootForkV5
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon Set Filter
open scoped NNReal
namespace SKUpper

abbrev ReservedScalarRecordsV5 {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample 1) (Configuration 1) T

def reservedScalarSpinProductV5 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (y : ReservedScalarRecordsV5 T) : ℝ :=
  (L.map fun a => Paper.spinSign ((spinAt a y : Configuration 1) 0)).prod

def reservedScalarTreeValueV5 (D : Trial) (g : Couplings 1) (Q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (x : ℝ) : ℝ :=
  ∫ y, reservedScalarSpinProductV5 T L y ∂treeContinuation (responseScalarRow D) g Q T (fun _ => x)

def reservedScalarLeftLeavesV5 {A B : Type} (L : List (A ⊕ B)) : List A :=
  L.filterMap (fun z => match z with | .inl a => some a | .inr _ => none)

def reservedScalarRightLeavesV5 {A B : Type} (L : List (A ⊕ B)) : List B :=
  L.filterMap (fun z => match z with | .inl _ => none | .inr b => some b)

theorem reservedScalarLeaves_lengthV5 {A B : Type} (L : List (A ⊕ B)) :
    (reservedScalarLeftLeavesV5 L).length + (reservedScalarRightLeavesV5 L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a <;> simp [reservedScalarLeftLeavesV5, reservedScalarRightLeavesV5] at ih ⊢ <;> omega

private theorem spinProduct_fork {d : ℕ} (T U : FiniteTerminalGenealogy d)
    (L : List (SpinAddress (.fork T U))) (y : ReservedScalarRecordsV5 (.fork T U)) :
    reservedScalarSpinProductV5 (.fork T U) L y =
      reservedScalarSpinProductV5 T (reservedScalarLeftLeavesV5 L) y.1 *
        reservedScalarSpinProductV5 U (reservedScalarRightLeavesV5 L) y.2 := by
  induction L with
  | nil => simp [reservedScalarSpinProductV5, reservedScalarLeftLeavesV5, reservedScalarRightLeavesV5]
  | cons a L ih =>
    cases a with
    | inl a =>
      let c := Paper.spinSign ((spinAt a y.1 : Configuration 1) 0)
      change c * reservedScalarSpinProductV5 (.fork T U) L y =
        (c * reservedScalarSpinProductV5 T (reservedScalarLeftLeavesV5 L) y.1) *
          reservedScalarSpinProductV5 U (reservedScalarRightLeavesV5 L) y.2
      rw [ih, mul_assoc]
    | inr a =>
      let c := Paper.spinSign ((spinAt a y.2 : Configuration 1) 0)
      change c * reservedScalarSpinProductV5 (.fork T U) L y =
        reservedScalarSpinProductV5 T (reservedScalarLeftLeavesV5 L) y.1 *
          (c * reservedScalarSpinProductV5 U (reservedScalarRightLeavesV5 L) y.2)
      rw [ih]
      ring

theorem reservedScalarSpinProduct_measurableV5 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) : Measurable (reservedScalarSpinProductV5 T L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    exact ((measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      (measurable_observationLeafSpin T a)).mul ih

theorem reservedScalarSpinProduct_absV5 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (y : ReservedScalarRecordsV5 T) : |reservedScalarSpinProductV5 T L y| = 1 := by
  induction L with
  | nil => simp [reservedScalarSpinProductV5]
  | cons a L ih =>
    change |Paper.spinSign ((spinAt a y : Configuration 1) 0) * reservedScalarSpinProductV5 T L y| = 1
    rw [abs_mul, Paper.abs_spinSign, ih, one_mul]

private theorem probTreeV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (x : Fin 1 → ℝ) :
    IsProbabilityMeasure (treeContinuation (responseScalarRow D) g Q T x) :=
  ((rows 1 (responseScalarRow D) (responseScalarRow_admissibleV5 D clock mass)).2.2.2.1 d Q T).2 top mono g x

theorem reservedScalarTreeValue_absV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (x : ℝ) :
    |reservedScalarTreeValueV5 D g Q T L x| ≤ 1 := by
  let _ := probTreeV5 rows D clock mass g Q top mono T (fun _ => x)
  unfold reservedScalarTreeValueV5
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (f := reservedScalarSpinProductV5 T L)
    (μ := treeContinuation (responseScalarRow D) g Q T (fun _ => x))
    (.of_forall fun y => by rw [Real.norm_eq_abs, reservedScalarSpinProduct_absV5])
  simpa only [probReal_univ, mul_one] using h

theorem reservedScalarTreeValue_forkV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U))) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q (.fork T U) L x =
      reservedScalarTreeValueV5 D g Q T (reservedScalarLeftLeavesV5 L) x *
        reservedScalarTreeValueV5 D g Q U (reservedScalarRightLeavesV5 L) x := by
  let _ := probTreeV5 rows D clock mass g Q top mono U (fun _ => x)
  let _ := probTreeV5 rows D clock mass g Q top mono T (fun _ => x)
  unfold reservedScalarTreeValueV5
  simp only [treeContinuation]
  simp_rw [spinProduct_fork]
  exact integral_prod_mul _ _

theorem reservedScalarBounded_integrableV5 {A : Type} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {F : A → ℝ} (hmeas : Measurable F) (hb : ∀ y, |F y| ≤ 1) :
    Integrable F P := by
  apply (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
  exact .of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y

theorem reservedScalarProbability_integral_bindV5 {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) [IsProbabilityMeasure P] (K : A → Measure B) (hK : Measurable K)
    (pK : ∀ x, IsProbabilityMeasure (K x)) (F : B → ℝ) (hF : Measurable F)
    (bounded : ∀ z, |F z| ≤ 1) :
    (∫ z, F z ∂P.bind K) = ∫ a, ∫ z, F z ∂K a ∂P := by
  let η : Kernel A B := ⟨K, hK⟩
  let κ : Kernel Unit A := Kernel.const Unit P
  let _ : IsMarkovKernel η := ⟨pK⟩
  have h := Kernel.integral_comp (η := η) (κ := κ) (a := ())
    (reservedScalarBounded_integrableV5 (P := (η ∘ₖ κ) ()) hF bounded)
  rw [Kernel.comp_apply, show κ () = P from rfl] at h
  exact h

theorem reservedScalarTreeValue_advance_edgeV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q (.advance T) L x =
      ∫ y, reservedScalarTreeValueV5 D g Q T L (y 0)
        ∂edgeEndpoint (responseScalarRow D) g (Q (d+1)) (Q d) (fun _ => x) := by
  let R := responseScalarRow D
  let a := Q (d+1)
  let b := Q d
  let start : Fin 1 → ℝ := fun _ => x
  let P := freshEdge R g a b start
  let field := fun w : VectorBrownianSample 1 => edgeField R a start w b
  let C := treeContinuation R g Q T
  let F := reservedScalarSpinProductV5 T L
  have hab : a ≤ b := mono (Nat.le_succ _)
  have rr := rows 1 R (responseScalarRow_admissibleV5 D clock mass)
  let _ : IsProbabilityMeasure P := rr.2.2.2.2.1 g a b start hab
  have hfield : Measurable field :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  have hC : Measurable C :=
    ((rr.2.2.2.1 d Q T).1).comp (measurable_const.prodMk measurable_id)
  let K := fun w => (C (field w)).map (Prod.mk w)
  have hK : Measurable K := Measure.measurable_of_measurable_coe _ fun s hs => by
    let c : Kernel (VectorBrownianSample 1) (ReservedScalarRecordsV5 T) := ⟨C ∘ field, hC.comp hfield⟩
    have cFinite (w : VectorBrownianSample 1) : IsFiniteMeasure (c w) := by
      change IsFiniteMeasure (C (field w))
      let _ := probTreeV5 rows D clock mass g Q top mono T (field w)
      infer_instance
    have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := c) hs cFinite
    change Measurable (fun w => C (field w) (Prod.mk w ⁻¹' s)) at h
    have he (w : VectorBrownianSample 1) : (K w) s = C (field w) (Prod.mk w ⁻¹' s) :=
      Measure.map_apply measurable_prodMk_left hs
    simp_rw [he]
    exact h
  have pK (w : VectorBrownianSample 1) : IsProbabilityMeasure (K w) := by
    let _ := probTreeV5 rows D clock mass g Q top mono T (field w)
    exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  have hpay : Measurable (fun y : VectorBrownianSample 1 × ReservedScalarRecordsV5 T => F y.2) :=
    (reservedScalarSpinProduct_measurableV5 T L).comp measurable_snd
  have hBind := reservedScalarProbability_integral_bindV5 P K hK pK _ hpay
    (fun y => (reservedScalarSpinProduct_absV5 T L y.2).le)
  have hF : Measurable F := reservedScalarSpinProduct_measurableV5 T L
  have hfix (w : VectorBrownianSample 1) : field w = fun _ : Fin 1 => field w 0 :=
    funext fun i => congrArg (field w) (Subsingleton.elim i 0)
  have hInt (w : VectorBrownianSample 1) :
      (∫ y, F y.2 ∂K w) = reservedScalarTreeValueV5 D g Q T L (field w 0) := by
    rw [show K w = (C (field w)).map (Prod.mk w) from rfl,
      integral_map measurable_prodMk_left.aemeasurable hpay.aestronglyMeasurable]
    change (∫ y, F y ∂C (field w)) = _
    rw [hfix w]
    rfl
  calc
    _ = ∫ w, ∫ y, F y.2 ∂K w ∂P := hBind
    _ = ∫ w, reservedScalarTreeValueV5 D g Q T L (field w 0) ∂P := integral_congr_ae (.of_forall hInt)
    _ = _ := by
      have hnext : Measurable (reservedScalarTreeValueV5 D g Q T L) :=
        (hF.stronglyMeasurable.integral_kernel (κ := ⟨fun x => C (fun _ => x),
          hC.comp (Measurable.of_eval fun _ => measurable_id)⟩)).measurable
      exact (integral_map hfield.aemeasurable
        (hnext.comp (measurable_pi_apply 0)).aestronglyMeasurable).symm

theorem reservedScalarTreeValue_advanceV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q (.advance T) L x =
      scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D)
        (Q (d+1)) (Q d) (mono (Nat.le_succ _)) (reservedScalarTreeValueV5 D g Q T L) x := by
  let R := responseScalarRow D
  let a := Q (d+1)
  let b := Q d
  let C := treeContinuation R g Q T
  let F := reservedScalarSpinProductV5 T L
  let next := reservedScalarTreeValueV5 D g Q T L
  have hab : a ≤ b := mono (Nat.le_succ _)
  have rr := rows 1 R (responseScalarRow_admissibleV5 D clock mass)
  have hC : Measurable C :=
    ((rr.2.2.2.1 d Q T).1).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := reservedScalarSpinProduct_measurableV5 T L
  have hnext : Measurable next :=
    (hF.stronglyMeasurable.integral_kernel (κ := ⟨fun x => C (fun _ => x),
      hC.comp (Measurable.of_eval fun _ => measurable_id)⟩)).measurable
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  have βne : β ≠ 0 := Real.sqrt_ne_zero'.mpr clock.2.2.1
  let endpoint := fun W : C(Level, ℝ) => parisiPhysicalRestartEndpoint β μ a b hab (x,W)
  have hEnd : Measurable endpoint :=
    (measurable_parisiPhysicalRestartEndpoint β βne μ a b hab).comp
      (measurable_const.prodMk measurable_id)
  rw [reservedScalarTreeValue_advance_edgeV5 rows D clock mass g Q top mono T L x]
  calc
    _ = ∫ z, next z ∂(edgeEndpoint R g a b (fun _ => x)).map (fun y => y 0) :=
      (integral_map (measurable_pi_apply 0).aemeasurable hnext.aestronglyMeasurable).symm
    _ = ∫ z, next z ∂(scalarTransitionKernel β μ a b hab x) := by
      rw [responseScalarEdgeEndpoint_eq_nativeV5 D clock mass g a b hab x]
    _ = _ := by
      rw [scalarTransitionKernel, independentNoiseKernel_apply _ _
        (measurable_parisiPhysicalRestartEndpoint β βne μ a b hab),
        integral_map hEnd.aemeasurable hnext.aestronglyMeasurable]
      rfl

end SKUpper
