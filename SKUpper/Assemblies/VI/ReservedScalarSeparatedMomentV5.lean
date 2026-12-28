module
public import SKUpper.Assemblies.VI.ReservedScalarTreeRegularityV5
public import SKUpper.Statements.VI.ReservedScalarSeparatedMomentV5
public import SKUpper.Assemblies.III.ScalarColumnFlowBasics
public import SKUpper.Native.Scalar

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon Set Filter
open scoped NNReal Classical
namespace SKUpper

private def pairLeaves {A : Type} (P : List (A × A)) : List A :=
  P.flatMap fun p => [p.1,p.2]

private theorem pairLeaves_length {A : Type} (P : List (A × A)) :
    (pairLeaves P).length = 2*P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change (p.1 :: p.2 :: pairLeaves P).length = _
    simp only [List.length_cons, ih]
    omega

private def forkConfined {A B : Type} (p : (A ⊕ B) × (A ⊕ B)) : Prop :=
  match p with
  | (.inl _, .inl _) | (.inr _, .inr _) => True
  | (_, _) => False

private def pairsLeft {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B))) : List (A × A) :=
  P.filterMap (fun p => match p with | (.inl a, .inl b) => some (a,b) | (_, _) => none)

private def pairsRight {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B))) : List (B × B) :=
  P.filterMap (fun p => match p with | (.inr a, .inr b) => some (a,b) | (_, _) => none)

private theorem pairLeaves_left {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B)))
    (h : ∀ p ∈ P, forkConfined p) :
    reservedScalarLeftLeavesV5 (pairLeaves P) = pairLeaves (pairsLeft P) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have ht := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hp := h p (List.mem_cons_self)
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [forkConfined] at hp
    · change _ :: _ :: reservedScalarLeftLeavesV5 (pairLeaves P) = _ :: _ :: pairLeaves (pairsLeft P)
      rw [ht]
    · exact ht

private theorem pairLeaves_right {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B)))
    (h : ∀ p ∈ P, forkConfined p) :
    reservedScalarRightLeavesV5 (pairLeaves P) = pairLeaves (pairsRight P) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have ht := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hp := h p (List.mem_cons_self)
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [forkConfined] at hp
    · exact ht
    · change _ :: _ :: reservedScalarRightLeavesV5 (pairLeaves P) = _ :: _ :: pairLeaves (pairsRight P)
      rw [ht]

private theorem mem_pairsLeft {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B))) (p : A × A)
    (h : p ∈ pairsLeft P) : (Sum.inl p.1, Sum.inl p.2) ∈ P := by
  obtain ⟨⟨a,b⟩, hm, he⟩ := List.mem_filterMap.mp h
  cases a <;> cases b <;> simp_all
  cases he
  exact hm

private theorem mem_pairsRight {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B))) (p : B × B)
    (h : p ∈ pairsRight P) : (Sum.inr p.1, Sum.inr p.2) ∈ P := by
  obtain ⟨⟨a,b⟩, hm, he⟩ := List.mem_filterMap.mp h
  cases a <;> cases b <;> simp_all
  cases he
  exact hm

private theorem commonIndex_leV5 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : observationCommonLevel T a b ≤ d := by
  induction T with
  | leaf => exact Nat.zero_le _
  | advance T ih => exact (ih a b).trans (Nat.le_succ _)
  | fork T U ihT ihU =>
    rcases a with a | a <;> rcases b with b | b
    · exact ihT a b
    · exact le_rfl
    · exact le_rfl
    · exact ihU a b

private def scalarRootPrefix (D : Trial) (g : Couplings 1) (a : Level) : Measure (Fin 1 → ℝ) :=
  edgeEndpoint (responseScalarRow D) g 0 a 0

private def scalarRootReadout (D : Trial) (g : Couplings 1) (Q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) : ℝ :=
  ∫ x, |reservedScalarTreeValueV5 D g Q T L (x 0)| ∂scalarRootPrefix D g (Q d)

private theorem scalarEdgeProbV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : Fin 1 → ℝ) :
    IsProbabilityMeasure (edgeEndpoint (responseScalarRow D) g a b x) := by
  let R := responseScalarRow D
  let _ := (rows 1 R (responseScalarRow_admissibleV5 D clock mass)).2.2.2.2.1 g a b x hab
  have h : Measurable (fun w : VectorBrownianSample 1 => edgeField R a x w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

private theorem rootReadout_advanceV5 (rows : RowKernelStatement) (semi : RowSemigroupStatement)
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    scalarRootReadout D g Q (.advance T) L ≤ scalarRootReadout D g Q T L := by
  let R := responseScalarRow D
  let a := Q (d+1)
  let b := Q d
  let P := scalarRootPrefix D g a
  let Va := reservedScalarTreeValueV5 D g Q (.advance T) L
  let Vb := reservedScalarTreeValueV5 D g Q T L
  let pay := fun y : Fin 1 → ℝ => |Vb (y 0)|
  let K := edgeEndpoint R g a b
  have hab : a ≤ b := mono (Nat.le_succ _)
  have hR := responseScalarRow_admissibleV5 D clock mass
  let _ : IsProbabilityMeasure P := scalarEdgeProbV5 rows D clock mass g 0 a a.property.1 0
  have pK (x : Fin 1 → ℝ) : IsProbabilityMeasure (K x) := scalarEdgeProbV5 rows D clock mass g a b hab x
  have hK : Measurable K := (Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
    (show Measurable (fun x : Fin 1 → ℝ => (g,a,b,x)) by fun_prop)
  have ha := (reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono (.advance T) L).1
  have hb := (reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono T L).1
  have payM : Measurable pay := (hb.continuous.measurable.comp (measurable_pi_apply 0)).abs
  have payB (y : Fin 1 → ℝ) : |pay y| ≤ 1 := by
    simpa only [pay, abs_abs] using reservedScalarTreeValue_absV5 rows D clock mass g Q top mono T L (y 0)
  let cost := fun x => ∫ y, pay y ∂K x
  have costM : Measurable cost :=
    (payM.stronglyMeasurable.integral_kernel (κ := ⟨K,hK⟩)).measurable
  have costB (x : Fin 1 → ℝ) : |cost x| ≤ 1 := by
    let _ := pK x
    have h := norm_integral_le_of_norm_le_const (μ := K x) (f := pay) (C := (1 : ℝ))
      (.of_forall fun y => by simpa only [Real.norm_eq_abs] using payB y)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  have lhsInt : Integrable (fun x => |Va (x 0)|) P :=
    reservedScalarBounded_integrableV5 (ha.continuous.measurable.comp (measurable_pi_apply 0)).abs
      (fun x => by simpa only [abs_abs] using
        reservedScalarTreeValue_absV5 rows D clock mass g Q top mono (.advance T) L (x 0))
  have rhsInt : Integrable cost P := reservedScalarBounded_integrableV5 costM costB
  have comparison (x : Fin 1 → ℝ) : |Va (x 0)| ≤ cost x := by
    have he := reservedScalarTreeValue_advance_edgeV5 rows D clock mass g Q top mono T L (x 0)
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    rw [hx] at he
    change Va (x 0) = ∫ y, Vb (y 0) ∂K x at he
    rw [he]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (f := fun y : Fin 1 → ℝ => Vb (y 0)) (μ := K x))
  have hbind := reservedScalarProbability_integral_bindV5 P K hK pK pay payM payB
  have he : P.bind K = scalarRootPrefix D g b := (semi 1 R hR g 0 a b 0 a.property.1 hab).2
  change (∫ x, |Va (x 0)| ∂P) ≤ _
  exact (integral_mono lhsInt rhsInt comparison).trans_eq (by rw [← hbind, he]; rfl)

private theorem rootReadout_integrableV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    Integrable (fun x => |reservedScalarTreeValueV5 D g Q T L (x 0)|)
      (scalarRootPrefix D g (Q d)) := by
  let _ : IsProbabilityMeasure (scalarRootPrefix D g (Q d)) :=
    scalarEdgeProbV5 rows D clock mass g 0 (Q d) (Q d).property.1 0
  have h := (reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono T L).1
  exact reservedScalarBounded_integrableV5 (h.continuous.measurable.comp (measurable_pi_apply 0)).abs
    (fun x => by simpa only [abs_abs] using
      reservedScalarTreeValue_absV5 rows D clock mass g Q top mono T L (x 0))

private theorem rootReadout_fork_leV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U))) :
    scalarRootReadout D g Q (.fork T U) L ≤ scalarRootReadout D g Q T (reservedScalarLeftLeavesV5 L) ∧
      scalarRootReadout D g Q (.fork T U) L ≤ scalarRootReadout D g Q U (reservedScalarRightLeavesV5 L) := by
  have hL := rootReadout_integrableV5 rows D clock mass g Q top mono T (reservedScalarLeftLeavesV5 L)
  have hR := rootReadout_integrableV5 rows D clock mass g Q top mono U (reservedScalarRightLeavesV5 L)
  have hF := rootReadout_integrableV5 rows D clock mass g Q top mono (.fork T U) L
  constructor
  · refine integral_mono hF hL (fun x => ?_)
    rw [reservedScalarTreeValue_forkV5 rows D clock mass g Q top mono T U L, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (reservedScalarTreeValue_absV5 rows D clock mass g Q top mono U _ _)
  · refine integral_mono hF hR (fun x => ?_)
    rw [reservedScalarTreeValue_forkV5 rows D clock mass g Q top mono T U L, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (reservedScalarTreeValue_absV5 rows D clock mass g Q top mono T _ _)

private def scalarTreeCost (D : Trial) : ℝ :=
  (6*Real.exp (scalarSpeed D))^2 * (2*scalarSpeed D + 2*(scalarSpeed D)^2)

private theorem rootReadout_oddForkV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U)))
    (hLen : L.length ≤ 6)
    (parityLeft : (-1 : ℝ)^(reservedScalarLeftLeavesV5 L).length = -1)
    (parityRight : (-1 : ℝ)^(reservedScalarRightLeavesV5 L).length = -1) :
    scalarRootReadout D g Q (.fork T U) L ≤ scalarTreeCost D * (Q d : ℝ) := by
  let β := Real.sqrt (scalarSpeed D)
  let P := reservedScalarLeftLeavesV5 L
  let S := reservedScalarRightLeavesV5 L
  let F := reservedScalarTreeValueV5 D g Q T P
  let G := reservedScalarTreeValueV5 D g Q U S
  let C : ℝ≥0 := 6 * reservedScalarFlowGainV5 β 1
  obtain ⟨hF, eF⟩ := reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono T P
  obtain ⟨hG, eG⟩ := reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono U S
  have hold (n : ℕ) (hn : n ≤ 6) : (n : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q d : ℝ)) ≤ C := by
    have hg : (reservedScalarFlowGainV5 β (1-(Q d : ℝ)) : ℝ) ≤ reservedScalarFlowGainV5 β 1 := by
      rw [reservedScalarFlowGainV5_coe, reservedScalarFlowGainV5_coe]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (Q d).property.1) (sq_nonneg _))
    change (↑((n : ℝ≥0) * reservedScalarFlowGainV5 β (1-(Q d : ℝ))) : ℝ) ≤ (C : ℝ)
    have hN : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    simp only [C, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
    exact mul_le_mul hN hg (reservedScalarFlowGainV5 β (1-(Q d : ℝ))).coe_nonneg (by norm_num)
  have hp : P.length ≤ 6 := by
    dsimp only [P]
    have hl := reservedScalarLeaves_lengthV5 L
    omega
  have hs : S.length ≤ 6 := by
    dsimp only [S]
    have hl := reservedScalarLeaves_lengthV5 L
    omega
  have oF : Function.Odd F := fun x => by simpa only [P, parityLeft, neg_one_mul] using eF x
  have oG : Function.Odd G := fun x => by simpa only [S, parityRight, neg_one_mul] using eG x
  have gain := (reservedScalarResponseRootForkBoundV5 D clock mass g (Q d) F G
    (hF.weaken (hold P.length hp)) (hG.weaken (hold S.length hs)) oF oG).2
  have c : (C : ℝ) = 6*Real.exp (scalarSpeed D) := by
    simp [C, reservedScalarFlowGainV5_coe, β, Real.sq_sqrt clock.2.2.1.le]
  change (∫ x, |F (x 0) * G (x 0)| ∂scalarRootPrefix D g (Q d)) ≤ _ at gain
  unfold scalarRootReadout
  simp_rw [reservedScalarTreeValue_forkV5 rows D clock mass g Q top mono T U L]
  apply gain.trans_eq
  rw [c]
  unfold scalarTreeCost
  ring

private theorem rootReadout_separatedV5 (rows : RowKernelStatement) (semi : RowSemigroupStatement)
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    ∀ (a b : SpinAddress T), a ≠ b → ∀ P : List (SpinAddress T × SpinAddress T), P.length ≤ 2 →
      (∀ e ∈ P, Q (observationCommonLevel T a b) < Q (observationCommonLevel T e.1 e.2)) →
      scalarRootReadout D g Q T (a :: b :: pairLeaves P) ≤
        scalarTreeCost D * (Q (observationCommonLevel T a b) : ℝ) := by
  induction T with
  | leaf =>
    intro a b ne
    exact (ne (Subsingleton.elim a b)).elim
  | @advance d T ih =>
    intro a b ne P length later
    exact (rootReadout_advanceV5 rows semi D clock mass g Q top mono T
      (a :: b :: pairLeaves P)).trans (ih a b ne P length later)
  | @fork d T U ihT ihU =>
    intro a b ne P length later
    let meet := Q (observationCommonLevel (.fork T U) a b)
    have hMeet : Q d ≤ meet := mono (commonIndex_leV5 (.fork T U) a b)
    have confined (p : SpinAddress (.fork T U) × SpinAddress (.fork T U)) (hp : p ∈ P) :
        forkConfined p := by
      have h := later p hp
      rcases p with ⟨u,v⟩
      rcases u with u | u <;> rcases v with v | v
      · trivial
      · exact (not_lt_of_ge hMeet h).elim
      · exact (not_lt_of_ge hMeet h).elim
      · trivial
    have left := pairLeaves_left P confined
    have right := pairLeaves_right P confined
    have lc : (pairsLeft P).length ≤ 2 := (List.length_filterMap_le _ _).trans length
    have rc : (pairsRight P).length ≤ 2 := (List.length_filterMap_le _ _).trans length
    have liftLeft (p : SpinAddress T × SpinAddress T) (hp : p ∈ pairsLeft P) :
        meet < Q (observationCommonLevel T p.1 p.2) := later _ (mem_pairsLeft P p hp)
    have liftRight (p : SpinAddress U × SpinAddress U) (hp : p ∈ pairsRight P) :
        meet < Q (observationCommonLevel U p.1 p.2) := later _ (mem_pairsRight P p hp)
    have oddPrefix {Z : Type} (x : Z) (P : List (Z × Z)) :
        (-1 : ℝ)^(x :: pairLeaves P).length = -1 := by
      rw [List.length_cons, pairLeaves_length, pow_succ, pow_mul]
      norm_num
    rcases a with a | a <;> rcases b with b | b
    · let L : List (SpinAddress (.fork T U)) := Sum.inl a :: Sum.inl b :: pairLeaves P
      have h := (rootReadout_fork_leV5 rows D clock mass g Q top mono T U L).1
      change scalarRootReadout D g Q (.fork T U) L ≤
        scalarRootReadout D g Q T (a :: b :: reservedScalarLeftLeavesV5 (pairLeaves P)) at h
      rw [left] at h
      exact h.trans (ihT a b (fun e => ne (congrArg Sum.inl e)) (pairsLeft P) lc liftLeft)
    · let L : List (SpinAddress (.fork T U)) := Sum.inl a :: Sum.inr b :: pairLeaves P
      change scalarRootReadout D g Q (.fork T U) L ≤ scalarTreeCost D * (Q d : ℝ)
      apply rootReadout_oddForkV5 rows D clock mass g Q top mono T U L
      · dsimp only [L]
        simp only [List.length_cons, pairLeaves_length]
        omega
      · change (-1 : ℝ)^(a :: reservedScalarLeftLeavesV5 (pairLeaves P)).length = -1
        rw [left]
        exact oddPrefix a (pairsLeft P)
      · change (-1 : ℝ)^(b :: reservedScalarRightLeavesV5 (pairLeaves P)).length = -1
        rw [right]
        exact oddPrefix b (pairsRight P)
    · let L : List (SpinAddress (.fork T U)) := Sum.inr a :: Sum.inl b :: pairLeaves P
      change scalarRootReadout D g Q (.fork T U) L ≤ scalarTreeCost D * (Q d : ℝ)
      apply rootReadout_oddForkV5 rows D clock mass g Q top mono T U L
      · dsimp only [L]
        simp only [List.length_cons, pairLeaves_length]
        omega
      · change (-1 : ℝ)^(b :: reservedScalarLeftLeavesV5 (pairLeaves P)).length = -1
        rw [left]
        exact oddPrefix b (pairsLeft P)
      · change (-1 : ℝ)^(a :: reservedScalarRightLeavesV5 (pairLeaves P)).length = -1
        rw [right]
        exact oddPrefix a (pairsRight P)
    · let L : List (SpinAddress (.fork T U)) := Sum.inr a :: Sum.inr b :: pairLeaves P
      have h := (rootReadout_fork_leV5 rows D clock mass g Q top mono T U L).2
      change scalarRootReadout D g Q (.fork T U) L ≤
        scalarRootReadout D g Q U (a :: b :: reservedScalarRightLeavesV5 (pairLeaves P)) at h
      rw [right] at h
      exact h.trans (ihU a b (fun e => ne (congrArg Sum.inr e)) (pairsRight P) rc liftRight)

private theorem commonIndex_selfV5 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) : observationCommonLevel T a a = 0 := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a
  | fork T U ihT ihU =>
    rcases a with a | a
    · exact ihT a
    · exact ihU a

private theorem root_couplingsV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    rowRoot (responseScalarRow D) = Measure.dirac 0 := by
  have zero (g : Couplings 1) : g = 0 := by
    funext e
    exact ((ne_of_lt e.property) (Subsingleton.elim _ _)).elim
  let P := rowRoot (responseScalarRow D)
  let _ : IsProbabilityMeasure P := (rows 1 (responseScalarRow D)
    (responseScalarRow_admissibleV5 D clock mass)).1
  apply Measure.ext
  intro V hV
  by_cases h : (0 : Couplings 1) ∈ V
  · have he : V = univ := by ext g; simpa only [zero g, mem_univ, iff_true] using h
    change P V = _
    simp [he]
  · have he : V = ∅ := by ext g; simpa only [zero g, mem_empty_iff_false, iff_false] using h
    rw [he, measure_empty, measure_empty]

private theorem spinProduct_pairs {d : ℕ} (T : FiniteTerminalGenealogy d)
    (P : List (SpinAddress T × SpinAddress T)) (z : ReservedScalarRecordsV5 T) :
    reservedScalarSpinProductV5 T (pairLeaves P) z =
      (P.map fun p => Paper.spinSign ((spinAt p.1 z : Configuration 1) 0) *
        Paper.spinSign ((spinAt p.2 z : Configuration 1) 0)).prod := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change Paper.spinSign ((spinAt p.1 z : Configuration 1) 0) *
      (Paper.spinSign ((spinAt p.2 z : Configuration 1) 0) *
        reservedScalarSpinProductV5 T (pairLeaves P) z) = _
    rw [ih, ← mul_assoc]
    rfl

private theorem scalarPairMoment_treeValueV5 (rows : RowKernelStatement) (D : Trial)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (Y : ConnectedSummand H) (a b : Fin k)
    (F : Finset (Fin 3)) (j : Fin 3) (hj : j ∈ F) :
    let G := Y.history.original
    let A := fun r : Fin 3 => let p := Y.pair a b r; (G.labels p.1,G.labels p.2)
    scalarPairMoment D Y a b F =
      reservedScalarTreeValueV5 D 0 (varianceMap D ∘ G.level) G.tree
        ((A j).1 :: (A j).2 :: pairLeaves ((F.erase j).toList.map A)) 0 := by
  let G := Y.history.original
  let A := fun r : Fin 3 => let p := Y.pair a b r; (G.labels p.1,G.labels p.2)
  let Q := varianceMap D ∘ G.level
  let R := responseScalarRow D
  let C := fun g => (treeContinuation R g Q G.tree 0).map (fun y => (g,y))
  let Z := fun z : Couplings 1 × ReservedScalarRecordsV5 G.tree => ∏ i ∈ F,
    Paper.spinSign ((spinAt (A i).1 z.2 : Configuration 1) 0) *
      Paper.spinSign ((spinAt (A i).2 z.2 : Configuration 1) 0)
  have hZ : Measurable Z := Finset.measurable_prod F (fun i _ =>
    (((measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      (measurable_observationLeafSpin G.tree (A i).1)).comp measurable_snd).mul
     (((measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      (measurable_observationLeafSpin G.tree (A i).2)).comp measurable_snd))
  have hR := responseScalarRow_admissibleV5 D clock mass
  have hC : Measurable C := Measure.measurable_of_measurable_coe _ fun S hS => by
    let K₀ : Kernel (Couplings 1) (ReservedScalarRecordsV5 G.tree) := ⟨
      fun g => treeContinuation R g Q G.tree 0,
      ((rows 1 R hR).2.2.2.1 G.depth Q G.tree).1.comp (measurable_id.prodMk measurable_const)⟩
    have hTop : Q 0 = 1 := by change varianceMap D (G.level 0) = 1; rw [G.schedule.2.1, clock.2.2.2.2.2.2.1]
    have hMono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
    have fin (g : Couplings 1) : IsFiniteMeasure (K₀ g) := by
      let _ := ((rows 1 R hR).2.2.2.1 G.depth Q G.tree).2 hTop hMono g 0
      change IsFiniteMeasure (treeContinuation R g Q G.tree 0)
      infer_instance
    have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := K₀) hS fin
    have he (g : Couplings 1) : (C g) S = (K₀ g) (Prod.mk g ⁻¹' S) :=
      Measure.map_apply measurable_prodMk_left hS
    simp_rw [he]
    exact h
  change (∫ z, Z z ∂(rowRoot R).bind C) = _
  rw [root_couplingsV5 rows D clock mass, Measure.dirac_bind hC]
  rw [show C 0 = (treeContinuation R 0 Q G.tree 0).map (Prod.mk 0) from rfl,
    integral_map measurable_prodMk_left.aemeasurable hZ.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun z => by
    let f := fun i : Fin 3 => Paper.spinSign ((spinAt (A i).1 z : Configuration 1) 0) *
      Paper.spinSign ((spinAt (A i).2 z : Configuration 1) 0)
    change (∏ i ∈ F, f i) = reservedScalarSpinProductV5 G.tree
      (pairLeaves (A j :: (F.erase j).toList.map A)) z
    rw [spinProduct_pairs]
    simp only [List.map_cons, List.prod_cons, List.map_map]
    change F.prod f = f j * ((F.erase j).toList.map f).prod
    rw [← List.prod_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset]
    exact (Finset.mul_prod_erase _ _ hj).symm

theorem reservedScalarSeparatedMomentV5
    (rows : RowKernelStatement) (semi : RowSemigroupStatement) :
    ReservedScalarSeparatedMomentV5Statement := by
  intro β hβ
  let C := (6*Real.exp (β^2))^2 * (2*β^2 + 2*β^4)
  have hC : 0 ≤ C := by positivity
  refine ⟨1+C, by linarith, ?_⟩
  intro D eqβ hN clock mass k H Y a b F j hj
  dsimp only
  intro later
  let G := Y.history.original
  let Q := varianceMap D ∘ G.level
  let A := fun r : Fin 3 => let p := Y.pair a b r; (G.labels p.1,G.labels p.2)
  let P := (F.erase j).toList.map A
  let u := (A j).1
  let v := (A j).2
  have top : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, clock.2.2.2.2.2.2.1]
  have zero : Q G.depth = 0 := by
    change varianceMap D (G.level G.depth) = 0
    rw [G.schedule.2.2, clock.2.2.2.2.2.1]
  have mono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
  change |scalarPairMoment D Y a b F| ≤ (1+C) * (Q (observationCommonLevel G.tree u v) : ℝ)
  rw [scalarPairMoment_treeValueV5 rows D clock mass Y a b F j hj]
  change |reservedScalarTreeValueV5 D 0 Q G.tree (u::v::pairLeaves P) 0| ≤ _
  by_cases eq : u = v
  · have qOne : Q (observationCommonLevel G.tree u v) = 1 := by
      rw [eq, commonIndex_selfV5, top]
    have realOne : (Q (observationCommonLevel G.tree u v) : ℝ) = 1 :=
      congrArg (fun t : Level => (t : ℝ)) qOne
    rw [realOne, mul_one]
    exact (reservedScalarTreeValue_absV5 rows D clock mass 0 Q top mono G.tree _ 0).trans (by linarith)
  have count : P.length ≤ 2 := by
    have hc : F.card ≤ 3 := by simpa using F.card_le_univ
    simp only [P, List.length_map, Finset.length_toList, Finset.card_erase_of_mem hj]
    omega
  have late (e : SpinAddress G.tree × SpinAddress G.tree) (he : e ∈ P) :
      Q (observationCommonLevel G.tree u v) < Q (observationCommonLevel G.tree e.1 e.2) := by
    obtain ⟨i, hin, rfl⟩ := List.mem_map.mp he
    have hi := Finset.mem_erase.mp (Finset.mem_toList.mp hin)
    exact clock.2.2.2.2.1 (later i hi.2 hi.1)
  have h := rootReadout_separatedV5 rows semi D clock mass 0 Q top mono G.tree u v eq P count late
  have hDirac : scalarRootPrefix D 0 (Q G.depth) = Measure.dirac 0 := by
    unfold scalarRootPrefix
    rw [zero, Marked.edgeEndpoint_self]
  unfold scalarRootReadout at h
  rw [hDirac, integral_dirac] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Q (observationCommonLevel G.tree u v)).property.1
  have hd : scalarSpeed D ≤ β^2 := by
    simpa only [eqβ] using (scalarColumnSpeed_mem_Icc D hN).2
  have hd₀ : 0 ≤ scalarSpeed D := clock.2.2.1.le
  have hs : (scalarSpeed D)^2 ≤ β^4 := by
    have hh := (sq_le_sq₀ hd₀ (sq_nonneg β)).2 hd
    nlinarith
  have cost : scalarTreeCost D ≤ C := by
    unfold scalarTreeCost C
    apply mul_le_mul
    · exact (sq_le_sq₀ (by positivity) (by positivity)).2
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by norm_num))
    · linarith
    · positivity
    · positivity
  linarith

theorem reservedScalarSeparatedMomentV5_of_deps
    (_state : ScalarStateNativeStatement) (_jets : ScalarJetsNativeStatement)
    (rows : RowKernelStatement) (semi : RowSemigroupStatement) :
    ReservedScalarSeparatedMomentV5Statement :=
  reservedScalarSeparatedMomentV5 rows semi

end SKUpper
