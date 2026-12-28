module
public import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
public import SKUpper.Assemblies.VI.ReservedScalarTreeRegularityV5
public import SKUpper.Marked.NativeScheduledRowKernels
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open FiniteTerminalGenealogy
open FiniteCascadeGenealogy
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route

set_option maxHeartbeats 1800000

abbrev paidSameTreeV1 : FiniteTerminalGenealogy 4 :=
  .advance (.fork
    (.advance (.fork
      (.advance (.fork (.advance .leaf) (.fork (.advance .leaf) (.advance .leaf))))
      (.advance (.advance .leaf))))
    (.fork (.advance (.advance (.advance .leaf))) (.advance (.advance (.advance .leaf)))))

def paidSameLabelsV1 : Fin 6 ≃ SpinAddress paidSameTreeV1 where
  toFun i :=
    if i = 0 then .inl (.inl (.inl ())) else
    if i = 1 then .inl (.inr ()) else
    if i = 2 then .inr (.inl ()) else
    if i = 3 then .inr (.inr ()) else
    if i = 4 then .inl (.inl (.inr (.inl ()))) else .inl (.inl (.inr (.inr ())))
  invFun
    | .inl (.inl (.inl _)) => 0
    | .inl (.inr _) => 1
    | .inr (.inl _) => 2
    | .inr (.inr _) => 3
    | .inl (.inl (.inr (.inl _))) => 4
    | .inl (.inl (.inr (.inr _))) => 5
  left_inv i := by fin_cases i <;> decide
  right_inv a := by
    rcases a with ((u | (u | u)) | u) | (u | u) <;> cases u <;> rfl

def paidSameLevelsV1 (q p u : Level) : ℕ → Level
  | 0 => 1
  | 1 => u
  | 2 => p
  | 3 => q
  | _ => 0

theorem paidSameLevelsV1_antitone {q p u : Level} (hqp : q ≤ p) (hpu : p ≤ u) :
    Antitone (paidSameLevelsV1 q p u) := by
  apply antitone_nat_of_succ_le
  intro n
  rcases n with _ | _ | _ | _ | n
  · exact u.property.2
  · exact hpu
  · exact hqp
  · exact q.property.1
  · exact le_rfl

def paidSameOriginalV1 (q p u : Level) (hqp : q ≤ p) (hpu : p ≤ u) :
    OriginalTree 6 :=
  ⟨4, paidSameTreeV1, paidSameLevelsV1 q p u,
    ⟨paidSameLevelsV1_antitone hqp hpu,rfl,rfl⟩, paidSameLabelsV1⟩

def paidSamePairsV1 : Fin 3 → Fin 6 × Fin 6 := ![(0,1),(0,1),(4,5)]

private def scalarClockOriginal {k : ℕ} (D : Trial) (hVar : Monotone (varianceMap D))
    (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    (G : OriginalTree k) : OriginalTree k where
  depth := G.depth
  tree := G.tree
  level := varianceMap D ∘ G.level
  schedule := ⟨hVar.comp_antitone G.schedule.1,by simp [G.schedule.2.1,one],
    by simp [G.schedule.2.2,zero]⟩
  labels := G.labels

private def namedSpinRead {m k : ℕ} (G : OriginalTree k) :
    Marked.RawSample m G.tree → Fin k → Configuration m := fun z i =>
  spinAt (E := VectorBrownianSample m) (G.labels i) z.2

private theorem measurable_namedSpinRead {m k : ℕ} (G : OriginalTree k) :
    Measurable (namedSpinRead (m := m) G) :=
  Measurable.of_eval fun i => (measurable_observationLeafSpin _ (G.labels i)).comp measurable_snd

private def namedPairTest {k : ℕ} (pair : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3))
    (spins : Fin k → Configuration 1) : ℝ :=
  ∏ b ∈ B, Paper.spinSign (spins (pair b).1 0) * Paper.spinSign (spins (pair b).2 0)

private theorem measurable_namedPairTest {k : ℕ} (pair : Fin 3 → Fin k × Fin k)
    (B : Finset (Fin 3)) : Measurable (namedPairTest pair B) :=
  Finset.measurable_prod _ fun b _ =>
    ((measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      (measurable_pi_apply (pair b).1)).mul
      ((measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
        (measurable_pi_apply (pair b).2))

theorem reservedPaidSameScalarMoment_eq_scheduleV1
    {D : Trial} (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {H : HistoryTree 4} (X : ConnectedSummand H) (e : Fin 6 ≃ Fin X.arity)
    {q p u : Level} (hqp : q ≤ p) (hpu : p ≤ u)
    (h0 : X.original 0 = e 0) (h1 : X.original 1 = e 1)
    (hF : X.first = (e 0,e 1)) (hS : X.second = (e 4,e 5))
    (meets : ∀ i j, pairMeet X.history.original (e i,e j) =
      pairMeet (paidSameOriginalV1 q p u hqp hpu) (i,j))
    (B : Finset (Fin 3)) :
    scalarPairMoment D X 0 1 B =
      reservedScalarMomentOnScheduleV5 D paidSameTreeV1 (paidSameLevelsV1 q p u)
        (fun b => (paidSameLabelsV1 (paidSamePairsV1 b).1, paidSameLabelsV1 (paidSamePairsV1 b).2)) B := by
  let G : OriginalTree 6 :=
    { X.history.original with labels := e.trans X.history.original.labels }
  let J := paidSameOriginalV1 q p u hqp hpu
  let A := scalarClockOriginal D hVar zero one G
  let N := scalarClockOriginal D hVar zero one J
  have hM (i j : Fin 6) : meetLevel A.level (A.labels i) (A.labels j) =
      meetLevel N.level (N.labels i) (N.labels j) := by
    change varianceMap D (pairMeet X.history.original (e i,e j)) =
      varianceMap D (pairMeet J (i,j))
    rw [meets]
  have laws : (rawLaw (responseScalarRow D) A.level A.tree).map (namedSpinRead A) =
      (rawLaw (responseScalarRow D) N.level N.tree).map (namedSpinRead N) :=
    Marked.rawSpinLaw_eq_of_sameMeetsV3 (responseScalarRow D) hRow A N hM
  have hPair (b : Fin 3) :
      X.pair 0 1 b = (e (paidSamePairsV1 b).1,e (paidSamePairsV1 b).2) := by
    fin_cases b
    · exact Prod.ext h0 h1
    · exact hF
    · exact hS
  calc
    _ = ∫ z, namedPairTest paidSamePairsV1 B (namedSpinRead A z) ∂rawLaw
        (responseScalarRow D) A.level A.tree := by
      apply integral_congr_ae
      exact .of_forall fun z => Finset.prod_congr rfl fun b _ => by
        change Paper.spinSign (spinAt (E := VectorBrownianSample 1) (X.history.original.labels
          (X.pair 0 1 b).1) z.2 0) *
          Paper.spinSign (spinAt (E := VectorBrownianSample 1) (X.history.original.labels
          (X.pair 0 1 b).2) z.2 0) = _
        rw [hPair b]
        rfl
    _ = ∫ σ, namedPairTest paidSamePairsV1 B σ ∂(rawLaw
        (responseScalarRow D) A.level A.tree).map (namedSpinRead A) :=
      (integral_map (measurable_namedSpinRead A).aemeasurable
        (measurable_namedPairTest _ _).aestronglyMeasurable).symm
    _ = ∫ σ, namedPairTest paidSamePairsV1 B σ ∂(rawLaw
        (responseScalarRow D) N.level N.tree).map (namedSpinRead N) := by rw [laws]
    _ = _ := integral_map (measurable_namedSpinRead N).aemeasurable
      (measurable_namedPairTest _ _).aestronglyMeasurable

abbrev PaidSameSpinReadV1 :=
  (Configuration 1 × (Configuration 1 × Configuration 1)) × Configuration 1

def paidSameSpinReadV1 (z : Marked.RawSample 1 paidSameTreeV1) : PaidSameSpinReadV1 :=
  (spins paidSameTreeV1 z.2).1

def paidSameTerminalV1 (D : Trial) (t : Level) : Kernel (RowEntrance 1) (Configuration 1) :=
  rowGibbsKernel (responseScalarRow D) ∘ₖ scalarAdvance D t 1

private theorem paidScalarAdvance_comp (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) :
    scalarAdvance D b c ∘ₖ scalarAdvance D a b = scalarAdvance D a c :=
  Marked.rowFieldEndpointV3_comp _ hRow _ _ _ (hVar hab) (hVar hbc)

theorem paidSameSpinLawV1 (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D))
    {q p u : Level} (hqp : q ≤ p) (hpu : p ≤ u) :
    (rawLaw (responseScalarRow D) (varianceMap D ∘ paidSameLevelsV1 q p u) paidSameTreeV1).map
      paidSameSpinReadV1 =
    ((((paidSameTerminalV1 D u ×ₖ (paidSameTerminalV1 D u ×ₖ paidSameTerminalV1 D u)) ∘ₖ
      scalarAdvance D p u) ×ₖ paidSameTerminalV1 D p) ∘ₖ scalarAdvance D 0 p)
        ∘ₘ rootEntranceLaw (responseScalarRow D) := by
  let R := responseScalarRow D
  let Q := varianceMap D ∘ paidSameLevelsV1 q p u
  let E := rowScheduleKernel R Q
  have hQ : Antitone Q := hVar.comp_antitone (paidSameLevelsV1_antitone hqp hpu)
  have hE := Subdivision.rowScheduleKernel_markov_admissible R hRow Q hQ
  let _ := rowSpinKernel_markov R Q E hE
    (.fork (.advance (.advance (.advance .leaf))) (.advance (.advance (.advance .leaf))))
  let _ := rowSpinKernel_markov R Q E hE
    (.advance (.fork
      (.advance (.fork (.advance .leaf) (.fork (.advance .leaf) (.advance .leaf))))
      (.advance (.advance .leaf))))
  rw [show paidSameSpinReadV1 =
    Prod.fst ∘ (fun z : Marked.RawSample 1 paidSameTreeV1 => spins paidSameTreeV1 z.2) from rfl,
    ← Measure.map_map measurable_fst ((measurable_spins _).comp measurable_snd),
    rawLaw_map_spins R hRow Q hQ, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq]
  unfold paidSameTreeV1
  rw [rowSpinKernel_advance_fixed R hRow Q hQ, Kernel.fst_comp,
    rowSpinKernel_fork R Q E hE, Kernel.fst_prod]
  dsimp only [E]
  simp only [rowSpinKernel_advance_fixed R hRow Q hQ,
    rowSpinKernel_fork R Q (rowScheduleKernel R Q) hE, rowSpinKernel_leaf]
  change ((((paidSameTerminalV1 D u ×ₖ (paidSameTerminalV1 D u ×ₖ paidSameTerminalV1 D u)) ∘ₖ
      scalarAdvance D p u) ×ₖ (paidSameTerminalV1 D u ∘ₖ scalarAdvance D p u)) ∘ₖ
      scalarAdvance D q p ∘ₖ scalarAdvance D 0 q) ∘ₘ rootEntranceLaw R = _
  have side : paidSameTerminalV1 D u ∘ₖ scalarAdvance D p u = paidSameTerminalV1 D p := by
    rw [paidSameTerminalV1, paidSameTerminalV1, Kernel.comp_assoc,
      paidScalarAdvance_comp D hRow hVar hpu u.property.2]
  rw [side, Kernel.comp_assoc, paidScalarAdvance_comp D hRow hVar q.property.1 hqp]

private theorem paidSameTerminal_markov (D : Trial)
    (hRow : AdmissibleRow (responseScalarRow D)) (hVar : Monotone (varianceMap D)) (t : Level) :
    IsMarkovKernel (paidSameTerminalV1 D t) := by
  let _ := (Marked.normalizedRowLawsV3.1 1 _ hRow).2.2.1
  let _ : IsMarkovKernel (scalarAdvance D t 1) :=
    rowEndpoint_markov _ hRow (hVar t.property.2)
  unfold paidSameTerminalV1
  infer_instance

def paidSameSideLawV1 (D : Trial) (p : Level) :
    Measure (Configuration 1 × RowEntrance 1) :=
  (paidSameTerminalV1 D p ×ₖ Kernel.id) ∘ₘ
    (scalarAdvance D 0 p ∘ₘ rootEntranceLaw (responseScalarRow D))

theorem paidSameSideLaw_probabilityV1 (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D)) (p : Level) :
    IsProbabilityMeasure (paidSameSideLawV1 D p) := by
  let _ := paidSameTerminal_markov D hRow hVar p
  let _ := rootEntranceLaw_probability _ hRow
  let _ : IsMarkovKernel (scalarAdvance D 0 p) :=
    rowEndpoint_markov _ hRow (hVar p.property.1)
  unfold paidSameSideLawV1
  infer_instance

def paidSameChildrenV1 (D : Trial) (u : Level) :
    Kernel (RowEntrance 1) (Configuration 1 × (Configuration 1 × Configuration 1)) :=
  paidSameTerminalV1 D u ×ₖ (paidSameTerminalV1 D u ×ₖ paidSameTerminalV1 D u)

private theorem measurable_paidSameSpinReadV1 : Measurable paidSameSpinReadV1 := by
  let G := paidSameOriginalV1 0 0 0 le_rfl le_rfl
  let rearrange : (Fin 6 → Configuration 1) → PaidSameSpinReadV1 :=
    fun σ => ((σ 0,(σ 4,σ 5)),σ 1)
  have h : Measurable rearrange := ((measurable_pi_apply 0).prodMk
    ((measurable_pi_apply 4).prodMk (measurable_pi_apply 5))).prodMk (measurable_pi_apply 1)
  exact h.comp (measurable_namedSpinRead G)

theorem paidSameJointSideSpinLawV1 (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D))
    {q p u : Level} (hqp : q ≤ p) (hpu : p ≤ u) :
    (rawLaw (responseScalarRow D) (varianceMap D ∘ paidSameLevelsV1 q p u) paidSameTreeV1).map
      (Prod.swap ∘ paidSameSpinReadV1) =
    ((Kernel.id : Kernel (Configuration 1) _) ∥ₖ paidSameChildrenV1 D u)
      ∘ₘ scalarSideEntrance D p u (paidSameSideLawV1 D p) := by
  let _ := paidSameTerminal_markov D hRow hVar p
  let _ := paidSameTerminal_markov D hRow hVar u
  let _ : IsMarkovKernel (scalarAdvance D p u) := rowEndpoint_markov _ hRow (hVar hpu)
  let _ : IsMarkovKernel (paidSameChildrenV1 D u) := by unfold paidSameChildrenV1; infer_instance
  rw [← Measure.map_map measurable_swap measurable_paidSameSpinReadV1,
    paidSameSpinLawV1 D hRow hVar hqp hpu,
    ← Measure.comp_assoc, Measure.map_comp _ _ measurable_swap, Kernel.map_prod_swap]
  unfold scalarSideEntrance paidSameSideLawV1
  rw [Measure.comp_assoc (κ := paidSameTerminalV1 D p ×ₖ Kernel.id),
    Kernel.parallelComp_comp_prod, Kernel.id_comp, Kernel.comp_id]
  rw [Measure.comp_assoc (κ := paidSameTerminalV1 D p ×ₖ scalarAdvance D p u),
    Kernel.parallelComp_comp_prod, Kernel.id_comp]
  rfl

def paidSameChildTestsV1 (f g h : Configuration 1 → ℝ) : Fin 4 → Configuration 1 → ℝ :=
  ![f,g,h,fun _ => 1]

theorem paidSameProductMoment_eq_nativeV1 (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D))
    {q p u : Level} (hqp : q ≤ p) (hpu : p ≤ u)
    (side f g h : Configuration 1 → ℝ)
    (bside : ∀ σ, |side σ| ≤ 1) (bf : ∀ σ, |f σ| ≤ 1)
    (bg : ∀ σ, |g σ| ≤ 1) (bh : ∀ σ, |h σ| ≤ 1) :
    (∫ z, side (paidSameSpinReadV1 z).2 *
      (f (paidSameSpinReadV1 z).1.1 *
        (g (paidSameSpinReadV1 z).1.2.1 * h (paidSameSpinReadV1 z).1.2.2))
      ∂rawLaw (responseScalarRow D) (varianceMap D ∘ paidSameLevelsV1 q p u) paidSameTreeV1) =
    scalarProductMoment (scalarSideEntrance D p u (paidSameSideLawV1 D p)) side
      (fun i => scalarChildMean D u 1 (rowGibbsKernel (responseScalarRow D))
        (paidSameChildTestsV1 f g h i)) := by
  let ν := scalarSideEntrance D p u (paidSameSideLawV1 D p)
  let K := (Kernel.id : Kernel (Configuration 1) _) ∥ₖ paidSameChildrenV1 D u
  let pay : Configuration 1 × (Configuration 1 × (Configuration 1 × Configuration 1)) → ℝ :=
    fun z => side z.1 * (f z.2.1 * (g z.2.2.1 * h z.2.2.2))
  let _ := paidSameSideLaw_probabilityV1 D hRow hVar p
  let _ := paidSameTerminal_markov D hRow hVar u
  let _ : IsMarkovKernel (scalarAdvance D p u) := rowEndpoint_markov _ hRow (hVar hpu)
  let _ : IsProbabilityMeasure ν := by unfold ν scalarSideEntrance; infer_instance
  let _ : IsMarkovKernel (paidSameChildrenV1 D u) := by unfold paidSameChildrenV1; infer_instance
  let _ : IsMarkovKernel K := by unfold K; infer_instance
  have hPay : Measurable pay := measurable_of_finite _
  have bPay (z : Configuration 1 × (Configuration 1 × (Configuration 1 × Configuration 1))) :
      |pay z| ≤ 1 := by
    dsimp only [pay]
    simp only [abs_mul]
    calc
      _ ≤ (1:ℝ) * (1 * (1*1)) := by gcongr <;> first | apply bside | apply bf | apply bg | apply bh
      _ = _ := by norm_num
  change (∫ z, pay ((Prod.swap ∘ paidSameSpinReadV1) z) ∂rawLaw
      (responseScalarRow D) (varianceMap D ∘ paidSameLevelsV1 q p u) paidSameTreeV1) = _
  rw [← integral_map (measurable_swap.comp measurable_paidSameSpinReadV1).aemeasurable
    hPay.aestronglyMeasurable, paidSameJointSideSpinLawV1 D hRow hVar hqp hpu]
  change (∫ z, pay z ∂ν.bind K) = _
  rw [reservedScalarProbability_integral_bindV5 ν K K.measurable (fun _ => inferInstance)
    pay hPay bPay]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change (∫ y, pay y ∂K z) = side z.1 *
      productFour (fun i => scalarChildMean D u 1 (rowGibbsKernel (responseScalarRow D))
        (paidSameChildTestsV1 f g h i) z.2)
    unfold K
    rw [Kernel.parallelComp_apply, Kernel.id_apply]
    dsimp only [pay]
    rw [integral_prod_mul side (fun y : Configuration 1 × (Configuration 1 × Configuration 1) =>
      f y.1 * (g y.2.1 * h y.2.2)), integral_dirac]
    unfold paidSameChildrenV1
    rw [Kernel.prod_apply, integral_prod_mul f (fun y : Configuration 1 × Configuration 1 =>
      g y.1 * h y.2), Kernel.prod_apply, integral_prod_mul g h]
    have hOne : (∫ _ : Configuration 1, (1:ℝ) ∂paidSameTerminalV1 D u z.2) = 1 := by simp
    dsimp only [productFour, scalarChildMean, paidSameChildTestsV1]
    change _ = side z.1 *
      ((∫ x, f x ∂paidSameTerminalV1 D u z.2) *
        (∫ x, g x ∂paidSameTerminalV1 D u z.2) *
        (∫ x, h x ∂paidSameTerminalV1 D u z.2) *
        (∫ _ : Configuration 1, (1:ℝ) ∂paidSameTerminalV1 D u z.2))
    rw [hOne]
    ring

def paidSameOldTestV1 (B : Finset (Fin 3)) (σ : Configuration 1) : ℝ :=
  ∏ b ∈ B, if b = 2 then 1 else Paper.spinSign (σ 0)

def paidSameFreshTestV1 (B : Finset (Fin 3)) (σ : Configuration 1) : ℝ :=
  ∏ b ∈ B, if b = 2 then Paper.spinSign (σ 0) else 1

theorem paidSameOldTest_absV1 (B : Finset (Fin 3)) (σ : Configuration 1) :
    |paidSameOldTestV1 B σ| = 1 := by
  unfold paidSameOldTestV1
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro b _
  split_ifs <;> simp [Paper.abs_spinSign]

theorem paidSameFreshTest_absV1 (B : Finset (Fin 3)) (σ : Configuration 1) :
    |paidSameFreshTestV1 B σ| = 1 := by
  unfold paidSameFreshTestV1
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro b _
  split_ifs <;> simp [Paper.abs_spinSign]

theorem reservedPaidSameScalarMoment_eq_nativeV1
    {D : Trial} (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {H : HistoryTree 4} (X : ConnectedSummand H) (e : Fin 6 ≃ Fin X.arity)
    {q p u : Level} (hqp : q ≤ p) (hpu : p ≤ u)
    (h0 : X.original 0 = e 0) (h1 : X.original 1 = e 1)
    (hF : X.first = (e 0,e 1)) (hS : X.second = (e 4,e 5))
    (meets : ∀ i j, pairMeet X.history.original (e i,e j) =
      pairMeet (paidSameOriginalV1 q p u hqp hpu) (i,j))
    (B : Finset (Fin 3)) :
    scalarPairMoment D X 0 1 B =
      scalarProductMoment (scalarSideEntrance D p u (paidSameSideLawV1 D p)) (paidSameOldTestV1 B)
        (fun i => scalarChildMean D u 1 (rowGibbsKernel (responseScalarRow D))
          (paidSameChildTestsV1 (paidSameOldTestV1 B) (paidSameFreshTestV1 B) (paidSameFreshTestV1 B) i)) := by
  rw [reservedPaidSameScalarMoment_eq_scheduleV1 hRow hVar zero one X e hqp hpu h0 h1 hF hS meets B]
  rw [← paidSameProductMoment_eq_nativeV1 D hRow hVar hqp hpu
    (paidSameOldTestV1 B) (paidSameOldTestV1 B) (paidSameFreshTestV1 B) (paidSameFreshTestV1 B)
    (fun σ => (paidSameOldTest_absV1 B σ).le) (fun σ => (paidSameOldTest_absV1 B σ).le)
    (fun σ => (paidSameFreshTest_absV1 B σ).le) (fun σ => (paidSameFreshTest_absV1 B σ).le)]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    unfold paidSameOldTestV1 paidSameFreshTestV1
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    fin_cases b
    · change (_ : ℝ) * _ =  _ * (_ * (1 * 1))
      simp only [mul_one]
      exact mul_comm _ _
    · change (_ : ℝ) * _ =  _ * (_ * (1 * 1))
      simp only [mul_one]
      exact mul_comm _ _
    · change (_ : ℝ) * _ =  1 * (1 * (_ * _))
      simp only [one_mul]
      rfl

theorem reservedPaidSameBlock_rankVariationV1
    (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (hVar : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {q p : Level} (hqp : q ≤ p) (cell : Set ℝ)
    (H : ℝ → HistoryTree 4) (X : ∀ w, ConnectedSummand (H w))
    (hLevel : ∀ w ∈ cell, p ≤ freeQuantile D w)
    (hRead : ∀ w (hw : w ∈ cell), let S := X w
      ∃ e : Fin 6 ≃ Fin S.arity, S.original 0 = e 0 ∧ S.original 1 = e 1 ∧
        S.first = (e 0,e 1) ∧ S.second = (e 4,e 5) ∧
        ∀ i j, pairMeet S.history.original (e i,e j) =
          pairMeet (paidSameOriginalV1 q p (freeQuantile D w) hqp (hLevel w hw)) (i,j))
    (B : Finset (Fin 3)) :
    eVariationOn (fun w => scalarPairMoment D (X w) 0 1 B) cell ≤ 6 := by
  let μ := paidSameSideLawV1 D p
  let _ := paidSameSideLaw_probabilityV1 D hRow hVar p
  let tail := rowGibbsKernel (responseScalarRow D)
  let _ := (Marked.normalizedRowLawsV3.1 1 _ hRow).2.2.1
  let _ : IsMarkovKernel tail := by unfold tail; infer_instance
  let old := paidSameOldTestV1 B
  let fresh := paidSameFreshTestV1 B
  let test := paidSameChildTestsV1 old fresh fresh
  have unit (i : Fin 4) (σ : Configuration 1) : |test i σ| ≤ 1 := by
    fin_cases i
    · exact (paidSameOldTest_absV1 B σ).le
    · exact (paidSameFreshTest_absV1 B σ).le
    · exact (paidSameFreshTest_absV1 B σ).le
    · change |(1:ℝ)| ≤ 1
      norm_num
  let value := fun t => scalarProductMoment (scalarSideEntrance D p t μ) old
    (fun i => scalarChildMean D t 1 tail (test i))
  have hEq : EqOn (fun w => scalarPairMoment D (X w) 0 1 B) (value ∘ freeQuantile D) cell := by
    intro w hw
    obtain ⟨e,h0,h1,hF,hS,hM⟩ := hRead w hw
    exact reservedPaidSameScalarMoment_eq_nativeV1 hRow hVar zero one (X w) e hqp
      (hLevel w hw) h0 h1 hF hS hM B
  rw [eVariationOn.congr hEq]
  refine (eVariationOn.comp_le_of_monotoneOn value (freeQuantile D)
    ((QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s).monotoneOn cell)
    (fun _ hw => mem_image_of_mem _ hw)).trans ?_
  exact (nativeScalarProductMoment_variation D hRow hVar (freeQuantile D '' cell) p (fun _ => 1) μ
    old (measurable_of_finite _) (fun σ => (paidSameOldTest_absV1 B σ).le)
    (fun _ => tail) (fun _ => inferInstance) test (fun _ => measurable_of_finite _) unit
    (by rintro _ ⟨w,hw,rfl⟩; exact hLevel w hw) (fun t _ _ => t.property.2)).2

end SKUpper.Route
