module
public import SKUpper.Route.KernelVariation
public import SKUpper.Route.BothFreshFingerprint
public import Mathlib.Analysis.BoundedVariation
public import SKUpper.Marked.ScheduledRecords
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import all SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
public import SKUpper.Assemblies.III.ReservedPrivateForkPriceV6
public import SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
public import SKUpper.Statements.III.SingleForkRankChartsV4
import all SKUpper.Native.PhysicalSummandForkMarginals
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.Assemblies.III.CrossedReuseRanks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped ENNReal ProbabilityTheory Classical
open private overlap_on_nativePair from SKUpper.Native.PhysicalSummandForkMarginals
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

open private strict_rawLaw from SKUpper.Assemblies.III.RouteSingleForkPhysicalState
open private normalized_pairMoment_integral from SKUpper.Assemblies.III.RouteSingleForkScalarProduct

namespace SKUpper.Route

open RouteSingleForkPhysicalState Marked PrivateForkGeometry

private abbrev Pair (D : Trial) := RouteSingleForkPhysicalState.SpinPair D.N

private instance entrance_probability (D : Trial) (q : Level) :
    IsProbabilityMeasure (entranceLaw D q) := entranceLaw_probability D q

private theorem childMean_abs (D : Trial) {q z : Level} (hqz : q ≤ z) (x : RowEntrance D.N) :
    |childMean D q z x| ≤ 2 := by
  let := child_markov D q z hqz
  have h : ∀ᵐ p ∂child D q z x, ‖RouteSingleForkPhysicalState.defect D z p‖ ≤ 2 :=
    .of_forall fun p => by rw [Real.norm_eq_abs]; exact defect_abs_le D z p
  simpa only [childMean, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const h

private theorem entrance_eq_source (D : Trial) (q : Level) :
    entranceLaw D q = physicalSourceForkState D q := by
  let R := physicalRow D
  let E := Marked.rowFieldEndpointV3 R 0 q
  let initial := fun g : Couplings D.N => (g, (0 : Fin D.N → ℝ))
  have hi : Measurable initial := measurable_id.prodMk measurable_const
  change ((rowRoot R).map initial).bind E = _
  rw [Measure.bind, Measure.map_map E.measurable hi]
  change (rowRoot R).bind (E ∘ initial) = _
  unfold physicalSourceForkState
  congr 1
  funext g
  exact Marked.rowFieldEndpointV3_apply R (physicalSourceRow_admissible D) 0 q q.property.1 (initial g)

private theorem terminal_eq_source (D : Trial) (z : Level) (x : RowEntrance D.N) :
    Marked.rowTerminalFromV3 (physicalRow D) z x = physicalSourceForkArm D z x := by
  let R := physicalRow D
  have hz : z ≤ (1 : Level) := z.property.2
  have htag : Measurable (Prod.mk x.1 : (Fin D.N → ℝ) → RowEntrance D.N) :=
    measurable_const.prodMk measurable_id
  unfold Marked.rowTerminalFromV3 physicalSourceForkArm
  rw [Kernel.comp_apply, Marked.rowFieldEndpointV3_apply R (physicalSourceRow_admissible D) z 1 hz,
    Measure.bind, Measure.map_map (Kernel.measurable (rowGibbsKernel R)) htag]
  change (edgeEndpoint R x.1 z 1 x.2).bind
    (fun y => rowGibbsKernel R (x.1,y)) = _
  simp only [rowGibbsKernel_apply]
  rfl

private theorem branch_pairLaw (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) {q z : Level} (hqz : q ≤ z) :
    child D q z ∘ₘ entranceLaw D q =
      (replicaLaw D z).map Prod.snd := by
  let R := physicalRow D
  let T := Marked.rowTerminalFromV3 R z
  let _ : IsMarkovKernel T := Marked.rowTerminalFromV3_markov R (physicalSourceRow_admissible D) z
  obtain ⟨hstate, harm⟩ := physicalSourceNativeForkV3_of_edge physicalSourceNativeEdgeV3 D K tag domain z
  change ((T ×ₖ T) ∘ₖ Marked.rowFieldEndpointV3 R q z) ∘ₘ entranceLaw D q = _
  rw [← Measure.comp_assoc, ← entrance_transport D q z hqz, entrance_eq_source, hstate,
    replicaLaw_pair_eq_nativeFork]
  change (physicalNativeForkState D z).bind (T ×ₖ T) = _
  congr 1
  funext x
  rw [Kernel.prod_apply, terminal_eq_source, harm]

private theorem centeredOverlap_second_le (D : Trial) (hρ : 0 < D.ρ) (z : Level) :
    (∫ p, RouteSingleForkPhysicalState.defect D z p ^ 2 ∂(replicaLaw D z).map Prod.snd) ≤
      singleForkReplicaDefectV4 D z := by
  let μ := (replicaLaw D z).map Prod.snd
  let _ : IsProbabilityMeasure (replicaLaw D z) := by unfold replicaLaw; infer_instance
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    measurable_snd.aemeasurable).2 inferInstance
  let m := expectedSelfOverlap D z
  let W := fun p : Pair D => overlap D.N p.1 p.2
  have hmean : ∫ p, W p ∂μ = m := overlap_on_nativePair D hρ z
  have hzero : (∫ p, W p - m ∂μ) = 0 := by
    rw [integral_sub (Integrable.of_finite (f := W)) (integrable_const m), hmean]
    simp
  have hadd :
      (∫ p, (W p - (z : ℝ)) ^ 2 ∂μ) =
        (∫ p, (W p - m) ^ 2 ∂μ) + (m - (z : ℝ)) ^ 2 := by
    have h : (fun p => (W p - (z : ℝ)) ^ 2) =
        fun p => ((W p - m) ^ 2 + (2 * (m - (z : ℝ))) * (W p - m)) +
          (m - (z : ℝ)) ^ 2 := funext fun _ => by ring
    rw [h, integral_add (Integrable.of_finite) (integrable_const _),
      integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_const_mul, hzero]
    simp
  have hz : (∫ p, (W p - (z : ℝ)) ^ 2 ∂μ) = singleForkReplicaDefectV4 D z := by
    rw [integral_map measurable_snd.aemeasurable
      (measurable_of_finite (fun p => (W p - (z : ℝ)) ^ 2)).aestronglyMeasurable]
    rfl
  rw [← hz, hadd]
  change _ ≤ _
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem branchMean_second_le (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {q z : Level} (hqz : q ≤ z) :
    (∫ x, childMean D q z x ^ 2 ∂entranceLaw D q) ≤
      singleForkReplicaDefectV4 D z := by
  let := child_markov D q z hqz
  have hi : Integrable (fun x => childMean D q z x ^ 2) (entranceLaw D q) :=
    Integrable.of_bound ((childMean_measurable D q z).pow_const 2).aestronglyMeasurable 4
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (childMean_abs D hqz x) 2).trans_eq (by norm_num))
  have h := squareEnergy_le_of_kernel (entranceLaw D q) (child D q z)
    (childMean D q z) (RouteSingleForkPhysicalState.defect D z) hi (measurable_of_finite _)
    (defect_abs_le D z) (.of_forall fun _ => rfl)
  rw [branch_pairLaw D K tag domain hqz] at h
  exact h.trans (centeredOverlap_second_le D hρ z)

private theorem rawPairValue_eq (D : Trial) {q z₁ z₂ : Level} (hq₁ : q ≤ z₁) (hq₂ : q ≤ z₂) :
    (∫ p, RouteSingleForkPhysicalState.defect D z₁ p.1 * RouteSingleForkPhysicalState.defect D z₂ p.2
      ∂((child D q z₁ ×ₖ child D q z₂) ∘ₘ entranceLaw D q)) =
      ∫ x, childMean D q z₁ x * childMean D q z₂ x ∂entranceLaw D q := by
  let := child_markov D q z₁ hq₁
  let := child_markov D q z₂ hq₂
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (Integrable.of_finite)]
  simp only [Kernel.const_apply, Kernel.prod_apply]
  exact integral_congr_ae (.of_forall fun x =>
    integral_prod_mul (RouteSingleForkPhysicalState.defect D z₁) (RouteSingleForkPhysicalState.defect D z₂))

private def bothFreshDemoSummandPairs {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H) :
    Measure (Pair D × Pair D) :=
  (physicalSummandLaw D X 0 1).map fun y =>
    ((y.2.1 X.first.1, y.2.1 X.first.2), (y.2.1 X.second.1, y.2.1 X.second.2))

private theorem actual_readout_eq {D : Trial} {H : HistoryTree 2} (X : ConnectedSummand H)
    {q z₁ z₂ : Level} (hq₁ : q ≤ z₁) (hq₂ : q ≤ z₂)
    (hm₁ : pairMeet X.history.original X.first = z₁)
    (hm₂ : pairMeet X.history.original X.second = z₂)
    (hlaw : bothFreshDemoSummandPairs (D := D) X =
      (child D q z₁ ×ₖ child D q z₂) ∘ₘ entranceLaw D q) :
    physicalSourceMoment D X 0 1 (fun _ => 1) =
      ∫ x, childMean D q z₁ x * childMean D q z₂ x ∂entranceLaw D q := by
  let read : ObservedTreeSample D.N X.arity 3 → Pair D × Pair D :=
    fun y => ((y.2.1 X.first.1, y.2.1 X.first.2), (y.2.1 X.second.1, y.2.1 X.second.2))
  have hread : Measurable read :=
    (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd.fst)).prodMk
      (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd.fst))
  let test : Pair D × Pair D → ℝ :=
    fun p => RouteSingleForkPhysicalState.defect D z₁ p.1 * RouteSingleForkPhysicalState.defect D z₂ p.2
  rw [← rawPairValue_eq D hq₁ hq₂, ← hlaw]
  change _ = ∫ p, test p ∂(physicalSummandLaw D X 0 1).map read
  rw [integral_map hread.aemeasurable (measurable_of_finite test).aestronglyMeasurable]
  simp only [physicalSourceMoment, physicalRawPair, test, RouteSingleForkPhysicalState.defect, read, hm₁, hm₂, one_mul]

private def hasOppositePairs {H : HistoryTree 2} (X : ConnectedSummand H) (q z₁ z₂ : Level) : Prop :=
  ∃ e : Fin 4 ≃ Fin X.arity,
    e 0 = X.original 0 ∧ e 2 = X.original 1 ∧ (e 0,e 1) = X.first ∧ (e 2,e 3) = X.second ∧
      ∀ i j, pairMeet X.history.original (e i,e j) =
        if i = j then 1 else if i < 2 ∧ j < 2 then z₁ else if 2 ≤ i ∧ 2 ≤ j then z₂ else q

private theorem physicalBudget (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (r₁ r₂ : ℝ)
    (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂)
    (A : Level → ConnectedAppends D 2) (u : (q : Level) → (A q).FirstChoice)
    (v : (q : Level) → (A q).SecondChoice (u q))
    (hcell : ∀ q ∈ Ioo (0 : Level) (freeQuantile D r₁),
      hasOppositePairs ((A q).summand (u q) (v q)) q (freeQuantile D r₁) (freeQuantile D r₂)) :
    let cell := Ioo (0 : Level) (freeQuantile D r₁)
    let value := fun q => physicalSourceMoment D ((A q).summand (u q) (v q)) 0 1 (fun _ => 1)
    let price := Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D r₁)) *
      Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D r₂))
    (∀ q ∈ cell, |value q| ≤ price) ∧ eVariationOn value cell ≤ ENNReal.ofReal price := by
  intro cell value price
  let z₁ := freeQuantile D r₁
  let z₂ := freeQuantile D r₂
  refine singleForkPhysicalVariation_of_twoTime cell (entranceLaw D)
    (fun q => childMean D q z₁) (fun q => childMean D q z₂) value
    (Bf := 2) (Bg := 2) (D₁ := singleForkReplicaDefectV4 D z₁)
    (D₂ := singleForkReplicaDefectV4 D z₂) (fun q _ => inferInstance)
    (fun q _ => childMean_measurable D q z₁) (fun q _ => childMean_measurable D q z₂)
    (fun _ hq => childMean_abs D hq.2.le) (fun _ hq => childMean_abs D (hq.2.le.trans h₁₂.le)) ?_
    (fun _ hq => branchMean_second_le D K tag domain hρ hq.2.le)
    (fun _ hq => branchMean_second_le D K tag domain hρ (hq.2.le.trans h₁₂.le)) ?_
  · intro q hq
    let X := (A q).summand (u q) (v q)
    obtain ⟨e, h₀, h₂, hfirst, hsecond, hmeet⟩ := hcell q hq
    have hL : pairMeet X.history.original X.first = z₁ := by
      rw [← hfirst, hmeet]
      rfl
    have hR : pairMeet X.history.original X.second = z₂ := by
      rw [← hsecond, hmeet]
      rfl
    exact actual_readout_eq X hq.2.le (hq.2.le.trans h₁₂.le) hL hR
      (physicalSummand_pairs_eq X q z₁ z₂ hq.2.le h₁₂.le e h₀ h₂ hfirst hsecond hmeet)
  · intro a _ b hb hab
    refine ⟨Marked.rowFieldEndpointV3 (physicalRow D) a b, endpoint_markov D a b hab,
      entrance_transport D a b hab, ?_, ?_⟩
    · exact .of_forall (childMean_transport D a b z₁ hab hb.2.le)
    · exact .of_forall (childMean_transport D a b z₂ hab (hb.2.le.trans h₁₂.le))

private theorem swapPairLabels {H : HistoryTree 2} {X : ConnectedSummand H}
    {q z₁ z₂ : Level} {hq : q ≤ z₁} {hz : z₁ ≤ z₂}
    (h : hasOppositePairs X q z₁ z₂) : Nonempty (DistinctBranchReadout X q z₁ z₂ hq hz) := by
  classical
  obtain ⟨e, h₀, h₂, hfirst, hsecond, hmeet⟩ := h
  let p := Equiv.swap (1 : Fin 4) 2
  let labels := e.symm.trans p
  have he (i : Fin 4) : labels (e i) = p i := by simp [labels]
  refine ⟨⟨labels, ?_, ?_⟩⟩
  · intro b
    fin_cases b
    · change (labels (X.original 0), labels (X.original 1)) = (0,1)
      rw [← h₀, ← h₂, he, he]
      rfl
    · change (labels X.first.1, labels X.first.2) = (0,2)
      rw [← hfirst, he, he]
      rfl
    · change (labels X.second.1, labels X.second.2) = (1,3)
      rw [← hsecond, he, he]
      rfl
  · intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    change pairMeet X.history.original (e i,e j) = _
    rw [hmeet, he, he, distinctBranch_meetLevel]
    fin_cases i <;> fin_cases j <;> rfl

private theorem signedBudget (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (r₁ r₂ : ℝ)
    (h₁₂ : freeQuantile D r₁ < freeQuantile D r₂)
    (A : Level → ConnectedAppends D 2) (u : (q : Level) → (A q).FirstChoice)
    (v : (q : Level) → (A q).SecondChoice (u q))
    (hcell : ∀ q ∈ Ioo (0 : Level) (freeQuantile D r₁),
      hasOppositePairs ((A q).summand (u q) (v q)) q (freeQuantile D r₁) (freeQuantile D r₂))
    (hnames : ∀ q ∈ Ioo (0 : Level) (freeQuantile D r₁),
      let X := (A q).summand (u q) (v q)
      X.history.testedOrigin X.first = .drawn 1 r₁ ∧
        X.history.testedOrigin X.second = .drawn 3 r₂) :
    let cell := Ioo (0 : Level) (freeQuantile D r₁)
    let value := fun q => (4 * sourcePrefactor D false) * singleForkBothFreshPart (A q) false (u q) (v q)
    let P := Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D r₁)) *
      Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D r₂))
    let C := 4 * (D.β ^ 4 / 8)
    (∀ q ∈ cell, |value q| ≤ (6 * C) * P) ∧
      eVariationOn value cell ≤ ENNReal.ofReal ((84 * C) * P) := by
  classical
  intro cell value P C
  let c := fun q => physicalSourceMoment D ((A q).summand (u q) (v q)) 0 1 (fun _ => 1)
  let scalar := fun q => scalarSourceCumulant D ((A q).summand (u q) (v q)) 0 1
  let w := fun q => (4 * sourcePrefactor D false) * scalar q
  have hP : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hpref : |4 * sourcePrefactor D false| ≤ C := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (sourcePrefactor_bound D) (by norm_num)
  obtain ⟨hc, hvc⟩ := physicalBudget D K tag domain hρ r₁ r₂ h₁₂ A u v hcell
  let scalarRow := privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain.2.2
  obtain ⟨hscalar, hscalarVar⟩ := scalarSourceCumulant_variation_of_distinctBranchReadout D
    scalarRow.admissible scalarRow.monotone scalarRow.zero scalarRow.one h₁₂.le
    (fun q => (A q).base) (fun q => (A q).summand (u q) (v q))
    (fun q hq => (swapPairLabels (hcell q hq)).some)
  have hw (q : Level) (hq : q ∈ cell) : |w q| ≤ 6 * C := by
    dsimp only [w, scalar]
    rw [abs_mul, mul_comm 6]
    exact mul_le_mul hpref (hscalar q hq) (abs_nonneg _) hC
  have normBound {f : Level → ℝ} {B : ℝ} (h : ∀ q ∈ cell, |f q| ≤ B) :
      ∀ q ∈ cell, ‖f q‖ₑ ≤ ENNReal.ofReal B := by
    intro q hq
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h q hq)
  have hvw : eVariationOn w cell ≤ ENNReal.ofReal (78 * C) := by
    refine (eVariationOn_fun_mul_le (s := cell) (f := fun _ => 4 * sourcePrefactor D false)
      (g := scalar) (normBound (fun _ _ => hpref)) (normBound hscalar)).trans ?_
    have hconst : eVariationOn (fun _ : Level => 4 * sourcePrefactor D false) cell = 0 :=
      (eVariationOn.eq_zero_iff _).2 (fun _ _ _ _ => edist_self _)
    rw [hconst, mul_zero, add_zero, mul_comm 78 C, ENNReal.ofReal_mul hC]
    have hle : eVariationOn scalar cell ≤ ENNReal.ofReal (78 : ℝ) := by
      simpa using hscalarVar
    gcongr
  have heq : EqOn value (fun q => w q * c q) cell := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hnames q hq
    dsimp only [value, w, c, scalar, singleForkBothFreshPart]
    rw [h₁, h₂]
    norm_num [isDrawn, repeatedCreation, mul_assoc]
  have hbound := singleForkWeightedCell_variation (mul_nonneg (by norm_num) hC) (mul_nonneg (by norm_num) hC)
    hP hc hvc hw hvw
  have he : (6 * C + 78 * C) * P = (84 * C) * P := by ring
  rw [he] at hbound
  exact ⟨fun q hq => (heq hq).symm ▸ hbound.1 q hq,
    (eVariationOn.congr heq).symm ▸ hbound.2⟩

private abbrev DemoParameters := Level × (Fin 2 → ℝ)

private def levelOf (D : Trial) (i : Fin 2) (p : DemoParameters) : Level :=
  freeQuantile D (p.2 i)

private theorem measurable_levelOf (D : Trial) (i : Fin 2) : Measurable (levelOf D i) :=
  (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
    ((measurable_pi_apply i).comp measurable_snd)

private def scalarSchedule (D : Trial) (p : DemoParameters) : ℕ → Level :=
  distinctBranchLevels (varianceMap D p.1)
    (varianceMap D (levelOf D 0 p)) (varianceMap D (levelOf D 1 p))

private def physicalSchedule (D : Trial) (p : DemoParameters) : ℕ → Level :=
  let l := min (levelOf D 0 p) (levelOf D 1 p)
  let r := max (levelOf D 0 p) (levelOf D 1 p)
  strictSchedule (min p.1 l) l r

private def scalarChartMoment (D : Trial) (B : Finset (Fin 3)) (p : DemoParameters) : ℝ :=
  ∫ y : Marked.RawSample 1 distinctBranchTree,
    let s := FiniteTerminalGenealogy.spins distinctBranchTree y.2
    branchSignTest B 1 s.1 * branchSignTest B 2 s.2
    ∂rawLaw (responseScalarRow D) (scalarSchedule D p) distinctBranchTree

private def physicalChartMoment (D : Trial) (p : DemoParameters) : ℝ :=
  ∫ y : Marked.RawSample D.N strictTree,
    let s := FiniteTerminalGenealogy.spins strictTree y.2
    RouteSingleForkPhysicalState.defect D (levelOf D 0 p) s.1 *
      RouteSingleForkPhysicalState.defect D (levelOf D 1 p) s.2
    ∂rawLaw (physicalRow D) (physicalSchedule D p) strictTree

private theorem scalarChartMoment_measurable (D : Trial) (R : PrivateForkScalarRowOnV6 D)
    (B : Finset (Fin 3)) : Measurable (scalarChartMoment D B) := by
  have hclock : Measurable (varianceMap D) := R.monotone.measurable
  have hq (j : ℕ) : Measurable (fun p => scalarSchedule D p j) := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact hclock.comp (measurable_levelOf D 1)
    | 2 => exact hclock.comp (measurable_levelOf D 0)
    | 3 => exact hclock.comp measurable_fst
    | j+4 => exact measurable_const
  let test := fun y : Marked.RawSample 1 distinctBranchTree =>
    let s := FiniteTerminalGenealogy.spins distinctBranchTree y.2
    branchSignTest B 1 s.1 * branchSignTest B 2 s.2
  have htest : Measurable test :=
    (measurable_of_finite (fun s : ScalarPair × ScalarPair =>
      branchSignTest B 1 s.1 * branchSignTest B 2 s.2)).comp
      ((FiniteTerminalGenealogy.measurable_spins distinctBranchTree).comp measurable_snd)
  exact Marked.scheduledRecordIntegral (responseScalarRow D) R.admissible
    (scalarSchedule D) hq distinctBranchTree htest

private theorem physicalChartMoment_measurable (D : Trial) : Measurable (physicalChartMoment D) := by
  have hq (j : ℕ) : Measurable (fun p => physicalSchedule D p j) := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact (measurable_levelOf D 0).max (measurable_levelOf D 1)
    | 2 => exact (measurable_levelOf D 0).min (measurable_levelOf D 1)
    | 3 => exact measurable_fst.min ((measurable_levelOf D 0).min (measurable_levelOf D 1))
    | j+4 => exact measurable_const
  let K : Kernel DemoParameters (Marked.RawSample D.N strictTree) :=
    ⟨_, Marked.scheduledRawLaw (physicalRow D) (physicalSourceRow_admissible D) (physicalSchedule D)
      hq strictTree⟩
  let _ : IsMarkovKernel K := ⟨fun p => by
    have h₁ : min p.1 (min (levelOf D 0 p) (levelOf D 1 p)) ≤
        min (levelOf D 0 p) (levelOf D 1 p) := min_le_right _ _
    have h₂ : min (levelOf D 0 p) (levelOf D 1 p) ≤ max (levelOf D 0 p) (levelOf D 1 p) :=
      (min_le_left _ _).trans (le_max_left _ _)
    exact (Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ (physicalSchedule D p) strictTree rfl (strictSchedule_antitone h₁ h₂) rfl⟩
  let s := fun x : DemoParameters × Marked.RawSample D.N strictTree =>
    FiniteTerminalGenealogy.spins strictTree x.2.2
  have hs : Measurable s :=
    (FiniteTerminalGenealogy.measurable_spins strictTree).comp measurable_snd.snd
  have hmean : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have ht (i : Fin 2) {pair : _ → Pair D} (hp : Measurable pair) :
      Measurable (fun x : DemoParameters × Marked.RawSample D.N strictTree =>
        RouteSingleForkPhysicalState.defect D (levelOf D i x.1) (pair x)) :=
    ((measurable_of_finite (fun t : Pair D => overlap D.N t.1 t.2)).comp hp).sub
      (hmean.comp ((measurable_levelOf D i).comp measurable_fst))
  exact ((ht 0 hs.fst).mul (ht 1 hs.snd)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := K) |>.measurable

private theorem physicalChartMoment_value (D : Trial) (p : DemoParameters)
    (h₀ : p.1 ≤ levelOf D 0 p) (h₁ : levelOf D 0 p ≤ levelOf D 1 p) :
    physicalChartMoment D p =
      ∫ x, childMean D p.1 (levelOf D 0 p) x * childMean D p.1 (levelOf D 1 p) x
        ∂entranceLaw D p.1 := by
  let q := p.1
  let z₁ := levelOf D 0 p
  let z₂ := levelOf D 1 p
  let R := physicalRow D
  let T := strictTree
  let ρ := rawLaw R (strictSchedule q z₁ z₂) T
  let read : Marked.RawSample D.N strictTree → Pair D × Pair D :=
    fun y => FiniteTerminalGenealogy.spins strictTree y.2
  let keep : Marked.RawSample D.N strictTree → RowEntrance D.N × (Pair D × Pair D) := fun y =>
    (rowPrefixEntrance R 0 q (y.1,y.2.1), read y)
  have hr : Measurable read :=
    (FiniteTerminalGenealogy.measurable_spins strictTree).comp measurable_snd
  have hkeep : Measurable keep :=
    ((measurable_rowPrefixEntrance R 0 q).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk hr
  let := child_markov D q z₁ h₀
  let := child_markov D q z₂ (h₀.trans h₁)
  have hmap : ρ.map keep = entranceLaw D q ⊗ₘ (child D q z₁ ×ₖ child D q z₂) :=
    strict_rawLaw D q z₁ z₂ h₀ h₁
  have hproj : ρ.map read = (child D q z₁ ×ₖ child D q z₂) ∘ₘ entranceLaw D q := by
    rw [← Measure.snd_compProd, Measure.snd, ← hmap, Measure.map_map measurable_snd hkeep]
    rfl
  let F : Pair D × Pair D → ℝ :=
    fun s => RouteSingleForkPhysicalState.defect D z₁ s.1 * RouteSingleForkPhysicalState.defect D z₂ s.2
  have hshape : physicalSchedule D p = strictSchedule q z₁ z₂ := by
    dsimp only [physicalSchedule]
    rw [min_eq_left h₁, max_eq_right h₁, min_eq_left h₀]
  unfold physicalChartMoment
  rw [hshape]
  change (∫ y, F (read y) ∂ρ) = _
  rw [← integral_map hr.aemeasurable (measurable_of_finite F).aestronglyMeasurable, hproj]
  exact rawPairValue_eq D h₀ (h₀.trans h₁)

private theorem scalarChartMoment_value (D : Trial) (R : PrivateForkScalarRowOnV6 D)
    (B : Finset (Fin 3)) (p : DemoParameters) (h₀ : p.1 ≤ levelOf D 0 p)
    (h₁ : levelOf D 0 p ≤ levelOf D 1 p) :
    scalarChartMoment D B p = distinctBranchScalarMoment D (levelOf D 0 p) (levelOf D 1 p) B p.1 := by
  let F : ScalarPair × ScalarPair → ℝ := fun s => branchSignTest B 1 s.1 * branchSignTest B 2 s.2
  have hr : Measurable (fun y : Marked.RawSample 1 distinctBranchTree =>
      FiniteTerminalGenealogy.spins distinctBranchTree y.2) :=
    (FiniteTerminalGenealogy.measurable_spins distinctBranchTree).comp measurable_snd
  unfold scalarChartMoment
  change (∫ y, F (FiniteTerminalGenealogy.spins distinctBranchTree y.2)
      ∂rawLaw (responseScalarRow D) (scalarSchedule D p) distinctBranchTree) = _
  rw [← integral_map hr.aemeasurable (measurable_of_finite F).aestronglyMeasurable]
  exact normalized_pairMoment_integral D R.admissible R.monotone R.zero h₀ h₁ B

private def scalarChartWeight (D : Trial) (p : DemoParameters) : ℝ :=
  let m := fun B => scalarChartMoment D B p
  m {0, 1, 2} - m {0} * m {1, 2} - m {1} * m {0, 2} - m {2} * m {0, 1} +
    2 * m {0} * m {1} * m {2}

private theorem scalarChartWeight_measurable (D : Trial) (R : PrivateForkScalarRowOnV6 D) :
    Measurable (scalarChartWeight D) := by
  let h := scalarChartMoment_measurable D R
  unfold scalarChartWeight
  exact ((((h {0,1,2}).sub ((h {0}).mul (h {1,2}))).sub ((h {1}).mul (h {0,2}))).sub
    ((h {2}).mul (h {0,1}))).add (((measurable_const.mul (h {0})).mul (h {1})).mul (h {2}))

private theorem scalarChartWeight_actual (D : Trial) (R : PrivateForkScalarRowOnV6 D)
    {H : HistoryTree 2} (X : ConnectedSummand H) (p : DemoParameters) (h₀ : p.1 ≤ levelOf D 0 p)
    (h₁ : levelOf D 0 p ≤ levelOf D 1 p)
    (h : hasOppositePairs X p.1 (levelOf D 0 p) (levelOf D 1 p)) :
    scalarSourceCumulant D X 0 1 = scalarChartWeight D p := by
  let read := (swapPairLabels (hq := h₀) (hz := h₁) h).some
  have heq (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = scalarChartMoment D B p := by
    exact (scalarPairMoment_eq_distinctBranchScalarMoment D R.admissible R.monotone R.zero R.one X read B).trans
      (scalarChartMoment_value D R B p h₀ h₁).symm
  simp only [scalarSourceCumulant, scalarChartWeight, heq]

private theorem physicalChartMoment_actual (D : Trial)
    {H : HistoryTree 2} (X : ConnectedSummand H) (p : DemoParameters) (h₀ : p.1 ≤ levelOf D 0 p)
    (h₁ : levelOf D 0 p ≤ levelOf D 1 p)
    (h : hasOppositePairs X p.1 (levelOf D 0 p) (levelOf D 1 p)) :
    physicalSourceMoment D X 0 1 (fun _ => 1) = physicalChartMoment D p := by
  obtain ⟨e, h₀', h₂, hfirst, hsecond, hmeet⟩ := h
  have hL : pairMeet X.history.original X.first = levelOf D 0 p := by rw [← hfirst, hmeet]; rfl
  have hR : pairMeet X.history.original X.second = levelOf D 1 p := by rw [← hsecond, hmeet]; rfl
  exact (actual_readout_eq X h₀ (h₀.trans h₁) hL hR
    (physicalSummand_pairs_eq X _ _ _ h₀ h₁ e h₀' h₂ hfirst hsecond hmeet)).trans
      (physicalChartMoment_value D p h₀ h₁).symm

def bothFreshDemoRankDomain (D : Trial) : Set (Fin 2 → ℝ) :=
  {r | r 0 ∈ Ioo 0 (1-D.s) ∧ r 1 ∈ Ioo 0 (1-D.s) ∧
    (0 : Level) < freeQuantile D (r 0) ∧
    freeQuantile D (r 0) < freeQuantile D (r 1) ∧ freeQuantile D (r 1) < 1}

theorem bothFreshDemoRankDomain_measurable (D : Trial) : MeasurableSet (bothFreshDemoRankDomain D) := by
  let z := fun i : Fin 2 => fun r : Fin 2 → ℝ => freeQuantile D (r i)
  have hm (i : Fin 2) : Measurable (z i) :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply i)
  have hlast := measurableSet_lt (hm 1)
    (show Measurable (fun _ : Fin 2 → ℝ => (1 : Level)) from measurable_const)
  exact (measurable_pi_apply 0 measurableSet_Ioo).inter
    ((measurable_pi_apply 1 measurableSet_Ioo).inter
      ((measurableSet_lt measurable_const (hm 0)).inter
        ((measurableSet_lt (hm 0) (hm 1)).inter hlast)))

def bothFreshDemoNativePay (D : Trial) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (q : Level) (r : Fin 2 → ℝ) : ℝ :=
  let A := (Marked.singleForkRealizedAppendsV4 q choices realized).val
  let u := bothFreshDemoFirst A (r 0)
  let v := bothFreshDemoSecond A (r 0) (r 1)
  let U := u.apply A.first
  (u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton) *
    (sourcePrefactor D false * singleForkBothFreshPart A false u v)

def bothFreshDemoRow (D : Trial) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) (q : Level) (r : Fin 2 → ℝ) : ℝ :=
  if r ∈ bothFreshDemoRankDomain D ∧ q ∈ Ioo (0 : Level) (freeQuantile D (r 0)) then
    bothFreshDemoNativePay D choices realized q r
  else 0

private theorem nativePay_coeff (D : Trial) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) (q : Level) (r : Fin 2 → ℝ)
    (hr : r ∈ bothFreshDemoRankDomain D) (hq : q ∈ Ioo (0 : Level) (freeQuantile D (r 0))) :
    let A := (Marked.singleForkRealizedAppendsV4 q choices realized).val
    let u := bothFreshDemoFirst A (r 0)
    let v := bothFreshDemoSecond A (r 0) (r 1)
    bothFreshDemoNativePay D choices realized q r = (4 * sourcePrefactor D false) * singleForkBothFreshPart A false u v := by
  intro A u v
  obtain ⟨_, _, _, _, _, _, _, _, hu, hv⟩ :=
    bothFreshDemo_cellFingerprint D q choices realized (r 0) (r 1)
      hr.1 hr.2.1 hq.1 hq.2 hr.2.2.2.1 hr.2.2.2.2
  let U := u.apply A.first
  change (u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton) *
      (sourcePrefactor D false * singleForkBothFreshPart A false u v) = _
  let b₁ : AddressChoice A.base.vertices := .inr (A.base.skeleton.terminal 0, r 0)
  let b₂ : AddressChoice U.after.vertices :=
    .inr ((U.keep.point (A.base.skeleton.terminal 1, freeQuantile D (r 1))).1, r 1)
  have legal₁ : legalChoice D A.base.skeleton b₁ := hu
  have legal₂ : legalChoice D U.after.skeleton b₂ := hv
  have firstCoeff : u.coefficient D A.base.skeleton = -2 := by
    change -2 * (if legalChoice D A.base.skeleton b₁ then (1 : ℝ) else 0) = -2
    rw [ite_eq_left legal₁, mul_one]
  have secondCoeff : v.coefficient D U.after.skeleton = -2 := by
    change -2 * (if legalChoice D U.after.skeleton b₂ then (1 : ℝ) else 0) = -2
    rw [ite_eq_left legal₂, mul_one]
  rw [firstCoeff, secondCoeff]
  ring

private theorem nativePay_chart (D : Trial) (R : PrivateForkScalarRowOnV6 D)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (p : DemoParameters) (hr : p.2 ∈ bothFreshDemoRankDomain D)
    (hq : p.1 ∈ Ioo (0 : Level) (levelOf D 0 p)) :
    bothFreshDemoNativePay D choices realized p.1 p.2 =
      (4 * sourcePrefactor D false) * (scalarChartWeight D p * physicalChartMoment D p) := by
  let A := (Marked.singleForkRealizedAppendsV4 p.1 choices realized).val
  let u := bothFreshDemoFirst A (p.2 0)
  let v := bothFreshDemoSecond A (p.2 0) (p.2 1)
  let X := A.summand u v
  obtain ⟨e, h₀, h₂, hf, hs, hm, hn₁, hn₂, _, _⟩ :=
    bothFreshDemo_cellFingerprint D p.1 choices realized (p.2 0) (p.2 1)
      hr.1 hr.2.1 hq.1 hq.2 hr.2.2.2.1 hr.2.2.2.2
  have hcell : hasOppositePairs X p.1 (levelOf D 0 p) (levelOf D 1 p) := ⟨e, h₀, h₂, hf, hs, hm⟩
  have h₁₂ : levelOf D 0 p ≤ levelOf D 1 p := hr.2.2.2.1.le
  rw [nativePay_coeff D choices realized p.1 p.2 hr hq]
  change (4 * sourcePrefactor D false) * singleForkBothFreshPart A false u v = _
  have hpart : singleForkBothFreshPart A false u v =
      scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) := by
    unfold singleForkBothFreshPart
    change (if (isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second)) =
      true ∧ repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) =
      false then _ else 0) = _
    rw [hn₁, hn₂]
    rfl
  rw [hpart, scalarChartWeight_actual D R X p hq.2.le h₁₂ hcell,
    physicalChartMoment_actual D X p hq.2.le h₁₂ hcell]

theorem bothFreshDemoRow_measurable (D : Trial) (R : PrivateForkScalarRowOnV6 D)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    Measurable (Function.uncurry (bothFreshDemoRow D choices realized)) := by
  classical
  let domain : Set DemoParameters :=
    {p | p.2 ∈ bothFreshDemoRankDomain D ∧ p.1 ∈ Ioo (0 : Level) (levelOf D 0 p)}
  let pay := fun p : DemoParameters =>
    (4 * sourcePrefactor D false) * (scalarChartWeight D p * physicalChartMoment D p)
  have hstart := measurableSet_lt
    (show Measurable (fun _ : DemoParameters => (0 : Level)) from measurable_const)
    (show Measurable (Prod.fst : DemoParameters → Level) from measurable_fst)
  have hstop := measurableSet_lt
    (show Measurable (Prod.fst : DemoParameters → Level) from measurable_fst) (measurable_levelOf D 0)
  have hdomain : MeasurableSet domain :=
    (measurable_snd (bothFreshDemoRankDomain_measurable D)).inter (hstart.inter hstop)
  have hpay : Measurable pay :=
    measurable_const.mul ((scalarChartWeight_measurable D R).mul (physicalChartMoment_measurable D))
  have heq : Function.uncurry (bothFreshDemoRow D choices realized) = domain.indicator pay := by
    funext p
    by_cases hp : p ∈ domain
    · rw [Set.indicator_of_mem hp]
      change p.2 ∈ bothFreshDemoRankDomain D ∧ p.1 ∈ Ioo (0 : Level) (freeQuantile D (p.2 0)) at hp
      change bothFreshDemoRow D choices realized p.1 p.2 = pay p
      rw [bothFreshDemoRow, ite_eq_left hp]
      exact nativePay_chart D R choices realized p hp.1 hp.2
    · rw [Set.indicator_of_notMem hp]
      change ¬ (p.2 ∈ bothFreshDemoRankDomain D ∧ p.1 ∈ Ioo (0 : Level) (freeQuantile D (p.2 0))) at hp
      change bothFreshDemoRow D choices realized p.1 p.2 = 0
      rw [bothFreshDemoRow, ite_eq_right hp]
  rw [heq]
  exact hpay.indicator hdomain

theorem bothFreshDemo_distinctBudget (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    let law := (reservedRankLawV4 D 2).restrict (bothFreshDemoRankDomain D)
    let value := fun q => ∫ r, bothFreshDemoRow D choices realized q r ∂law
    let B := 96 * (4 * (D.β ^ 4 / 8)) * singleForkDistinctRankMass D
    Measurable value ∧ (∀ q, |value q| ≤ B) ∧ eVariationOn value univ ≤ ENNReal.ofReal B := by
  classical
  intro law value B
  let row := bothFreshDemoRow D choices realized
  let C := 4 * (D.β ^ 4 / 8)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let R := privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain.2.2
  have hm := bothFreshDemoRow_measurable D R choices realized
  have hrow : ∀ᵐ r ∂law,
      (∀ q ∈ (univ : Set Level), |row q r| ≤ (96 * C) * singleForkNamedRankPrice D 0 1 r) ∧
      eVariationOn (fun q => row q r) univ ≤
        ENNReal.ofReal ((96 * C) * singleForkNamedRankPrice D 0 1 r) := by
    filter_upwards [ae_restrict_mem (μ := reservedRankLawV4 D 2) (bothFreshDemoRankDomain_measurable D)] with r hr
    let A := fun q => (Marked.singleForkRealizedAppendsV4 q choices realized).val
    let u := fun q => bothFreshDemoFirst (A q) (r 0)
    let v := fun q => bothFreshDemoSecond (A q) (r 0) (r 1)
    let s := Ioo (0 : Level) (freeQuantile D (r 0))
    let f := fun q => (4 * sourcePrefactor D false) * singleForkBothFreshPart (A q) false (u q) (v q)
    let P := singleForkNamedRankPrice D (0 : Fin 2) (1 : Fin 2) r
    have hP : 0 ≤ P := singleForkNamedRankPrice_nonneg _ _ _ _
    have hcell (q : Level) (hq : q ∈ s) :
        hasOppositePairs ((A q).summand (u q) (v q)) q (freeQuantile D (r 0)) (freeQuantile D (r 1)) := by
      obtain ⟨e, he₀, he₂, hf, hs, hm, _, _, _, _⟩ :=
        bothFreshDemo_cellFingerprint D q choices realized (r 0) (r 1)
          hr.1 hr.2.1 hq.1 hq.2 hr.2.2.2.1 hr.2.2.2.2
      exact ⟨e, he₀, he₂, hf, hs, hm⟩
    have hnames (q : Level) (hq : q ∈ s) :
        let X := (A q).summand (u q) (v q)
        X.history.testedOrigin X.first = .drawn 1 (r 0) ∧ X.history.testedOrigin X.second = .drawn 3 (r 1) := by
      obtain ⟨_, _, _, _, _, _, hn₁, hn₂, _, _⟩ :=
        bothFreshDemo_cellFingerprint D q choices realized (r 0) (r 1)
          hr.1 hr.2.1 hq.1 hq.2 hr.2.2.2.1 hr.2.2.2.2
      exact ⟨hn₁, hn₂⟩
    obtain ⟨hamp, hver⟩ := signedBudget D K tag domain hρ (r 0) (r 1)
      hr.2.2.2.1 A u v hcell hnames
    have heq : (fun q => row q r) = s.indicator f := by
      funext q
      by_cases hq : q ∈ s
      · change bothFreshDemoRow D choices realized q r = _
        rw [bothFreshDemoRow, ite_eq_left ⟨hr, hq⟩, indicator_of_mem hq]
        exact nativePay_coeff D choices realized q r hr hq
      · change bothFreshDemoRow D choices realized q r = _
        rw [bothFreshDemoRow, ite_eq_right (fun h => hq h.2), indicator_of_notMem hq]
    obtain ⟨hsamp, hsvar⟩ := singleForkOrderedCell_indicator_variation ordConnected_Ioo f
      (A := (6 * C) * P) (V := (84 * C) * P) (by positivity) (by positivity) hamp hver
    have ht : (84 * C) * P + 2 * ((6 * C) * P) = (96 * C) * P := by ring
    rw [ht] at hsvar
    refine ⟨fun q _ => ?_, heq.symm ▸ hsvar⟩
    rw [show row q r = s.indicator f q from congrFun heq q]
    exact (hsamp q).trans (mul_le_mul_of_nonneg_right (by linarith) hP)
  have hbound := singleForkNamedRankVariation hρ (0 : Fin 2) (1 : Fin 2)
    (bothFreshDemoRankDomain D) (s := (univ : Set Level)) row
    (C := 96 * C) (mul_nonneg (by norm_num) hC)
    hm hrow
  simpa only [mem_univ, forall_true_left, show (0 : Fin 2) ≠ 1 by decide, ite_false] using hbound

theorem bothFreshDemo_positiveCell (D : Trial) (atomless : ∀ z : Level, freeMeasure D {z} = 0) :
    ∃ q : Level, 0 < q ∧
      0 < reservedRankLawV4 D 2 {r | r ∈ bothFreshDemoRankDomain D ∧ q < freeQuantile D (r 0)} := by
  classical
  let Q := freeQuantile D
  let m := 1 - D.s
  let ν := freeRanks D.s
  have hm : 0 < m := by dsimp only [m]; linarith [D.floorRange.2]
  have hQ : Monotone Q := QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s
  have hQm : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : ν.map Q = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hfiber (z : Level) : ν (Q ⁻¹' {z}) = 0 := by
    rw [← Measure.map_apply hQm (measurableSet_singleton _), hmap, atomless]
  have hinterval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ m) (hab : a < b) : 0 < ν (Ioo a b) := by
    have hsub : Ioo a b ⊆ Ioo 0 m :=
      fun r hr => ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
    unfold ν freeRanks
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hflat {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ m) (hab : a < b)
      (he : Q a = Q b) : False := by
    have hsub : Ioo a b ⊆ Q ⁻¹' {Q a} := by
      intro w hw
      exact le_antisymm ((hQ hw.2.le).trans_eq he.symm) (hQ hw.1.le)
    exact (not_lt_of_ge ((measure_mono hsub).trans_eq (hfiber (Q a)))) (hinterval ha hb hab)
  have hins {r : ℝ} (hr : r ∈ Ioo 0 m) : Q r ∈ Ioo (0 : Level) 1 := by
    constructor
    · apply lt_of_le_of_ne (show (0 : Level) ≤ Q r from (Q r).property.1)
      intro h
      have hq : Q 0 = Q r := by
        rw [← h]
        exact le_antisymm ((hQ hr.1.le).trans_eq h.symm) (Q 0).property.1
      exact hflat le_rfl hr.2.le hr.1 hq
    · apply lt_of_le_of_ne (show Q r ≤ (1 : Level) from (Q r).property.2)
      intro h
      have hq : Q r = Q m :=
        le_antisymm (hQ hr.2.le) ((show Q m ≤ (1 : Level) from (Q m).property.2).trans_eq h.symm)
      exact hflat hr.1.le le_rfl hr.2 hq
  let a := m / 4
  let b := m / 2
  have ha : a ∈ Ioo 0 m := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b < m := by dsimp [b]; linarith
  let q : Level := ⟨(Q a : ℝ) / 2,
    by constructor <;> linarith [(Q a).property.1, (Q a).property.2]⟩
  have hqa : 0 < q ∧ q < Q a := by
    have hp : 0 < (Q a : ℝ) := (hins ha).1
    constructor
    · change (0 : ℝ) < (Q a : ℝ) / 2
      linarith
    · change (Q a : ℝ) / 2 < (Q a : ℝ)
      linarith
  let sides : Fin 2 → Set ℝ := fun i => if i = 0 then Ioo a b else Ioo b m
  have hrect :
      Set.pi univ sides ⊆ {r | r ∈ bothFreshDemoRankDomain D ∧ q < Q (r 0)} := by
    intro r hr
    have h₀ : r 0 ∈ Ioo a b := by simpa [sides] using hr 0 trivial
    have h₁ : r 1 ∈ Ioo b m := by simpa [sides] using hr 1 trivial
    have hr₀ : r 0 ∈ Ioo 0 m := ⟨ha.1.trans h₀.1, h₀.2.trans hb⟩
    have hr₁ : r 1 ∈ Ioo 0 m := ⟨(ha.1.trans hab).trans h₁.1, h₁.2⟩
    have hlt : Q (r 0) < Q (r 1) :=
      lt_of_le_of_ne (hQ (h₀.2.trans h₁.1).le) (fun h =>
        hflat hr₀.1.le hr₁.2.le (h₀.2.trans h₁.1) h)
    exact ⟨⟨hr₀, hr₁, (hins hr₀).1, hlt, (hins hr₁).2⟩, hqa.2.trans_le (hQ h₀.1.le)⟩
  let _ := Marked.freeRanks_finite D
  have hmass : 0 < reservedRankLawV4 D 2 (Set.pi univ sides) := by
    change 0 < (Measure.pi fun _ : Fin 2 => ν) (Set.pi univ sides)
    rw [Measure.pi_pi, Fin.prod_univ_two]
    have h₀ : 0 < ν (sides 0) := by simpa [sides] using hinterval ha.1.le hb.le hab
    have h₁ : 0 < ν (sides 1) := by simpa [sides] using hinterval (ha.1.trans hab).le le_rfl hb
    exact pos_iff_ne_zero.mpr (mul_ne_zero h₀.ne' h₁.ne')
  exact ⟨q, hqa.1, hmass.trans_le (measure_mono hrect)⟩
end SKUpper.Route
