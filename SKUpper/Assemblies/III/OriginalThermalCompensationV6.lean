module
public import SKUpper.Assemblies.III.OriginalThermalClassFiveV6
public import SKUpper.Assemblies.III.PairedOriginalThermalReadoutV6
public import SKUpper.Statements.III.ClipEstimates
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Native.PhysicalSummandForkMarginals
import all SKUpper.Assemblies.III.OriginalThermalClassFiveV6

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKUpper.Marked
open scoped Classical

namespace SKUpper

set_option maxHeartbeats 1500000

theorem physicalSummand_weightedThermal_eq_zeroV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {H : HistoryTree 4} (X : ConnectedSummand H) (slot : Fin 3)
    (hne : (X.pair 2 3 slot).1 ≠ (X.pair 2 3 slot).2)
    (W : RowEntrance D.N → ℝ) (hW : Measurable W) {M : ℝ} (hb : ∀ p, |W p| ≤ M) :
    let ab := X.pair 2 3 slot
    (∫ y, W (y.1, y.2.2 slot) *
        physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 slot) .thermal
      ∂physicalSummandLaw D X 2 3) = 0 := by
  intro ab
  let q := pairMeet X.history.original ab
  let read : ObservedTreeSample D.N X.arity 3 → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1, y.2.2 slot), y.2.1 ab.1, y.2.1 ab.2)
  have hread : Measurable read :=
    (measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply ab.2).comp measurable_snd.fst))
  let ov (p : Configuration D.N × Configuration D.N) := overlap D.N p.1 p.2
  let F : RowEntrance D.N × (Configuration D.N × Configuration D.N) → ℝ := fun y =>
    W y.1 * (ov y.2 - enteringSelf D q y.1.1 y.1.2)
  have hF : Measurable F := (hW.comp measurable_fst).mul
    (((measurable_of_finite ov).comp measurable_snd).sub
      ((measurable_enteringSelf_uncurry D q).comp measurable_fst))
  let e := physicalLawForkEntrance D q
  have he := measurable_physicalLawForkEntrance D q
  let r : Sample D × (Configuration D.N × Configuration D.N) →
      RowEntrance D.N × (Configuration D.N × Configuration D.N) := fun y => (e y.1, y.2)
  have hr : Measurable r := (he.comp measurable_fst).prodMk measurable_snd
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let Q := physicalLaw D
  let κ := terminalKernel D q
  let _ : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov _ _ _ _ (oldTimeBound D) q
  have hI : Integrable (F ∘ r) (Q ⊗ₘ (κ ×ₖ κ)) := by
    apply (integrable_const (M * 2)).mono' (hF.comp hr).aestronglyMeasurable
    exact .of_forall fun y => by
      change ‖W (e y.1) * (ov y.2 - enteringSelf D q (e y.1).1 (e y.1).2)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      have hOv : |ov y.2| ≤ 1 := abs_vectorOverlap_le_one D.positiveSize y.2.1 y.2.2
      have hR : |ov y.2 - enteringSelf D q (e y.1).1 (e y.1).2| ≤ 2 :=
        (abs_sub _ _).trans (by linarith only [hOv, enteringSelf_abs_le_oneV6 D q (e y.1).1 (e y.1).2])
      exact mul_le_mul (hb (e y.1)) hR (abs_nonneg _) ((abs_nonneg _).trans (hb (e y.1)))
  calc
    _ = ∫ y, F y ∂(physicalSummandLaw D X 2 3).map read :=
      (integral_map hread.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(replicaLaw D q).map r := by
      rw [physicalSummand_map_thermalForkV6 domain hρ X 2 3 slot hne, replicaLaw_map_thermalForkV6]
    _ = 0 := by
      rw [integral_map hr.aemeasurable hF.aestronglyMeasurable]
      change (∫ y, (F ∘ r) y ∂Q ⊗ₘ (κ ×ₖ κ)) = 0
      rw [Measure.integral_compProd hI]
      apply integral_eq_zero_of_ae
      have hmean : ∀ᵐ p ∂Q, ∀ i : Fin D.N,
          (∫ σ, Paper.spinSign (σ i) ∂κ p) = spinMean D q p.1 i :=
        ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment
          D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
      filter_upwards [hmean] with p hp
      have hO : (∫ z, ov z ∂(κ ×ₖ κ) p) = selfOverlap D q p := by
        rw [Kernel.prod_apply, show ov = _ from rfl, integral_overlap_spin_product]
        simp only [hp, selfOverlap, vectorSelfOverlap, EuclideanSpace.real_norm_sq_eq, spinMean]
        ring
      change (∫ z, W (e p) * (ov z - enteringSelf D q (e p).1 (e p).2) ∂(κ ×ₖ κ) p) = 0
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hO,
        integral_const, probReal_univ, smul_eq_mul, one_mul, enteringSelf_physicalLawForkEntrance D q,
        sub_self, mul_zero]

private theorem two_abs_mul_le (x y : ℝ) : 2 * (|x| * |y|) ≤ x^2 + y^2 := by
  nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

private theorem mixed_thermal_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (clipEstimate : ClipEstimatesStatement) (P : Measure Ω) (X R S : Ω → ℝ)
    {T m : ℝ} (hT : 0 ≤ T)
    (hR : Integrable (fun ω => R ω ^ 2) P) (hS : Integrable (fun ω => S ω ^ 2) P)
    (hfull : Integrable (fun ω => (clip T (X ω + R ω) - m) * X ω * S ω) P)
    (hbase : Integrable (fun ω => (clip T (X ω) - m) * X ω * S ω) P)
    (hzero : ∫ ω, (clip T (X ω) - m) * X ω * S ω ∂P = 0) :
    |∫ ω, (clip T (X ω + R ω) - m) * X ω * S ω ∂P| ≤
      (2 * T) * ((∫ ω, R ω ^ 2 ∂P) + (∫ ω, S ω ^ 2 ∂P)) := by
  have he :
      (∫ ω, (clip T (X ω + R ω) - m) * X ω * S ω ∂P) =
        ∫ ω, (clip T (X ω + R ω) - clip T (X ω)) * X ω * S ω ∂P := by
    have hdiff : (fun ω => (clip T (X ω + R ω) - clip T (X ω)) * X ω * S ω) =
        (fun ω => (clip T (X ω + R ω) - m) * X ω * S ω) -
          (fun ω => (clip T (X ω) - m) * X ω * S ω) := by
      funext ω
      simp only [Pi.sub_apply]
      ring
    rw [hdiff]
    change _ = ∫ ω, (clip T (X ω + R ω) - m) * X ω * S ω -
      (clip T (X ω) - m) * X ω * S ω ∂P
    rw [integral_sub hfull hbase, hzero, sub_zero]
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_add hR hS, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    ((hR.add hS).const_mul (2 * T)) (Filter.Eventually.of_forall fun ω => ?_)
  have hclip : |X ω| * |clip T (X ω + R ω) - clip T (X ω)| ≤ 4 * T * |R ω| :=
    (clipEstimate T hT (X ω) (R ω)).2
  simp only [abs_mul]
  calc
    _ = (|X ω| * |clip T (X ω + R ω) - clip T (X ω)|) * |S ω| := by ring
    _ ≤ (4 * T * |R ω|) * |S ω| :=
      mul_le_mul_of_nonneg_right hclip (abs_nonneg _)
    _ = (2 * T) * (2 * (|R ω| * |S ω|)) := by ring
    _ ≤ (2 * T) * (R ω ^ 2 + S ω ^ 2) :=
      mul_le_mul_of_nonneg_left (two_abs_mul_le _ _) (by positivity)

set_option backward.isDefEq.respectTransparency false in

theorem physicalComponent_mixedAtEarlier_leV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (clipEstimates : ClipEstimatesStatement)
    {p q : Level} (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (thermalSecond : Bool)
    (hMeet : let X := A.val.summand u v
      pairMeet X.history.original X.first = q ∧ pairMeet X.history.original X.second = q)
    (hSame : ∀ᵐ y ∂physicalSummandLaw D (A.val.summand u v) 2 3,
      y.2.2 1 = y.2.2 0 ∧ y.2.2 2 = y.2.2 0) :
    let X := A.val.summand u v
    let a := if thermalSecond then OverlapPart.prefix else OverlapPart.thermal
    let b := if thermalSecond then OverlapPart.thermal else OverlapPart.prefix
    |physicalComponentMoment (D := D) q X a b .whole| ≤
      4 * signedMesh D * thermalMoment D q := by
  intro X a b
  let μ := physicalSummandLaw D X 2 3
  let G := X.history.original
  let Ω := ObservedTreeSample D.N X.arity 3
  let T := signedMesh D
  let M := 1 + |expectedSelfOverlap D q|
  let j : Fin 3 := if thermalSecond then 2 else 1
  let ab := X.pair 2 3 j
  let E (z : RowEntrance D.N) := enteringSelf D q z.1 z.2 - expectedSelfOverlap D q
  let B : Ω → ℝ := fun y => E (y.1, y.2.2 0)
  let U : Ω → ℝ := fun y => physicalPairPart D G (X.original 2, X.original 3) y.1 y.2.1 (y.2.2 0) .thermal
  let S : Ω → ℝ := fun y => physicalPairPart D G ab y.1 y.2.1 (y.2.2 j) .thermal
  let W (z : RowEntrance D.N) := (clip T (E z) - clipMean D q) * E z
  have hT : 0 ≤ T := signedMesh_nonneg D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : Measurable E := (measurable_enteringSelf_uncurry D q).sub measurable_const
  have hEbound (z) : |E z| ≤ M := (abs_sub _ _).trans
    (add_le_add (enteringSelf_abs_le_oneV6 D q z.1 z.2) le_rfl)
  have hClipMeas : Measurable (clip T) := measurable_const.max (measurable_const.min measurable_id)
  have hW : Measurable W := ((hClipMeas.comp hE).sub measurable_const).mul hE
  have hWbound (z) : |W z| ≤ 2*T*M := by
    have hcomp : |clip T (E z) - clipMean D q| ≤ 2*T :=
      (abs_sub _ _).trans (by linarith only [absClip_le hT (E z), clipMean_abs_leV6 D q])
    rw [show W z = _ from rfl, abs_mul]
    exact mul_le_mul hcomp (hEbound z) (abs_nonneg _) (by positivity)
  have hprotected : pairMeet G (X.original 2, X.original 3) = q :=
    protectedAppend_protectedMeetV6 A u v
  have hthermal : pairMeet G ab = q := by
    cases thermalSecond
    · exact hMeet.1
    · exact hMeet.2
  have hentry (i : Fin 3) : Measurable (fun y : Ω => (y.1, y.2.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hBmeas : Measurable B := hE.comp (hentry 0)
  have hSp (s t : Fin X.arity) : Measurable (fun y : Ω => overlap D.N (y.2.1 s) (y.2.1 t)) := by
    have hpair : Measurable (fun y : Ω => (y.2.1 s, y.2.1 t)) :=
      ((measurable_pi_apply s).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply t).comp measurable_snd.fst)
    exact (measurable_of_finite (fun p : Configuration D.N × Configuration D.N => overlap D.N p.1 p.2)).comp hpair
  have hResidualMeas (pair : Fin X.arity × Fin X.arity) (slot : Fin 3) :
      Measurable (fun y : Ω => physicalPairPart D G pair y.1 y.2.1 (y.2.2 slot) .thermal) := by
    change Measurable (fun y : Ω => overlap D.N (y.2.1 pair.1) (y.2.1 pair.2) -
      enteringSelf D (pairMeet G pair) y.1 (y.2.2 slot))
    have hm := (measurable_enteringSelf_uncurry D (pairMeet G pair)).comp (hentry slot)
    exact (hSp pair.1 pair.2).sub hm
  have hSmeas : Measurable S := hResidualMeas ab j
  have hUmeas : Measurable U := hResidualMeas (X.original 2, X.original 3) 0
  have hSbound (y : Ω) : |S y| ≤ 2 := by
    change |overlap D.N (y.2.1 ab.1) (y.2.1 ab.2) - enteringSelf D (pairMeet G ab) y.1 (y.2.2 j)| ≤ 2
    exact (abs_sub _ _).trans (by
      linarith only [abs_vectorOverlap_le_one D.positiveSize (y.2.1 ab.1) (y.2.1 ab.2),
        enteringSelf_abs_le_oneV6 D (pairMeet G ab) y.1 (y.2.2 j)])
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability _ _ _ _
    ((Marked.normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  have hInt (L : Ω → ℝ) (hL : Measurable L) :
      Integrable (fun y => (clip T (L y) - clipMean D q) * B y * S y) μ := by
    have hm : Measurable (fun y => (clip T (L y) - clipMean D q) * B y * S y) :=
      (((hClipMeas.comp hL).sub measurable_const).mul hBmeas).mul hSmeas
    apply (integrable_const (μ := μ) (2*T*M*2)).mono' hm.aestronglyMeasurable
    exact .of_forall fun y => by
      simp only [Real.norm_eq_abs, abs_mul]
      have hc : |clip T (L y) - clipMean D q| ≤ 2*T :=
        (abs_sub _ _).trans (by linarith only [absClip_le hT (L y), clipMean_abs_leV6 D q])
      exact mul_le_mul (mul_le_mul hc (hEbound _) (abs_nonneg _) (by positivity)) (hSbound y)
        (abs_nonneg _) (by positivity)
  have hZero : (∫ y, (clip T (B y) - clipMean D q) * B y * S y ∂μ) = 0 := by
    have hz := physicalSummand_weightedThermal_eq_zeroV6 domain hρ X j (A.val.pair_neV6 u v j) W hW hWbound
    calc
      _ = ∫ y, W (y.1, y.2.2 j) * S y ∂μ := by
        apply integral_congr_ae
        filter_upwards [hSame] with y hy
        have hf : y.2.2 j = y.2.2 0 := by
          cases thermalSecond
          · exact hy.1
          · exact hy.2
        change W (y.1, y.2.2 0) * S y = W (y.1, y.2.2 j) * S y
        rw [hf]
      _ = 0 := hz
  have hU2 : Integrable (fun y => U y ^ 2) μ :=
    physicalSummand_thermalSquare_integrableV6 X (X.original 2, X.original 3) 0
  have hS2 : Integrable (fun y => S y ^ 2) μ :=
    physicalSummand_thermalSquare_integrableV6 X ab j
  have hUs : (∫ y, U y ^ 2 ∂μ) = physicalThermalSquare D q := by
    have h := physicalSummand_thermalSquare_eqV6 domain hρ X 2 3 0 (A.val.pair_neV6 u v 0)
    change (∫ y, U y ^ 2 ∂μ) = physicalThermalSquare D (pairMeet G (X.original 2, X.original 3)) at h
    rwa [hprotected] at h
  have hSs : (∫ y, S y ^ 2 ∂μ) = physicalThermalSquare D q := by
    have h := physicalSummand_thermalSquare_eqV6 domain hρ X 2 3 j (A.val.pair_neV6 u v j)
    change (∫ y, S y ^ 2 ∂μ) = physicalThermalSquare D (pairMeet G ab) at h
    rwa [hthermal] at h
  have hComp := mixed_thermal_integral_bound clipEstimates μ B U S hT hU2 hS2
    (hInt (B + U) (hBmeas.add hUmeas)) (hInt B hBmeas) hZero
  have hResult : physicalComponentMoment (D := D) q X a b .whole =
      ∫ y, (clip T (B y + U y) - clipMean D q) * B y * S y ∂μ := by
    unfold physicalComponentMoment
    apply integral_congr_ae
    filter_upwards [hSame] with y hy
    have hBU : B y + U y = overlap D.N (y.2.1 (X.original 2)) (y.2.1 (X.original 3)) -
        expectedSelfOverlap D q := by
      dsimp [B, E, U, physicalPairPart]
      rw [hprotected]
      ring
    have hf : protectedValue q X y.2.1 = clip T (B y + U y) - clipMean D q := by rw [hBU]; rfl
    change protectedValue q X y.2.1 * physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) a *
      physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) b = _
    rw [← hf]
    cases thermalSecond
    · have hp : physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .prefix = B y := by
        dsimp [physicalPairPart, B, E]
        rw [hMeet.2, hy.2]
      change protectedValue q X y.2.1 * S y *
        physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .prefix = _
      rw [hp]
      ring
    · have hp : physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .prefix = B y := by
        dsimp [physicalPairPart, B, E]
        rw [hMeet.1, hy.1]
      change protectedValue q X y.2.1 *
        physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .prefix * S y = _
      rw [hp]
  rw [hResult]
  refine hComp.trans ?_
  rw [hUs, hSs]
  have hb : physicalThermalSquare D q ≤ thermalMoment D q := by
    unfold thermalMoment
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left hb hT]

set_option maxHeartbeats 450000 in
private theorem classifiedParts_four (strict : Bool) (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ProtectedReuseChoiceV2.classifiedParts strict O Q f 4 =
      if (if strict then O = .earlier ∧ Q = .earlier else
        atNamedOriginal O ∧ atNamedOriginal Q) then
        f .prefix .thermal .whole + f .thermal .prefix .whole else 0 := by
  classical
  cases O <;> cases Q <;> cases strict <;>
    simp [ProtectedReuseChoiceV2.classifiedParts, componentClass, atNamedOriginal]

private theorem mixedClass_four {strict : Bool} {O Q : TestedOrigin}
    (h : if strict then O = .earlier ∧ Q = .earlier else atNamedOriginal O ∧ atNamedOriginal Q)
    (b : Bool) : componentClass strict O Q
      (if b then .prefix else .thermal) (if b then .thermal else .prefix) .whole = some 4 := by
  cases strict <;> cases b <;> cases O <;> cases Q <;> simp_all [componentClass, atNamedOriginal]

theorem componentClass_four_leV6 (clipEstimates : ClipEstimatesStatement)
    (entry : PairedOriginalMixedEntranceV6Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (hTag : tag ≠ .ordinary)
    (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    {p q : Level} (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hqp : q < p) (strict : Bool) :
    let pair := protectedReuseSelectionOfRealizedV6 D source realized p q hq.2.1 hqp hp.2.2
    let r := if strict then p else q
    |componentClassValueWith D q (pair.originalAppendV6 strict).val strict 4| ≤
      (550128 * D.β ^ 4 * signedMesh D) * (thermalMoment D r + thermalMoment D q) := by
  intro pair r
  let A := pair.originalAppendV6 strict
  let B := thermalMoment D r + thermalMoment D q
  let T := signedMesh D
  have hT : 0 ≤ T := signedMesh_nonneg D
  have hB : 0 ≤ B := add_nonneg (thermalMoment_nonneg _ _) (thermalMoment_nonneg _ _)
  have hBq : thermalMoment D q ≤ B := le_add_of_nonneg_left (thermalMoment_nonneg _ _)
  have clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have ht := Marked.trialVarianceTransportV4 D K tag domain.2.2
    cases tag
    · exact (hTag rfl).elim
    · exact ht
    · exact ht
  have htest (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
      (hu : legalMove D A.val.base.skeleton u)
      (hv : legalMove D (u.apply A.val.first).after.skeleton v) :
      let X := A.val.summand u v
      |ProtectedReuseChoiceV2.classifiedParts strict (X.history.testedOrigin X.first)
          (X.history.testedOrigin X.second) (physicalComponentMoment (D := D) q X) 4| ≤ 8*T*B := by
    intro X
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    change |ProtectedReuseChoiceV2.classifiedParts strict O Q _ 4| ≤ _
    rw [classifiedParts_four]
    by_cases h : if strict then O = .earlier ∧ Q = .earlier else atNamedOriginal O ∧ atNamedOriginal Q
    · rw [ite_eq_left h]
      have hf := protectedAppend_originalMeetLevelsV6 A u v hu hv X.first
      have hs := protectedAppend_originalMeetLevelsV6 A u v hu hv X.second
      have hMeet : pairMeet X.history.original X.first = q ∧ pairMeet X.history.original X.second = q := by
        by_cases hstrict : strict = true
        · have hh : O = .earlier ∧ Q = .earlier := by simpa only [hstrict, ite_true] using h
          exact ⟨hf.1 hh.1, hs.1 hh.2⟩
        · have hh : atNamedOriginal O ∧ atNamedOriginal Q := by simpa [hstrict] using h
          have hqr : r = q := by simp [r, hstrict]
          exact ⟨hh.1.elim hf.1 (fun ho => (hf.2 ho).trans hqr),
            hh.2.elim hs.1 (fun ho => (hs.2 ho).trans hqr)⟩
      have hp₁ := physicalComponent_mixedAtEarlier_leV6 domain hρ clipEstimates A u v true hMeet
        (entry D K tag domain source realized p q hp hq hqp strict u v hu hv true (mixedClass_four h true))
      have hp₂ := physicalComponent_mixedAtEarlier_leV6 domain hρ clipEstimates A u v false hMeet
        (entry D K tag domain source realized p q hp hq hqp strict u v hu hv false (mixedClass_four h false))
      exact (abs_add_le _ _).trans ((add_le_add hp₁ hp₂).trans (by
        change 4*T*thermalMoment D q + 4*T*thermalMoment D q ≤ _
        nlinarith only [mul_le_mul_of_nonneg_left hBq hT]))
    · rw [ite_eq_right h, abs_zero]
      positivity
  change |sourcePrefactor D true * A.val.integral (fun u v =>
    let X := A.val.summand u v
    scalarSourceCumulant D X 0 1 * ProtectedReuseChoiceV2.classifiedParts strict
      (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
      (physicalComponentMoment (D := D) q X) 4)| ≤ _
  rw [abs_mul]
  calc
    _ ≤ D.β ^ 4 * ((73 * 157) * (6 * (8*T*B))) := by
      refine mul_le_mul (sourcePrefactor_abs_le_beta_four D) ?_ (abs_nonneg _) (by positivity)
      apply connectedAppends_abs_le_legalV6 A.val _ (by positivity)
      intro u hu v hv
      dsimp only
      rw [abs_mul]
      exact mul_le_mul (scalarSourceCumulant_abs_le Marked.normalizedRowLawsV3.1
        clock.1.2.2.2.2.1.monotone clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1 clock.2 _ 0 1)
        (htest u v hu hv) (abs_nonneg _) (by norm_num)
    _ = _ := by dsimp [T, B]; ring

end SKUpper
