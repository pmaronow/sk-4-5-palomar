module
public import UCenterKinematics
public import UActualNormalizer
public import SKUpper.MarkedAdapters.RoundedRankLawV4
public import SKUpper.MarkedAdapters.FiniteRootPairPassV4
public import SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700.Main
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.MarkedAdapters.FiniteRootPairPassV4
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory SKUpper SKUpper.Marked SKUpper.Marked.FiveScore
  FourPapersCommon QuantitativePaper
open scoped Topology Classical NNReal ENNReal BigOperators

namespace SKSharp
noncomputable section

open SourceConstruction
open private roundedGraftTestValue abs_roundedGraftTestValue_le twoProbeClock_uniformLipschitz
  continuous_sourceAxis from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private appendLabel oldFresh_labelPattern oldFresh_contactTable oldFreshLabel
  freshLabels_injective measurable_roundedGraft_of_contactTable measurable_contactTable
  twoExit_contactTable future_contactTable roundedGraft_ae_of_chart from SKUpper.MarkedAdapters.RoundedRankLawV4
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks
open private finiteSpinNumerator_continuous from SKUpper.MarkedAdapters.FiniteRootPairPassV4
open private profileMoment_increment_bound norm_derivWithin_unit_le from
  SKUpper.W.K_marked_finite_profile_score_bound_27f2e0cdf700.Main

set_option maxHeartbeats 1600000

theorem actualRoundedWithinSections (D : Trial) (clock : VarianceClockGeometry D)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (η : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    RoundedWithinSections D (choices k H) η color P (sourceMesh H.original) := by
  classical
  intro j
  let A := choices k H
  let T := H.skeleton
  let M := sourceMesh H.original
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let addr := choiceAddress D T
  let b : Set (AddressChoice H.vertices) := {x | legalChoice D T x}
  let r : Set ℝ := Ioo 0 (1-D.s)
  let graft := fun B : AddressedAppend H => roundedGraftTestValue D B η color P M j
  let _ := finite_addressRankMeasure D T
  let _ := freeRanks_finite D
  have geom : CanonicalAppendGeometry A := (realized k H hk).1
  have hR := admissible_rounded _ ((rows_of_clockGeometry D clock).1 η) M j
  have hb : MeasurableSet b := measurable_legalChoice D T
  have hr : MeasurableSet r := measurableSet_Ioo
  have hbAe : ∀ᵐ x ∂ω, x ∈ b := (addressRankMeasureLaw D _ _ T hk).2.1
  have hrAe : ∀ᵐ x ∂ν, x ∈ r := ae_restrict_mem hr
  have hpAe : ∀ᵐ x ∂ω.prod ω, x ∈ b ×ˢ b := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hb.prod hb)).mpr
    filter_upwards [hbAe] with a ha
    filter_upwards [hbAe] with c hc
    exact ⟨ha,hc⟩
  have hprAe : ∀ᵐ x ∂ω.prod ν, x ∈ b ×ˢ r := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hb.prod hr)).mpr
    filter_upwards [hbAe] with a ha
    filter_upwards [hrAe] with w hw
    exact ⟨ha,hw⟩
  have ha : Measurable addr := measurable_choiceAddress D T
  have meet := measurable_addressMeetV4 T
  have fresh (i : Fin k) : Measurable (fun x : b => graft (A.oldFresh i x.val)) := by
    let p := fun _ : b => oldTerminal H i
    let q := fun x : b => addr x.val
    have hp : Measurable p := measurable_const
    have hq : Measurable q := ha.comp measurable_subtype_coe
    have geo (x : b) : OldFreshGeometry D H i x.val (A.oldFresh i x.val) :=
      geom.2.1 i x.val x.property
    have hPattern (x : b) (a c : AppendLabel k) :
        appendLabel (A.oldFresh i x.val) a = appendLabel (A.oldFresh i x.val) c ↔
          oldFreshLabel i a = oldFreshLabel i c := by
      obtain ⟨_, _, same, fr, _, _⟩ := geo x
      exact oldFresh_labelPattern _ same fr a c
    exact measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hp hq (meet.comp (hp.prodMk hq)) (meet.comp (hq.prodMk hp)))
      (fun x y a c => (hPattern x a c).trans (hPattern y a c).symm)
      (fun x a c => oldFresh_contactTable D _ i x.val x.property (geo x) M j a c)
  have separate : Measurable (fun x : b ×ˢ b => graft (A.separate x.val.1 x.val.2)) := by
    let p := fun x : b ×ˢ b => addr x.val.1
    let q := fun x : b ×ˢ b => addr x.val.2
    have hp : Measurable p := ha.comp (measurable_fst.comp measurable_subtype_coe)
    have hq : Measurable q := ha.comp (measurable_snd.comp measurable_subtype_coe)
    have geo (x : b ×ˢ b) : SeparateGeometry D H x.val.1 x.val.2 (A.separate x.val.1 x.val.2) :=
      geom.2.2.1 _ _ x.property.1 x.property.2
    have inj (x : b ×ˢ b) : Function.Injective (appendLabel (A.separate x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    apply measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hp hq (meet.comp (hp.prodMk hq)) (meet.comp (hq.prodMk hp)))
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
    intro x a c
    obtain ⟨_,_,placedP,placedQ,f₁,f₂,dist,_,_⟩ := geo x
    exact twoExit_contactTable _ (choice_legalAddress x.property.1) (choice_legalAddress x.property.2)
      placedP placedQ f₁ f₂ dist M j a c
  have same : Measurable (fun x : b => graft (A.same x.val)) := by
    let q := fun x : b => addr x.val
    have hq : Measurable q := ha.comp measurable_subtype_coe
    have geo (x : b) : SameGeometry D H x.val (A.same x.val) := geom.2.2.2.1 x.val x.property
    have inj (x : b) : Function.Injective (appendLabel (A.same x.val)) := by
      obtain ⟨_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    apply measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hq hq (meet.comp (hq.prodMk hq)) (meet.comp (hq.prodMk hq)))
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
    intro x a c
    obtain ⟨_,placed,f₁,f₂,dist,_,_⟩ := geo x
    have legal := choice_legalAddress x.property
    exact twoExit_contactTable _ legal legal placed placed f₁ f₂ dist M j a c
  let mask : Set (AddressChoice H.vertices × ℝ) :=
    {x | M.round j (addr x.1).2 < M.round j (freeQuantile D x.2)}
  let strict := (b ×ˢ r) ∩ mask
  have hq : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hmask : MeasurableSet mask := measurableSet_lt
    ((M.measurable j).comp (measurable_snd.comp (ha.comp measurable_fst)))
    ((M.measurable j).comp (hq.comp measurable_snd))
  have hstrict : MeasurableSet strict := (hb.prod hr).inter hmask
  have branch : Measurable (fun x : strict => graft (A.branch x.val.1 x.val.2)) := by
    let p := fun x : strict => addr x.val.1
    let q := fun x : strict => freeQuantile D x.val.2
    have hp : Measurable p := ha.comp (measurable_fst.comp measurable_subtype_coe)
    have hq' : Measurable q := hq.comp (measurable_snd.comp measurable_subtype_coe)
    have geo (x : strict) : FutureGeometry D H x.val.1 x.val.2 (A.branch x.val.1 x.val.2) :=
      geom.2.2.2.2.1 _ _ x.property.1.1 x.property.1.2
        (lt_of_not_ge fun h => x.property.2.not_ge (M.monotone j h))
    have inj (x : strict) : Function.Injective (appendLabel (A.branch x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,_,_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    exact measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hp hp hq' hq')
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
      (fun x a c => future_contactTable D _ _ _ x.property.1.1 (geo x) M j a c)
  refine ⟨fun i => roundedGraft_ae_of_chart hb hbAe (fresh i),
    roundedGraft_ae_of_chart (hb.prod hb) hpAe separate, ?_, ?_⟩
  · exact ((Paper.parisiCDF_monotone (D.profile.val.map (M.round j))).measurable.comp
      (measurable_subtype_coe.comp ((M.measurable j).comp (measurable_snd.comp ha)))).aestronglyMeasurable.mul
        (roundedGraft_ae_of_chart hb hbAe same)
  · have hExt := branch.dite (measurable_const (a := (0 : ℝ))) hstrict
    apply hExt.aestronglyMeasurable.congr
    filter_upwards [hprAe] with x hx
    change (if h : x ∈ strict then graft (A.branch (⟨x,h⟩ : strict).val.1 (⟨x,h⟩ : strict).val.2)
      else 0) = if M.round j (addr x.1).2 < M.round j (freeQuantile D x.2) then
        graft (A.branch x.1 x.2) else 0
    by_cases hm : M.round j (addr x.1).2 < M.round j (freeQuantile D x.2)
    · have h : x ∈ strict := ⟨hx,hm⟩
      rw [dite_eq_left h, ite_eq_left hm]
    · have h : x ∉ strict := fun hx => hm hx.2
      rw [dite_eq_right h, ite_eq_right hm]

theorem actualFiniteAxis_continuous (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (T : OriginalTree k)
    (P : SourceTest D k) :
    (Continuous fun x => rootNormalizer (M.row (twoProbeRow D (sourceAxis ζ color x)) j)) ∧
    Continuous (fun x => rowTestValue D (M.row (twoProbeRow D (sourceAxis ζ color x)) j)
      (M.tree T j) P) := by
  let R := fun x => M.row (twoProbeRow D (sourceAxis ζ color x)) j
  have rows (x : ℝ) := (rows_of_clockGeometry D clock).1 (sourceAxis ζ color x)
  have hr (x : ℝ) : AdmissibleRow (R x) := admissible_rounded _ (rows x) M j
  obtain ⟨G,hMeet,hMass⟩ := retainedProfile_supportingTreeV3 M T j
  have mass (x : ℝ) : rowTestValue D (R x) G (fun _ => 1) = 1 := by
    let _ : IsProbabilityMeasure (rawLaw (R x) G.level G.tree) :=
      (normalizedRowLawsV3.1 _ _ (hr x)).2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    simp [rowTestValue]
  have hz : Continuous (fun x => rootNormalizer (R x)) :=
    (finiteSpinNumerator_continuous D M j ζ color G (fun _ => 1) rows hMass
      1 zero_le_one (by simp)).congr fun x => by change _ * rowTestValue D (R x) G _ = _; rw [mass,mul_one]
  refine ⟨hz, ?_⟩
  obtain ⟨C,hC⟩ := (Set.finite_range fun σ => |P σ|).bddAbove
  have hC0 : 0 ≤ C := (abs_nonneg (P fun _ _ => false)).trans (hC ⟨_,rfl⟩)
  have h := finiteSpinNumerator_continuous D M j ζ color G P rows hMass C hC0 fun σ => hC ⟨_,rfl⟩
  have hne (x : ℝ) : rootNormalizer (R x) ≠ 0 :=
    (normalizedRowLawsV3.1 _ _ (hr x)).2.2.2.2.2.2.1.ne'
  apply (h.div hz hne).congr
  intro x
  change (rootNormalizer (R x) * rowTestValue D (R x) G P) / rootNormalizer (R x) = _
  rw [mul_comm,mul_div_cancel_right₀ _ (hne x)]
  exact rowTestValue_eq_of_labelled_meetsV4 D (R x) (hr x) _ _ P hMeet

def actualFiniteAxisScore (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2)
    (P : SourceTest D k) (j : ℕ) (x : ℝ) : ℝ :=
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
    roundedWithinEvaluation D A η color P M j)

private theorem continuous_bounded_integral {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Level → Ω → ℝ} (B : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (F r) μ) (hb : ∀ r z, ‖F r z‖ ≤ B)
    (hc : ∀ z, Continuous (fun r => F r z)) :
    Continuous (fun r => ∫ z, F r z ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro r
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (.of_forall hm) (.of_forall fun u => .of_forall (hb u))
    (integrable_const _) (.of_forall fun z => (hc z).tendsto r)

theorem actualFiniteScore_continuous (D : Trial) (clock : VarianceClockGeometry D) (source : SourceChoices D) (realized : RealizedSourceChoices D source)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) (j : ℕ) :
    ContinuousOn (actualFiniteAxisScore D (source k H) ζ color P j) (Icc 0 1) := by
  classical
  let A := source k H
  let M := sourceMesh H.original
  let η := fun x : Level => sourceAxis ζ color (x : ℝ)
  let F := fun x : Level => roundedWithinTerms D A (η x) color P M j
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := SKUpper.Marked.freeRanks_finite D
  have sec (x : Level) := actualRoundedWithinSections D clock source realized H hk (η x) color P j
  obtain ⟨C,hC⟩ := (Set.finite_range fun σ => |P σ|).bddAbove
  have hC0 : 0 ≤ C := (abs_nonneg (P fun _ _ => false)).trans (hC ⟨_,rfl⟩)
  have hb (B : AddressedAppend H) (x : Level) :
      ‖roundedGraftTestValue D B (η x) color P M j‖ ≤ C * 2 := by
    rw [Real.norm_eq_abs]
    exact abs_roundedGraftTestValue_le D B (η x) color P M j
      ((rows_of_clockGeometry D clock).1 _) C hC0 (fun σ => hC ⟨_,rfl⟩)
  have hc (B : AddressedAppend H) :
      Continuous (fun x : Level => roundedGraftTestValue D B (η x) color P M j) :=
    ((actualFiniteAxis_continuous D clock ζ color M j B.after.original _).2).comp continuous_subtype_val
  have old : Continuous (fun x : Level =>
      ∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else (F x).oldPair i l) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro l _
    by_cases h : i = l
    · simp only [h,ite_true]
      exact continuous_const
    · simpa only [F,roundedWithinTerms,ite_eq_right h,dite_eq_left h] using hc (A.oldPair i l h)
  have fresh : Continuous (fun x : Level => ∑ i : Fin k, ∫ a, (F x).oldFresh i a ∂ω) :=
    continuous_finsetSum _ fun i _ => continuous_bounded_integral (C*2)
      (fun x => (sec x).1 i) (fun x a => hb (A.oldFresh i a) x) (fun a => hc (A.oldFresh i a))
  have sep : Continuous (fun x : Level => ∫ p, (F x).separate p.1 p.2 ∂ω.prod ω) :=
    continuous_bounded_integral (C*2) (fun x => (sec x).2.1)
      (fun x p => hb (A.separate p.1 p.2) x) (fun p => hc (A.separate p.1 p.2))
  have same : Continuous (fun x : Level => ∫ a, (F x).same a ∂ω) := by
    apply continuous_bounded_integral (C*2) (fun x => (sec x).2.2.1)
    · intro x a
      dsimp only [F,roundedWithinTerms]
      rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hb (A.same a) x)
    · exact fun a => (hc (A.same a)).const_mul _
  have branch : Continuous (fun x : Level => ∫ p, (F x).branch p.1 p.2 ∂ω.prod ν) := by
    apply continuous_bounded_integral (C*2) (fun x => (sec x).2.2.2)
    · intro x p
      dsimp only [Function.uncurry,F,roundedWithinTerms]
      split_ifs
      · exact hb (A.branch p.1 p.2) x
      · rw [norm_zero]; positivity
    · intro p
      by_cases h : M.round j (choiceAddress D H.skeleton p.1).2 < M.round j (freeQuantile D p.2)
      · change Continuous (fun x : Level => if M.round j (choiceAddress D H.skeleton p.1).2 < M.round j (freeQuantile D p.2) then roundedGraftTestValue D (A.branch p.1 p.2) (η x) color P M j else 0)
        simpa only [ite_eq_left h] using hc (A.branch p.1 p.2)
      · change Continuous (fun x : Level => if M.round j (choiceAddress D H.skeleton p.1).2 < M.round j (freeQuantile D p.2) then roundedGraftTestValue D (A.branch p.1 p.2) (η x) color P M j else 0)
        simp only [ite_eq_right h]
        exact continuous_const
  have hz : Continuous (fun x : Level => rootNormalizer (M.row (twoProbeRow D (η x)) j)) :=
    ((actualFiniteAxis_continuous D clock ζ color M j H.original P).1).comp continuous_subtype_val
  rw [continuousOn_iff_continuous_domRestrict]
  exact hz.mul (((((old.sub (fresh.const_mul 2)).add sep).add same).add branch).const_mul _)

private theorem actualNumeratorLimit_continuous (D : Trial) (clock : VarianceClockGeometry D) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    ContinuousOn (fun x => withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color x))
      (Icc (0 : ℝ) 1) := by
  have hL := (actualExtendedMean_regular D clock).2
  obtain ⟨M, hM⟩ := twoProbeClock_uniformLipschitz D hL
  exact ((continuous_withinPhysicalSlope D (rows_of_clockGeometry D clock).1
    M hM (choices k H) color P (fun η => (realized k H hk).2 η color P)).comp
      (continuous_sourceAxis ζ color)).continuousOn

private theorem actualNumeratorScore_limit (D : Trial) (clock : VarianceClockGeometry D) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (hSections : ∀ x ∈ Icc (0 : ℝ) 1, RoundedWithinSections D (choices k H)
      (sourceAxis ζ color x) color P (sourceMesh H.original))
    (hFinite : ∀ j x, x ∈ Icc (0 : ℝ) 1 →
      let M := sourceMesh H.original
      let η := sourceAxis ζ color x
      HasDerivWithinAt (profileMoment D H ζ color P j)
        (rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D / 2 *
          roundedWithinEvaluation D (choices k H) η color P M j)) (Icc 0 1) x) :
    profileSlopeLimit (profileMoment D H ζ color P)
      (fun x => withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color x)) := by
  refine ⟨fun x hx => ?_, actualNumeratorLimit_continuous D clock choices realized H hk ζ color P⟩
  have hL := (actualExtendedMean_regular D clock).2
  let η := sourceAxis ζ color x
  let M := sourceMesh H.original
  have hr := (rows_of_clockGeometry D clock).1 η
  have ht := tendsto_roundedWithinEvaluation D (choices k H) η color P M hr hL.continuous
    ((realized k H hk).2 η color P) (hSections x hx)
  have hl := (rounded_root_value _ hr M).mul (ht.const_mul (incidentVariance D / 2))
  apply hl.congr
  intro j
  exact ((hFinite j x hx).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)).symm

def ActualInteriorNumeratorHeatOn (D : Trial) : Prop :=
  ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ ζ color (P : SourceTest D k)
      (j : ℕ) (x : ℝ), x ∈ Ioo 0 1 →
      HasDerivAt (profileMoment D H ζ color P j)
        (actualFiniteAxisScore D (choices k H) ζ color P j x) x

theorem actualSourceNumeratorHeat_of_interior (D : Trial) (clock : VarianceClockGeometry D)
    (finite : ActualInteriorNumeratorHeatOn D) : ActualSourceNumeratorHeatOn D := by
  intro choices realized k H hk ζ color P
  let F := profileMoment D H ζ color P
  let S := actualFiniteAxisScore D (choices k H) ζ color P
  let R := fun x => twoProbeRow D (sourceAxis ζ color x)
  let M := sourceMesh H.original
  have haxis (j : ℕ) := actualFiniteAxis_continuous D clock ζ color M j H.original P
  have hF (j : ℕ) : Continuous (F j) := (haxis j).1.mul (haxis j).2
  have hS (j : ℕ) : ContinuousOn (S j) (Icc (0:ℝ) 1) :=
    actualFiniteScore_continuous D clock choices realized H hk ζ color P j
  have hDeriv (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (F j) (S j x) (Icc 0 1) x :=
    hasDerivWithinAt_Icc_of_continuous_derivative _ _ (hF j).continuousOn (hS j)
      (finite choices realized k H hk ζ color P j) x hx
  have hEq (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : profileSlope F j x = S j x :=
    (hDeriv j x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  obtain ⟨hM,hL⟩ := actualExtendedMean_regular D clock
  obtain ⟨B,hB,hbound⟩ := profileMoment_increment_bound D hM hL H ζ color P
  have hSl (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖profileSlope F j x‖ ≤ B :=
    norm_derivWithin_unit_le hB (fun u hu v hv => hbound j u v hu hv) hx
  have hlim := actualNumeratorScore_limit D clock choices realized H hk ζ color P
    (fun x _ => actualRoundedWithinSections D clock choices realized H hk (sourceAxis ζ color x) color P) hDeriv
  have h := NumeratorCovariance.hasDerivWithinAt_of_bounded_slope_limits F (profileSlope F)
    (fun x => rootNormalizer (R x) * originalTestValue D (sourceAxis ζ color x) H.original P) _ B
    (fun j x hx => by rw [hEq j x hx]; exact hDeriv j x hx)
    (fun j => (hS j).congr (fun x hx => hEq j x hx)) hSl
    (fun x _ => rounded_numerator_value D H.original P _ ((rows_of_clockGeometry D clock).1 _) M)
    hlim.1 hlim.2 (ζ color).property
  have hHere : sourceAxis ζ color (ζ color : ℝ) = ζ := by
    unfold sourceAxis sourceParameter
    rw [projIcc_of_mem _ (ζ color).property,Function.update_eq_self]
  simpa only [R,withinPhysicalSlope,hHere] using h

end
end SKSharp
