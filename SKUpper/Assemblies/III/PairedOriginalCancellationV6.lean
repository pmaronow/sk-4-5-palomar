module
public import SKUpper.Assemblies.III.OriginalThermalRankSumsV6
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
public import SKUpper.Statements.III.PairedOriginalThermalV5
public import SKUpper.Statements.III.TaggedCumulantSums
public import SKUpper.Statements.I.HardTrialGeometry
public import SKUpper.Statements.I.MiddleTrialConstruction

@[expose] public section
noncomputable section

open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators ENNReal

namespace SKUpper

private theorem freeAtomless
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) (hn : tag ≠ .ordinary) :
    ∀ q : Level, freeMeasure D {q} = 0 := by
  cases tag with
  | ordinary => exact (hn rfl).elim
  | hard =>
    obtain ⟨hβ, _, hs, ht, μ, hf, ho, hp⟩ := h
    exact (hard.1 D K μ hβ ⟨hs, hf, ht⟩ ⟨hf, ho, hp⟩).2.1
  | middle =>
    obtain ⟨hβ, _, hs, ht, hf, μ, ho, hp⟩ := h
    exact (middle.1.2.2 D K μ hβ ⟨hs, hf, ht⟩ ho hp).2.1.2.1

private theorem outside_partner_zero
    (tags : TaggedCumulantSumsStatement)
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) (hn : tag ≠ .ordinary)
    {v k : ℕ} (T : MarkedSkeleton v k) {q inside : Fin (v + 1)}
    (hq : T.level q ∈ physicalInterior) (hi : inside ≠ 0)
    (hp : T.parent inside = q) :
    outsideChildGap D T q inside = vertexCharge D T q := by
  have ha : (freeMeasure D).real {T.level q} = 0 := by
    simp [Measure.real, freeAtomless hard middle h hn]
  have hz := (tags.2.2.2 D v k T q inside hq hi hp).2.1
  simp only [ha, mul_zero] at hz
  linarith only [hz]

private theorem addressMeasure_real_vertex {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) (q : Fin (v + 1)) :
    (addressMeasure D T).real {(q, T.level q)} = vertexCharge D T q := by
  let s : Set (TreeAddress v) := {(q, T.level q)}
  have hs : MeasurableSet s := measurableSet_singleton _
  have h (i : Fin (v + 1)) :
      (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i, T.level i) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map
          (fun z => (i,z))) s = if i = q then ENNReal.ofReal (vertexCharge D T i) else 0 := by
    have hm : Measurable (fun z : Level => (i,z)) := measurable_const.prodMk measurable_id
    have hpre : (fun z : Level => (i,z)) ⁻¹' s ∩
        Ioo (T.level (T.parent i)) (T.level i) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hlt⟩
      have e : (i,z) = (q,T.level q) := hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact lt_irrefl _ hlt.2
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hs,
      Measure.restrict_apply (hm hs), hpre, measure_empty, add_zero, Measure.dirac_apply' _ hs]
    by_cases hi : i = q <;> simp [hi, s]
  change (addressMeasure D T).real s = _
  unfold Measure.real addressMeasure
  rw [Measure.finsetSum_apply]
  simp_rw [h]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ q),
    ENNReal.toReal_ofReal ((addressMass D v k T hk).1 q)]

def outsideChildrenV6 {v k : ℕ} (T : MarkedSkeleton v k) (q inside : Fin (v + 1)) :
    Finset (Fin (v + 1)) :=
  Finset.univ.filter (fun i => i ≠ 0 ∧ T.parent i = q ∧ i ≠ inside)

def outsideSpinWeightV6 {v k : ℕ} (T : MarkedSkeleton v k)
    (q inside : Fin (v + 1)) (a : Fin k) : ℝ :=
  ∑ i ∈ outsideChildrenV6 T q inside, if onAncestry T i (T.terminal a) then 1 else 0

def outsideRankWeightV6 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (q inside : Fin (v + 1)) (b : AddressChoice v) : ℝ :=
  (∑ i ∈ outsideChildrenV6 T q inside,
    (choiceAddress D T ⁻¹' {a | onAncestry T i a.1}).indicator (fun _ => 1) b) +
    (choiceAddress D T ⁻¹' {(q, T.level q)}).indicator (fun _ => 1) b

private theorem outsideWeights_balanced
    (tags : TaggedCumulantSumsStatement)
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) (hn : tag ≠ .ordinary)
    {v k : ℕ} (T : MarkedSkeleton v k) (hk : 0 < k) {q inside : Fin (v + 1)}
    (hq : T.level q ∈ physicalInterior) (hi : inside ≠ 0) (hp : T.parent inside = q) :
    let ω := addressRankMeasure D T
    Integrable (outsideRankWeightV6 D T q inside) ω ∧
      (∑ a, outsideSpinWeightV6 T q inside a) = ∫ b, outsideRankWeightV6 D T q inside b ∂ω := by
  intro ω
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D T
  let F := choiceAddress D T
  let arm := fun i : Fin (v + 1) => {a : TreeAddress v | onAncestry T i a.1}
  let vertex : Set (TreeAddress v) := {(q, T.level q)}
  have harm (i) : MeasurableSet (arm i) :=
    measurable_fst (Set.to_countable {j | onAncestry T i j}).measurableSet
  have hvertex : MeasurableSet vertex := measurableSet_singleton _
  have hrank {s : Set (TreeAddress v)} (hs : MeasurableSet s) :
      Integrable ((F ⁻¹' s).indicator (fun _ => (1 : ℝ))) ω ∧
        (∫ b, (F ⁻¹' s).indicator (fun _ => (1 : ℝ)) b ∂ω) = (addressMeasure D T).real s := by
    have hs' := measurable_choiceAddress D T hs
    refine ⟨(integrable_const _).indicator hs', ?_⟩
    rw [integral_indicator hs', integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, measureReal_def, measureReal_def, ← addressRankMeasure_map,
      Measure.map_apply (measurable_choiceAddress D T) hs]
  have hsum := integrable_finsetSum (outsideChildrenV6 T q inside) (fun i _ => (hrank (harm i)).1)
  refine ⟨hsum.add (hrank hvertex).1, ?_⟩
  have hold (i : Fin (v + 1)) :
      (∑ a : Fin k, if onAncestry T i (T.terminal a) then (1 : ℝ) else 0) =
        (subtreeLabelCount T i : ℝ) := by
    rw [← Finset.sum_filter]
    simp [subtreeLabelCount]
  unfold outsideSpinWeightV6 outsideRankWeightV6
  rw [Finset.sum_comm, integral_add hsum (hrank hvertex).1,
    integral_finsetSum _ (fun i _ => (hrank (harm i)).1)]
  simp_rw [hold, (hrank (harm _)).2, (hrank hvertex).2]
  rw [addressMeasure_real_vertex D T hk]
  have hb := outside_partner_zero tags hard middle h hn T hq hi hp
  change (∑ i ∈ outsideChildrenV6 T q inside,
    ((subtreeLabelCount T i : ℝ) - (addressMeasure D T).real (arm i))) = _ at hb
  rw [Finset.sum_sub_distrib] at hb
  linarith only [hb]

def originalMixedPartnerV6 {v k : ℕ} (I O : Fin k → ℝ)
    (U V : AddressChoice v → ℝ) : WithinMove v k → ℝ
  | .oldPair i j _ => I i * O j + O i * I j
  | .oldFresh i b => I i * V b + O i * U b
  | .separate b c => U b * V c + V b * U c
  | .same _ | .branch _ _ => 0

private theorem withinMoveIntegral_originalMixedPartnerV6 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (I O : Fin k → ℝ) (U V : AddressChoice H.vertices → ℝ)
    (hdiag : ∀ i, I i * O i = 0)
    (hU : Integrable U (addressRankMeasure D H.skeleton))
    (hV : Integrable V (addressRankMeasure D H.skeleton)) :
    let ω := addressRankMeasure D H.skeleton
    withinMoveIntegral (D := D) H (originalMixedPartnerV6 I O U V) =
      2 * ((∑ i, I i) - ∫ b, U b ∂ω) * ((∑ i, O i) - ∫ b, V b ∂ω) := by
  intro ω
  have hold (i j : Fin k) :
      (if i = j then 0 else if h : i ≠ j then originalMixedPartnerV6 I O U V (.oldPair i j h) else 0) =
        I i * O j + O i * I j := by
    by_cases h : i = j
    · subst j
      simp [hdiag i, show O i * I i = 0 by rw [mul_comm, hdiag i]]
    · simp [h, originalMixedPartnerV6]
  have hfresh (i : Fin k) :
      (∫ b, originalMixedPartnerV6 I O U V (.oldFresh i b) ∂ω) =
      I i * (∫ b, V b ∂ω) + O i * (∫ b, U b ∂ω) := by
    simp only [originalMixedPartnerV6]
    rw [integral_add (hV.const_mul _) (hU.const_mul _), integral_const_mul, integral_const_mul]
  have hsep (b : AddressChoice H.vertices) :
      (∫ c, originalMixedPartnerV6 I O U V (.separate b c) ∂ω) =
      U b * (∫ c, V c ∂ω) + V b * (∫ c, U c ∂ω) := by
    simp only [originalMixedPartnerV6]
    rw [integral_add (hV.const_mul _) (hU.const_mul _), integral_const_mul, integral_const_mul]
  change
    (∑ i, ∑ j, if i = j then 0 else
        if h : i ≠ j then originalMixedPartnerV6 I O U V (.oldPair i j h) else 0) -
      2 * (∑ i, ∫ b, originalMixedPartnerV6 I O U V (.oldFresh i b) ∂ω) +
      (∫ b, ∫ c, originalMixedPartnerV6 I O U V (.separate b c) ∂ω ∂ω) +
      (∫ b, cdf D (choiceAddress D H.skeleton b).2 * 0 ∂ω) +
      (∫ b, ∫ _ in {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w}, (0 : ℝ)
        ∂freeRanks D.s ∂ω) + D.s * (∫ _ : ℝ, (0 : ℝ) ∂freeRanks D.s) = _
  simp_rw [hold, hfresh, hsep]
  simp only [mul_zero, integral_zero, add_zero, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [integral_add (hU.mul_const _) (hV.mul_const _), integral_mul_const, integral_mul_const]
  ring

private theorem cancel_outside_rows
    (tags : TaggedCumulantSumsStatement)
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) (hn : tag ≠ .ordinary)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) {q inside : Fin (H.vertices + 1)}
    (hq : H.skeleton.level q ∈ physicalInterior) (hi : inside ≠ 0)
    (hp : H.skeleton.parent inside = q)
    (I : Fin k → ℝ) (U : AddressChoice H.vertices → ℝ)
    (hdiag : ∀ i, I i * outsideSpinWeightV6 H.skeleton q inside i = 0)
    (hU : Integrable U (addressRankMeasure D H.skeleton))
    {F : WithinMove H.vertices k → ℝ}
    (hF : ∀ u, legalMove D H.skeleton u →
      F u = originalMixedPartnerV6 I (outsideSpinWeightV6 H.skeleton q inside)
        U (outsideRankWeightV6 D H.skeleton q inside) u) :
    withinMoveIntegral (D := D) H F = 0 := by
  obtain ⟨hV, hb⟩ := outsideWeights_balanced tags hard middle h hn H.skeleton hk hq hi hp
  rw [withinMoveIntegral_congr_legalV6 hk _ _ hF,
    withinMoveIntegral_originalMixedPartnerV6 H _ _ _ _ hdiag hU hV, hb, sub_self, mul_zero]

def originalTestedOriginV6 (O : TestedOrigin) : Prop := O = .earlier ∨ O = .later

private theorem classOneTerms (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ProtectedReuseChoiceV2.classifiedParts true O Q f 1 =
      (if O = .later ∧ originalTestedOriginV6 Q then f .thermal .prefix .whole else 0) +
      (if Q = .later ∧ originalTestedOriginV6 O then f .prefix .thermal .whole else 0) := by
  cases O <;> cases Q <;> simp [ProtectedReuseChoiceV2.classifiedParts, componentClass, originalTestedOriginV6, add_comm]

def strictOriginalThermalPayoffV6 (D : Trial) {H : HistoryTree 4} (q : Level) (c : Fin 13)
    (X : ConnectedSummand H) : ℝ :=
  scalarSourceCumulant D X 0 1 *
    ProtectedReuseChoiceV2.classifiedParts true (X.history.testedOrigin X.first)
      (X.history.testedOrigin X.second) (physicalComponentMoment (D := D) q X) c

private theorem withinMoveIntegral_zero (D : Trial) {k : ℕ} (H : HistoryTree k) :
    withinMoveIntegral (D := D) H (fun _ => 0) = 0 := by
  simp [withinMoveIntegral, rankedSourceEvaluation]

private theorem classOne_zero_of_centering {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q)
    (hCenter : ∀ (u : A.val.FirstChoice), legalMove D A.val.base.skeleton u →
      ∀ (v : A.val.SecondChoice u), legalMove D (u.apply A.val.first).after.skeleton v →
        let X := A.val.summand u v
        let O := X.history.testedOrigin X.first
        let Q := X.history.testedOrigin X.second
        (O = .later ∧ originalTestedOriginV6 Q →
          physicalComponentMoment (D := D) q X .thermal .prefix .whole = 0) ∧
        (Q = .later ∧ originalTestedOriginV6 O →
          physicalComponentMoment (D := D) q X .prefix .thermal .whole = 0)) :
    componentClassValueWith D q A.val true 1 = 0 := by
  change sourcePrefactor D true * A.val.integral (fun u v => strictOriginalThermalPayoffV6 D q 1 (A.val.summand u v)) = 0
  have hzero : A.val.integral (fun u v => strictOriginalThermalPayoffV6 D q 1 (A.val.summand u v)) =
      A.val.integral (fun _ _ => 0) := by
    unfold ConnectedAppends.integral
    apply withinMoveIntegral_congr_legalV6 (by decide)
    intro u hu
    have hk := Nat.zero_lt_of_lt (u.apply A.val.first).first.isLt
    apply withinMoveIntegral_congr_legalV6 hk
    intro v hv
    have h := hCenter u hu v hv
    simp only [strictOriginalThermalPayoffV6, classOneTerms]
    split_ifs with h₁ h₂ h₂ <;> simp_all
  rw [hzero]
  simp only [ConnectedAppends.integral, withinMoveIntegral_zero, mul_zero]

private theorem classTwo_zero_of_reindexing
    (tags : TaggedCumulantSumsStatement)
    (hard : HardTrialGeometryStatement) (middle : MiddleTrialConstructionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : SectionFive D K tag) (hn : tag ≠ .ordinary)
    {p q : Level} (C : ProtectedReuseChoiceV2 D p q) (hq : q ∈ physicalInterior)
    (I : Fin 4 → ℝ) (U : AddressChoice C.strict.val.base.vertices → ℝ)
    (hdiag : ∀ i, I i * outsideSpinWeightV6 C.strict.val.base.skeleton
      C.collapse.early C.collapse.late i = 0)
    (hU : Integrable U (addressRankMeasure D C.strict.val.base.skeleton))
    (hReindexed : ∀ (u : C.strict.val.FirstChoice), legalMove D C.strict.val.base.skeleton u →
      withinMoveIntegral (D := D) (u.apply C.strict.val.first).after
        (fun v => strictOriginalThermalPayoffV6 D q 2 (C.strict.val.summand u v)) =
          originalMixedPartnerV6 I (outsideSpinWeightV6 C.strict.val.base.skeleton C.collapse.early C.collapse.late)
            U (outsideRankWeightV6 D C.strict.val.base.skeleton C.collapse.early C.collapse.late) u) :
    componentClassValueWith D q C.strict.val true 2 = 0 := by
  have he : C.strict.val.base.skeleton.level C.collapse.early ∈ physicalInterior := by
    rw [C.collapse.earlyLevel]
    exact hq
  have hi : C.collapse.late ≠ 0 := by
    have hq0 : (0 : Level) < q := hq.1
    intro heq
    have hp := C.collapse.lateLevel
    rw [heq, C.strict.val.base.skeleton.rootLevel] at hp
    exact (hq0.trans C.collapse.strict).ne hp
  change sourcePrefactor D true * C.strict.val.integral
    (fun u v => strictOriginalThermalPayoffV6 D q 2 (C.strict.val.summand u v)) = 0
  rw [ConnectedAppends.integral, cancel_outside_rows tags hard middle h hn C.strict.val.base
    (by decide) he hi C.collapse.lateParent I U hdiag hU hReindexed, mul_zero]

def PairedOriginalLaterThermalCenterV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source) (p q : Level)
      (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hqp : q < p),
      let A := (protectedReuseSelectionOfRealizedV6 D source realized p q hq.2.1 hqp hp.2.2).strict
      ∀ (u : A.val.FirstChoice), legalMove D A.val.base.skeleton u →
        ∀ (v : A.val.SecondChoice u), legalMove D (u.apply A.val.first).after.skeleton v →
          let X := A.val.summand u v
          let O := X.history.testedOrigin X.first
          let Q := X.history.testedOrigin X.second
          (O = .later ∧ originalTestedOriginV6 Q →
            physicalComponentMoment (D := D) q X .thermal .prefix .whole = 0) ∧
          (Q = .later ∧ originalTestedOriginV6 O →
            physicalComponentMoment (D := D) q X .prefix .thermal .whole = 0)

def PairedOriginalOutsideReindexV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    tag ≠ .ordinary →
    ∀ (source : SourceChoices D) (realized : RealizedSourceChoices D source) (p q : Level)
      (hp : IsPrescribed D p) (hq : IsPrescribed D q) (hqp : q < p),
      let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq.2.1 hqp hp.2.2
      ∃ (I : Fin 4 → ℝ) (U : AddressChoice C.strict.val.base.vertices → ℝ),
        (∀ i, I i * outsideSpinWeightV6 C.strict.val.base.skeleton C.collapse.early C.collapse.late i = 0) ∧
        Integrable U (addressRankMeasure D C.strict.val.base.skeleton) ∧
        ∀ (u : C.strict.val.FirstChoice), legalMove D C.strict.val.base.skeleton u →
          withinMoveIntegral (D := D) (u.apply C.strict.val.first).after
            (fun v => strictOriginalThermalPayoffV6 D q 2 (C.strict.val.summand u v)) =
              originalMixedPartnerV6 I
                (outsideSpinWeightV6 C.strict.val.base.skeleton C.collapse.early C.collapse.late)
                U (outsideRankWeightV6 D C.strict.val.base.skeleton C.collapse.early C.collapse.late) u

theorem pairedOutsideCancellationV6_of_native
    (tags : TaggedCumulantSumsStatement) (hard : HardTrialGeometryStatement)
    (middle : MiddleTrialConstructionStatement)
    (center : PairedOriginalLaterThermalCenterV6Statement)
    (reindex : PairedOriginalOutsideReindexV6Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {Kext Δ Cw Cg : ℝ} (domain : NonreservedActualBandDomainV3 D K tag i E Kext Δ Cw Cg)
    (source : SourceChoices D) (realized : RealizedSourceChoices D source) :
    let selection := protectedReuseSelectionOfRealizedV6 D source realized
    ∀ᵐ z ∂orderedTest (extractIndexedV2 D E Kext),
      pairedComponentClassValueV2 selection true 1 z = 0 ∧
      pairedComponentClassValueV2 selection true 2 z = 0 := by
  intro selection
  have hd := domain.1
  dsimp only [NonreservedBandDomainV3] at hd
  obtain ⟨hSection, hTag, _, _, _, _, _, _, _, _, hGeom, _⟩ := hd
  have hn : tag ≠ .ordinary := by rintro rfl; exact hTag
  let hD : sourceTestDomain D K tag := ⟨hSection.1, hSection.2.1, hSection⟩
  filter_upwards [hGeom] with z hz
  have hp := hz.1
  have hq := hz.2.1
  have hqp := hz.2.2.1
  have hActive : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := ⟨hq.2.1, hqp, hp.2.2⟩
  let C := selection z.1 z.2 hq.2.1 hqp hp.2.2
  have h1 := classOne_zero_of_centering C.strict (center D K tag hD source realized z.1 z.2 hp hq hqp)
  obtain ⟨I, U, hd, hi, hr⟩ := reindex D K tag hD hn source realized z.1 z.2 hp hq hqp
  have h2 := classTwo_zero_of_reindexing tags hard middle hSection hn C hq.2 I U hd hi hr
  simpa [pairedComponentClassValueV2, protectedReuseOnV2, hActive] using
    And.intro h1 h2

end SKUpper
