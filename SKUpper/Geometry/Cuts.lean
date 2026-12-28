module
public import SKUpper.Geometry.Ownership

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace SKUpper.Geometry

def bandAmbientSet (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) : Set Level :=
  if middle then middleNear D i K.far else hardNear D i K.far

def cutFarIndices (D : Trial) (K : Constants D.β) (i : ℕ) : Set ℕ :=
  {m | farMeshShell D i m K.far ≠ ∅}

def cutBaseIndices (D : Trial) (K : Constants D.β) (i : ℕ) : Set ℕ :=
  {j | bandScale D.N D.ρ ≤ bandValue D.s i ∧
    variationCell D (scalarNearBand D i K.far) (bottomWidth D.N D.ρ) j ≠ ∅}

def cutHigherIndices (D : Trial) (K : Constants D.β) (i : ℕ) : Set (ℕ × ℕ) :=
  {ij | let I := scalarNearBand D i K.far
        let b := (2 : ℝ)^ij.1 * bottomWidth D.N D.ρ
        bandScale D.N D.ρ ≤ bandValue D.s i ∧ 1 ≤ ij.1 ∧
          variationCell D I b ij.2 ≠ ∅ ∧ testedVariationUnion D I b ≠ ∅}

def cutHeightComponents (D : Trial) (K : Constants D.β) (i : ℕ) : Set (Set Level) :=
  {G | bandScale D.N D.ρ ≤ bandValue D.s i ∧
    SelectedHeightComponent D (scalarNearBand D i K.far) G}

structure BandSourceFinite (D : Trial) (K : Constants D.β) (i : ℕ) : Prop where
  far : (cutFarIndices D K i).Finite
  base : (cutBaseIndices D K i).Finite
  higher : (cutHigherIndices D K i).Finite
  height : (cutHeightComponents D K i).Finite

def bandCutSources (D : Trial) (K : Constants D.β) (i : ℕ)
    (h : BandSourceFinite D K i) : BandCutSources :=
  ⟨h.far.toFinset.sort (fun a b => b ≤ a), h.base.toFinset.sort,
    h.higher.toFinset.toList, h.height.toFinset.toList⟩

def bandNearSources (D : Trial) (K : Constants D.β) (i : ℕ)
    (S : BandCutSources) : List (Set Level) :=
  let near := hardNear D i K.far
  let I := scalarNearBand D i K.far
  let H := bottomWidth D.N D.ρ
  (if near = ∅ then [] else [near]) ++
    (S.baseIndices.map fun j => varianceMap D ⁻¹' variationCell D I H j) ++
    (S.higherIndices.map fun ij =>
      varianceMap D ⁻¹' variationCell D I ((2 : ℝ)^ij.1 * H) ij.2) ++
    S.heightComponents.map (fun G => varianceMap D ⁻¹' G)

def bandNearGenerators (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (S : BandCutSources) : List (Set Level) :=
  let A := bandAmbientSet D K i middle
  bandNearSources D K i S ++ (if middle = true ∧ A ≠ ∅ then [A] else [])

def bandFarGenerators (D : Trial) (K : Constants D.β) (i : ℕ) (S : BandCutSources) :
    List (Set Level) :=
  S.farIndices.map (fun m => farMeshShell D i m K.far)

def bandPhysicalCut (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) (q : Level) : Prop :=
  middle = true ∧ (q : ℝ) = 2*K.far*bandValue D.s i ∧
    ∃ x ∈ hardNear D i K.far, ∃ y ∈ hardNear D i K.far, x < q ∧ q < y

def bandExtraPositions (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) : Set Level :=
  {q | (q ∈ cdfBand D i ∧ (varianceMap D q : ℝ) = K.far*bandValue D.s i) ∨
    bandPhysicalCut D K i middle q}

theorem bandExtraPositions_finite (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hvariance : Function.Injective (varianceMap D)) : (bandExtraPositions D K i middle).Finite := by
  apply Set.Finite.union
  · apply Set.Subsingleton.finite
    intro q hq r hr
    apply hvariance
    apply Subtype.ext
    exact hq.2.trans hr.2.symm
  · apply Set.Subsingleton.finite
    intro q hq r hr
    exact Subtype.ext (hq.2.1.trans hr.2.1.symm)

def bandRemoved (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) (S : BandCutSources) :
    List (Set Level) :=
  let I := scalarNearBand D i K.far
  let near := hardNear D i K.far
  let A := bandAmbientSet D K i middle
  let curv := curvatureSelection D I (bottomWidth D.N D.ρ)
  let height := listedParts S.heightComponents ∩ (I \ curv)
  (S.farIndices.map fun m => farShell D i m K.far) ++
    (if bandValue D.s i < bandScale D.N D.ρ then [near]
      else [varianceMap D ⁻¹' curv, varianceMap D ⁻¹' height]) ++
    (if middle then [near \ A] else [])

structure BandCutRegularity (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (S : BandCutSources) : Prop where
  ambientInterval : IsIntervalPart (bandAmbientSet D K i middle)
  domainInterval : IsIntervalPart (cdfBand D i)
  nearInterval : ∀ g ∈ bandNearSources D K i S, IsIntervalPart g
  farOrdered : OrderedParts (bandFarGenerators D K i S)
  ambientEnds : ∀ q ∈ generatorPositions (bandNearGenerators D K i middle S),
    q ∈ generatorPositions (bandNearSources D K i S) ∨ q ∈ bandExtraPositions D K i middle
  removedBorel : ∀ p ∈ bandRemoved D K i middle S, MeasurableSet p
  finiteVariation : bandScale D.N D.ρ ≤ bandValue D.s i →
    ∀ p ∈ closure (scalarNearBand D i K.far),
      eVariationOn (rightCurvature D)
        {x : Level | sInf {y : ℝ | ∃ q ∈ scalarNearBand D i K.far, (q : ℝ) = y} ≤ (x : ℝ) ∧
          x ≤ p} < ⊤

def constructBandCuts (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) : CutData :=
  let S := bandCutSources D K i hf
  let dom := cdfBand D i
  let A := bandAmbientSet D K i middle
  let ν := (freeMeasure D).restrict A
  let near := bandNearGenerators D K i middle S
  let far := bandFarGenerators D K i S
  let nearPs := generatorPositions (bandNearSources D K i S) ∪
    (bandExtraPositions_finite D K i middle hvar).toFinset
  let farPs := generatorPositions far
  let ps := nearPs ∪ farPs
  let rm := bandRemoved D K i middle S
  let pref : Level → Bool := fun _ => true
  have hA : MeasurableSet A := Set.OrdConnected.measurableSet ⟨R.ambientInterval⟩
  have hphys : MeasurableSet physicalInterior := by
    change MeasurableSet ((fun q : Level => (q : ℝ)) ⁻¹' Ioo (0 : ℝ) 1)
    exact measurable_subtype_coe measurableSet_Ioo
  have hrm : MeasurableSet (listedParts rm) := by
    simpa only [listedParts, Finset.mem_coe, List.mem_toFinset] using
      (MeasurableSet.biUnion (s := (↑rm.toFinset : Set (Set Level))) rm.toFinset.finite_toSet.countable
        (fun p hp => R.removedBorel p (List.mem_toFinset.mp hp)))
  { domain := dom
    retained := (A ∩ freeSupport D ∩ physicalInterior) \ listedParts rm
    retainedBorel := ((hA.inter (Measure.isClosed_support.measurableSet)).inter hphys).diff hrm
    ambient := ν
    physicalHull := occupiedHull ν (fun q => (q : ℝ))
    meanHull := occupiedHull ν (expectedSelfOverlap D)
    nearPositions := nearPs
    farPositions := farPs
    positions := ps
    counted := ps
    countedSubset := Finset.Subset.refl _
    removed := rm
    removedBorel := R.removedBorel
    nearGenerators := near
    farGenerators := far
    countedFarGenerators := far
    parts := ownedParts dom (near ++ far) ps pref
    partsBorel := ownedParts_borel R.domainInterval
    rightAt := pref
    owner := ownedOwner dom (near ++ far) ps pref }

theorem bandAmbientSet_subset (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) :
    bandAmbientSet D K i middle ⊆ cdfBand D i := by
  cases middle
  · exact Set.inter_subset_left
  · exact Set.inter_subset_left.trans Set.inter_subset_left

theorem constructBandCuts_refinement (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    let C := constructBandCuts D K i middle hf hvar R
    OwnedRefinement C.domain C.generating C.positions C.parts C.owner C.rightAt := by
  let S := bandCutSources D K i hf
  let extra := (bandExtraPositions_finite D K i middle hvar).toFinset
  let n := bandNearGenerators D K i middle S
  let f := bandFarGenerators D K i S
  change OwnedRefinement (cdfBand D i) (n ++ f)
    ((generatorPositions (bandNearSources D K i S) ∪ extra) ∪ generatorPositions f) _ _ _
  apply ownedRefinement R.domainInterval
  apply cutMembershipOn_of_ends
  · intro g hg
    rcases List.mem_append.mp hg with hn | hfar
    · change g ∈ bandNearSources D K i S ++ _ at hn
      rcases List.mem_append.mp hn with hnear | hambient
      · exact R.nearInterval g hnear
      · split_ifs at hambient with h
        · have hga : g = bandAmbientSet D K i middle := List.mem_singleton.mp hambient
          exact hga ▸ R.ambientInterval
        · simp at hambient
    · exact (R.farOrdered.1 g hfar).2
  · intro q hq
    obtain ⟨p, hp, hend⟩ := mem_generatorPositions.mp hq
    rcases List.mem_append.mp hp with hp' | hp'
    · rcases R.ambientEnds q (mem_generatorPositions.mpr ⟨p, hp', hend⟩) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
    · exact Finset.mem_union_right _ (mem_generatorPositions.mpr ⟨p, hp', hend⟩)

theorem constructBandCuts_input (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    CutInput D (bandAmbientSet D K i middle) (constructBandCuts D K i middle hf hvar R) := by
  exact ⟨bandAmbientSet_subset D K i middle, rfl, rfl, rfl, rfl, rfl,
    fun _ h => Finset.mem_union_left _ h, constructBandCuts_refinement D K i middle hf hvar R⟩

theorem constructBandCuts_count (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    let C := constructBandCuts D K i middle hf hvar R
    C.parts.length ≤ 2 * C.counted.card + 1 :=
  ownedRefinement_count (constructBandCuts_refinement D K i middle hf hvar R)

theorem constructBandCuts_zero_hulls (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf))
    (hzero : (freeMeasure D).restrict (bandAmbientSet D K i middle) = 0) :
    let C := constructBandCuts D K i middle hf hvar R
    C.physicalHull = ∅ ∧ C.meanHull = ∅ := by
  simp [constructBandCuts, occupiedHull, hzero]

theorem cutCharge_eq_removed {ν : Measure Level} {dom ambient : Set Level}
    {removed : List (Set Level)} (hm : listedParts removed ⊆ dom)
    (ho : (dom ∩ physicalInterior) \ ambient ⊆ listedParts removed)
    (hInterior : ∀ᵐ q ∂ν, q ∈ physicalInterior) :
    ν.restrict (dom \ ((ambient ∩ ν.support ∩ physicalInterior) \ listedParts removed)) =
      ν.restrict (listedParts removed) := by
  apply Measure.restrict_congr_set
  filter_upwards [ν.support_mem_ae, hInterior] with q hsup hinside
  apply propext
  constructor
  · rintro ⟨hd, hnot⟩
    by_cases hq : q ∈ ambient
    · by_contra hcharge
      exact hnot ⟨⟨⟨hq, hsup⟩, hinside⟩, hcharge⟩
    · exact ho ⟨⟨hd, hinside⟩, hq⟩
  · intro hq
    exact ⟨hm hq, fun h => h.2 hq⟩

theorem cutCharge_conservation (D : Trial) (C : CutData)
    (hSubset : C.retained ⊆ C.domain) :
    cutOmitted D C + (freeMeasure D).restrict C.retained =
      (freeMeasure D).restrict C.domain := by
  rw [cutOmitted, ← Measure.restrict_union disjoint_sdiff_left C.retainedBorel,
    Set.sdiff_union_of_subset hSubset]

theorem constructBandCuts_retained_subset (D : Trial) (K : Constants D.β) (i : ℕ)
    (middle : Bool) (hf : BandSourceFinite D K i)
    (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    let C := constructBandCuts D K i middle hf hvar R
    C.retained ⊆ C.domain := by
  dsimp only
  intro q hq
  have ha : q ∈ bandAmbientSet D K i middle := hq.1.1.1
  exact bandAmbientSet_subset D K i middle ha

theorem constructBandCuts_low_zero (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf))
    (hLow : bandValue D.s i < bandScale D.N D.ρ) :
    (constructBandCuts D K i middle hf hvar R).retained = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hnear : q ∈ hardNear D i K.far := by
    have ha := hq.1.1.1
    cases middle
    · exact ha
    · exact ha.1
  apply hq.2
  apply mem_iUnion.2
  refine ⟨hardNear D i K.far, mem_iUnion.2 ⟨?_, hnear⟩⟩
  simp [bandRemoved, hLow]

theorem constructBandCuts_ambient (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    let C := constructBandCuts D K i middle hf hvar R
    C.ambient = (freeMeasure D).restrict (bandAmbientSet D K i middle) ∧
      C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ)) ∧
      C.meanHull = occupiedHull C.ambient (expectedSelfOverlap D) ∧
      C.counted = C.positions :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bandCutSources_exact (D : Trial) (K : Constants D.β) (i : ℕ)
    (hf : BandSourceFinite D K i) :
    let S := bandCutSources D K i hf
    S.farIndices.Nodup ∧ S.baseIndices.Nodup ∧ S.higherIndices.Nodup ∧
    S.heightComponents.Nodup ∧
    (∀ m, m ∈ S.farIndices ↔ m ∈ cutFarIndices D K i) ∧
    (∀ j, j ∈ S.baseIndices ↔ j ∈ cutBaseIndices D K i) ∧
    (∀ ij, ij ∈ S.higherIndices ↔ ij ∈ cutHigherIndices D K i) ∧
    ∀ G, G ∈ S.heightComponents ↔ G ∈ cutHeightComponents D K i := by
  dsimp only [bandCutSources]
  refine ⟨hf.far.toFinset.sort_nodup (fun a b => b ≤ a),
    hf.base.toFinset.sort_nodup (· ≤ ·), hf.higher.toFinset.nodup_toList,
    hf.height.toFinset.nodup_toList, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [Finset.mem_sort, Set.Finite.mem_toFinset]
  · intro j
    rw [Finset.mem_sort, Set.Finite.mem_toFinset]
  · intro ij
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  · intro G
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]

theorem constructBandCuts_farOn (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    CountedFarOn (constructBandCuts D K i middle hf hvar R) := by
  let C := constructBandCuts D K i middle hf hvar R
  have hcf : C.countedFarGenerators = C.farGenerators := rfl
  have hfpos : C.farPositions ⊆ C.counted := fun _ h => Finset.mem_union_right _ h
  have hfar : OrderedParts C.farGenerators := R.farOrdered
  change CountedFarOn C
  refine ⟨hfar, hcf ▸ hfar, fun q hq hn => (hn (hfpos hq)).elim, ?_⟩
  refine ⟨(id : Fin C.farGenerators.length → Fin C.farGenerators.length), monotone_id, ?_, ?_⟩
  · intro a b hab
    change a = b ↔ ∃ q ∉ C.counted, upperEnd _ q ∧ lowerEnd _ q
    constructor
    · rintro rfl
      omega
    · rintro ⟨q, hn, hu, _⟩
      have qpos : q ∈ C.farPositions := mem_generatorPositions.mpr
        ⟨_, List.getElem_mem a.isLt, Or.inr hu⟩
      exact (hn (hfpos qpos)).elim
  · intro k
    apply Set.ext
    intro q
    change q ∈ C.farGenerators[k.val] ↔
      ∃ a : Fin C.farGenerators.length, a = k ∧ q ∈ C.farGenerators[a.val]
    exact ⟨fun h => ⟨k, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩

def CutInputV2 (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool) (C : CutData) : Prop :=
  ∃ (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)),
    C = constructBandCuts D K i middle hf hvar R

theorem constructBandCuts_inputV2 (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    CutInputV2 D K i middle (constructBandCuts D K i middle hf hvar R) :=
  ⟨hf, hvar, R, rfl⟩

theorem CutInputV2.toCutInput {D : Trial} {K : Constants D.β} {i : ℕ} {middle : Bool}
    {C : CutData} (h : CutInputV2 D K i middle C) : CutInput D (bandAmbientSet D K i middle) C := by
  obtain ⟨hf, hvar, R, rfl⟩ := h
  exact constructBandCuts_input D K i middle hf hvar R

def CountedFarOnV2 (C : CutData) : Prop :=
  CountedFarOn C ∧
    (∀ q, q ∈ C.farPositions ↔ ∃ p ∈ C.farGenerators, lowerEnd p q ∨ upperEnd p q) ∧
    ∀ q ∈ C.farPositions, q ∉ C.counted →
      ∀ p ∈ C.farGenerators, lowerEnd p q ∨ upperEnd p q →
        p ∩ physicalInterior ⊆ listedParts C.removed

theorem CutInputV2.countedFar {D : Trial} {K : Constants D.β} {i : ℕ} {middle : Bool}
    {C : CutData} (h : CutInputV2 D K i middle C) : CountedFarOnV2 C := by
  obtain ⟨hf, hvar, R, rfl⟩ := h
  refine ⟨constructBandCuts_farOn D K i middle hf hvar R, fun _ => mem_generatorPositions, ?_⟩
  intro q hq hn
  exact (hn (Finset.mem_union_right _ hq)).elim

theorem CutInputV2.conserve {D : Trial} {K : Constants D.β} {i : ℕ} {middle : Bool}
    {C : CutData} (h : CutInputV2 D K i middle C) :
    cutOmitted D C + (freeMeasure D).restrict C.retained = (freeMeasure D).restrict C.domain := by
  obtain ⟨hf, hvar, R, rfl⟩ := h
  exact cutCharge_conservation D _ (constructBandCuts_retained_subset D K i middle hf hvar R)

theorem bandValue_pos (D : Trial) (i : ℕ) : 0 < bandValue D.s i :=
  mul_pos (by positivity) D.floorRange.1

theorem cutoff_pos (D : Trial) (K : Constants D.β) (i : ℕ) :
    0 < K.far * bandValue D.s i :=
  mul_pos K.positive.2.2.1 (bandValue_pos D i)

theorem dyadic_upper {m : ℕ} (hm : 1 ≤ m) :
    2 * ((2 : ℝ)^m)⁻¹ = ((2 : ℝ)^(m-1))⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, pow_succ, mul_inv_rev]
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

private theorem exists_far_dyad {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ((2 : ℝ)^m)⁻¹ ≤ p ∧ p < 2 * ((2 : ℝ)^m)⁻¹ := by
  have h : ∃ m : ℕ, ((2 : ℝ)^m)⁻¹ ≤ p := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (2 : ℝ)⁻¹ < 1)
    rw [inv_pow] at hm
    exact ⟨m, hm.le⟩
  let m := Nat.find h
  have hm : 1 ≤ m := by
    by_contra! hn
    have he : m = 0 := by omega
    have hw : ((2 : ℝ)^m)⁻¹ ≤ p := Nat.find_spec h
    rw [he] at hw
    norm_num at hw
    exact hp1.not_ge hw
  refine ⟨m, hm, Nat.find_spec h, ?_⟩
  rw [dyadic_upper hm]
  exact lt_of_not_ge (Nat.find_min h (by omega : m-1 < Nat.find h))

theorem cutFarIndices_finite (D : Trial) (K : Constants D.β) (i : ℕ) :
    (cutFarIndices D K i).Finite := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (cutoff_pos D K i) (by norm_num : (2 : ℝ)⁻¹ < 1)
  rw [inv_pow] at hn
  apply (Set.finite_Iic (n+1)).subset
  intro m hm
  by_contra! hlt
  have hmgt : n+1 < m := lt_of_not_ge hlt
  have hm1 : 1 ≤ m := by omega
  have hanti : ((2 : ℝ)^(m-1))⁻¹ ≤ ((2 : ℝ)^n)⁻¹ :=
    inv_pow_le_inv_pow_of_le (by norm_num) (by omega)
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hm
  rcases hq with hq | hq
  · have hw := hq.2.2.2.2
    have hb := hw.2.2
    rw [dyadic_upper hm1] at hb
    exact ((hw.1.trans hb).trans_le hanti).not_ge hn.le
  · exact (by omega : m ≠ 1) hq.1

private theorem preimage_scalarNear {D : Trial} {i : ℕ} {far : ℝ}
    (hvar : Function.Injective (varianceMap D)) {q : Level}
    (hq : varianceMap D q ∈ scalarNearBand D i far) : q ∈ hardNear D i far := by
  obtain ⟨x, hx, he⟩ := hq
  exact hvar he ▸ hx

theorem bandRemoved_subset (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (S : BandCutSources) (hvar : Function.Injective (varianceMap D)) :
    listedParts (bandRemoved D K i middle S) ⊆ cdfBand D i := by
  intro q hq
  obtain ⟨p, hp, hmem⟩ := mem_iUnion₂.mp hq
  change p ∈ _ ++ _ ++ _ at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
      exact hmem.1
    · split_ifs at hp with h
      · obtain rfl := List.mem_singleton.mp hp
        exact hmem.1
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · obtain ⟨_, hcell, _⟩ := hmem
          exact (preimage_scalarNear hvar hcell.1).1
        · exact (preimage_scalarNear hvar hmem.2.1).1
  · split_ifs at hp
    · obtain rfl := List.mem_singleton.mp hp
      exact hmem.1.1
    · simp at hp

theorem bandRemoved_covers_outside (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : StrictMono (varianceMap D)) :
    (cdfBand D i ∩ physicalInterior) \ bandAmbientSet D K i middle ⊆
      listedParts (bandRemoved D K i middle (bandCutSources D K i hf)) := by
  intro q hq
  rcases hq with ⟨⟨hband, ⟨h0, h1⟩⟩, hout⟩
  by_cases hnear : q ∈ hardNear D i K.far
  · cases middle
    · exact (hout hnear).elim
    · apply mem_iUnion₂.mpr
      refine ⟨hardNear D i K.far \ bandAmbientSet D K i true, ?_, ⟨hnear, hout⟩⟩
      unfold bandRemoved
      exact List.mem_append_right _ (by simp)
  · have hp : K.far*bandValue D.s i < (varianceMap D q : ℝ) :=
      lt_of_not_ge (fun h => hnear ⟨hband, h⟩)
    have htop : (varianceMap D q : ℝ) < (varianceMap D ⊤ : ℝ) :=
      hvar (show q < (⊤ : Level) from h1)
    have hp1 : (varianceMap D q : ℝ) < 1 :=
      htop.trans_le (varianceMap D ⊤).property.2
    obtain ⟨m, hm, hml, hmu⟩ := exists_far_dyad ((cutoff_pos D K i).trans hp) hp1
    have hqShell : q ∈ farShell D i m K.far := ⟨hband, hm, h0, h1, hp, hml, hmu⟩
    have hindex : m ∈ (bandCutSources D K i hf).farIndices :=
      ((bandCutSources_exact D K i hf).2.2.2.2.1 m).2
        (Set.Nonempty.ne_empty ⟨q, Or.inl hqShell⟩)
    apply mem_iUnion₂.mpr
    exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hindex)), hqShell⟩

theorem constructBandCuts_charge (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : StrictMono (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf))
    (hInterior : ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior) :
    let C := constructBandCuts D K i middle hf hvar.injective R
    cutOmitted D C = (freeMeasure D).restrict (listedParts C.removed) :=
  cutCharge_eq_removed (bandRemoved_subset D K i middle _ hvar.injective)
    (bandRemoved_covers_outside D K i middle hf hvar) hInterior

theorem physicalInterior_ae (ν : Measure Level) [NullSingletonClass ν] :
    ∀ᵐ q ∂ν, q ∈ physicalInterior := by
  filter_upwards [ν.ae_ne (⊥ : Level), ν.ae_ne (⊤ : Level)] with q h0 h1
  exact ⟨lt_of_le_of_ne q.property.1 (fun h => h0 (Subtype.ext h.symm)),
    lt_of_le_of_ne q.property.2 (fun h => h1 (Subtype.ext h))⟩

theorem constructBandCuts_generators_interval (D : Trial) (K : Constants D.β) (i : ℕ)
    (middle : Bool) (hf : BandSourceFinite D K i)
    (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    ∀ p ∈ (constructBandCuts D K i middle hf hvar R).generating,
      MeasurableSet p ∧ IsIntervalPart p := by
  intro p hp
  have hpI : IsIntervalPart p := by
    change p ∈ bandNearGenerators D K i middle _ ++ bandFarGenerators D K i _ at hp
    rcases List.mem_append.mp hp with h | h
    · change p ∈ bandNearSources D K i _ ++ _ at h
      rcases List.mem_append.mp h with h | h
      · exact R.nearInterval p h
      · split_ifs at h
        · exact (List.mem_singleton.mp h) ▸ R.ambientInterval
        · simp at h
    · exact (R.farOrdered.1 p h).2
  exact ⟨Set.OrdConnected.measurableSet ⟨hpI⟩, hpI⟩

theorem constructBandCuts_on (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : StrictMono (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf))
    [NullSingletonClass (freeMeasure D)] :
    BandCutsOn D K i middle (constructBandCuts D K i middle hf hvar.injective R)
      (bandCutSources D K i hf) := by
  let S := bandCutSources D K i hf
  let C := constructBandCuts D K i middle hf hvar.injective R
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := bandCutSources_exact D K i hf
  change BandCutsOn D K i middle C S
  refine ⟨constructBandCuts_input D K i middle hf hvar.injective R, rfl,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, R.finiteVariation, rfl, rfl,
    constructBandCuts_generators_interval D K i middle hf hvar.injective R,
    ?_, fun _ => mem_generatorPositions, rfl,
    constructBandCuts_charge D K i middle hf hvar R (physicalInterior_ae (freeMeasure D)),
    constructBandCuts_farOn D K i middle hf hvar.injective R, fun _ => rfl⟩
  intro q
  change q ∈ generatorPositions (bandNearSources D K i S) ∪
    (bandExtraPositions_finite D K i middle hvar.injective).toFinset ↔ _
  rw [Finset.mem_union, mem_generatorPositions, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem constructBandCuts_far_count (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hf : BandSourceFinite D K i) (hvar : Function.Injective (varianceMap D))
    (R : BandCutRegularity D K i middle (bandCutSources D K i hf)) :
    (constructBandCuts D K i middle hf hvar R).farPositions.card ≤
      2 * (bandCutSources D K i hf).farIndices.length := by
  simpa [constructBandCuts, bandFarGenerators] using
    generatorPositions_count (bandFarGenerators D K i (bandCutSources D K i hf))

theorem cdfBand_interval (D : Trial) (i : ℕ) : IsIntervalPart (cdfBand D i) := by
  intro x hx y hy q hq
  have hC := Paper.parisiCDF_monotone D.profile.val
  have hUpper : cdf D y < 2 * bandValue D.s i := hy.2.2.elim id
    (fun ⟨h1, hy1⟩ => hy1.symm ▸ h1)
  exact ⟨hx.1, hx.2.1.trans (hC hq.1), Or.inl ((hC hq.2).trans_lt hUpper)⟩

theorem hardNear_interval (D : Trial) (i : ℕ) (far : ℝ) (hm : Monotone (varianceMap D)) :
    IsIntervalPart (hardNear D i far) := by
  intro x hx y hy q hq
  exact ⟨cdfBand_interval D i x hx.1 y hy.1 hq,
    (show (varianceMap D q : ℝ) ≤ (varianceMap D y : ℝ) from hm hq.2).trans hy.2⟩

theorem bandAmbientSet_interval (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (hm : Monotone (varianceMap D)) : IsIntervalPart (bandAmbientSet D K i middle) := by
  cases middle
  · exact hardNear_interval D i K.far hm
  · intro x hx y hy q hq
    exact ⟨hardNear_interval D i K.far hm x hx.1 y hy.1 hq,
      (show (q : ℝ) ≤ (y : ℝ) from hq.2).trans hy.2⟩

theorem farMeshShell_interval (D : Trial) (i m : ℕ) (far : ℝ)
    (hm : StrictMono (varianceMap D)) (htop : varianceMap D ⊤ = ⊤) :
    IsIntervalPart (farMeshShell D i m far) := by
  intro x hx y hy q hq
  have hxq : (x : ℝ) ≤ (q : ℝ) := hq.1
  have hqy : (q : ℝ) ≤ (y : ℝ) := hq.2
  rcases hx with hx | ⟨hm1, hx1, hxB, hxCut⟩
  · rcases hy with hy | ⟨hm1, hy1, hyB, hyCut⟩
    · left
      have hvx : (varianceMap D x : ℝ) ≤ (varianceMap D q : ℝ) := hm.monotone hq.1
      have hvy : (varianceMap D q : ℝ) ≤ (varianceMap D y : ℝ) := hm.monotone hq.2
      exact ⟨cdfBand_interval D i x hx.1 y hy.1 hq, hx.2.1,
        hx.2.2.1.trans_le hxq, hqy.trans_lt hy.2.2.2.1,
        hx.2.2.2.2.1.trans_le hvx, hx.2.2.2.2.2.1.trans hvx,
        hvy.trans_lt hy.2.2.2.2.2.2⟩
    · by_cases hq1 : (q : ℝ) = 1
      · right
        have he : q = y := Subtype.ext (hq1.trans hy1.symm)
        exact ⟨hm1, hq1, he.symm ▸ hyB, he.symm ▸ hyCut⟩
      · left
        have hqLt : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2 hq1
        have hqVar : (varianceMap D q : ℝ) < 1 := by
          have hh : (varianceMap D q : ℝ) < (varianceMap D ⊤ : ℝ) :=
            hm (show q < (⊤ : Level) from hqLt)
          rw [htop] at hh
          exact hh
        have hvx : (varianceMap D x : ℝ) ≤ (varianceMap D q : ℝ) := hm.monotone hq.1
        refine ⟨cdfBand_interval D i x hx.1 y hyB hq, hx.2.1,
          hx.2.2.1.trans_le hxq, hqLt, hx.2.2.2.2.1.trans_le hvx,
          hx.2.2.2.2.2.1.trans hvx, ?_⟩
        rw [dyadic_upper (by omega : 1 ≤ m), hm1]
        simpa using hqVar
  · have hq1 : (q : ℝ) = 1 := le_antisymm q.property.2 (hx1 ▸ hxq)
    have hEq : q = x := Subtype.ext (hq1.trans hx1.symm)
    exact Or.inr ⟨hm1, hq1, hEq.symm ▸ hxB, hEq.symm ▸ hxCut⟩

private theorem farMeshShell_lt (D : Trial) (i m n : ℕ) (far : ℝ)
    (hm : StrictMono (varianceMap D)) (hmn : n < m)
    {x y : Level} (hx : x ∈ farMeshShell D i m far) (hy : y ∈ farMeshShell D i n far) :
    x < y := by
  rcases hy with hy | ⟨hn1, hy, _, _⟩
  · rcases hx with hx | ⟨he, _, _, _⟩
    · have hstep : ((2 : ℝ)^(m-1))⁻¹ ≤ ((2 : ℝ)^n)⁻¹ :=
        inv_pow_le_inv_pow_of_le (by norm_num) (by omega)
      have hv := hx.2.2.2.2.2.2
      rw [dyadic_upper hx.2.1] at hv
      exact hm.lt_iff_lt.mp (hv.trans_le (hstep.trans hy.2.2.2.2.2.1))
    · have hn := hy.2.1
      omega
  · rcases hx with hx | ⟨he, _, _, _⟩
    · change (x : ℝ) < (y : ℝ)
      rw [hy]
      exact hx.2.2.2.1
    · omega

theorem bandFarGenerators_ordered (D : Trial) (K : Constants D.β) (i : ℕ)
    (hf : BandSourceFinite D K i) (hvar : StrictMono (varianceMap D))
    (htop : varianceMap D ⊤ = ⊤) :
    OrderedParts (bandFarGenerators D K i (bandCutSources D K i hf)) := by
  let S := bandCutSources D K i hf
  let src := S.farIndices
  have hs : src.Pairwise (fun m n => n < m) := by
    have hlo : src.Pairwise (fun m n => n ≤ m) := Finset.pairwise_sort _ _
    have hn : src.Nodup := (bandCutSources_exact D K i hf).1
    exact (hlo.and hn).imp fun h => h.1.lt_of_ne h.2.symm
  have hs' := List.pairwise_iff_getElem.mp hs
  change OrderedParts (src.map _)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    exact ⟨((bandCutSources_exact D K i hf).2.2.2.2.1 _).1 hm,
      farMeshShell_interval D i m K.far hvar htop⟩
  · intro a b hab
    have ha : a.val < src.length := by simpa using a.isLt
    have hb : b.val < src.length := by simpa using b.isLt
    rw [Set.disjoint_left]
    simp only [List.getElem_map]
    intro q hqa hqb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with ht | ht
    · exact (farMeshShell_lt D i _ _ K.far hvar (hs' _ _ ha hb ht) hqa hqb).false
    · exact (farMeshShell_lt D i _ _ K.far hvar (hs' _ _ hb ha ht) hqb hqa).false
  · intro a b hab x hx y hy
    have ha : a.val < src.length := by simpa using a.isLt
    have hb : b.val < src.length := by simpa using b.isLt
    simp only [List.getElem_map] at hx hy
    exact (farMeshShell_lt D i _ _ K.far hvar (hs' _ _ ha hb hab) hx hy).le

end SKUpper.Geometry
