module
public import SKUpper.Assemblies.VI.ReservedSelectedRawFixedJointV1
import all SKUpper.Assemblies.VI.ReservedSelectedRawFixedJointV1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper SKUpper.Marked
open scoped BigOperators Classical

namespace SKUpper.Route

def rawFixedJointSectionLabel {key : ReservedSourceKeyV2} (anchor : key.Labels)
    (slot : Fin key.rankCount) (w : ℝ) : key.Labels :=
  (anchor.1, Function.update anchor.2 slot w)

theorem measurable_rawFixedJointSectionLabel {key : ReservedSourceKeyV2} (anchor : key.Labels)
    (slot : Fin key.rankCount) : Measurable (rawFixedJointSectionLabel anchor slot) := by
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro j
  by_cases h : j = slot
  · subst j
    simp only [Function.update_self]
    exact measurable_id
  · simpa only [Function.update_of_ne h] using (measurable_const : Measurable (fun _ : ℝ => anchor.2 j))

theorem rawFixedJointSectionLabel_coordinates {key : ReservedSourceKeyV2} (anchor : key.Labels)
    (slot : Fin key.rankCount) (w : ℝ) :
    let y := rawFixedJointSectionLabel anchor slot w
    y.1 = anchor.1 ∧ y.2 slot = w ∧ ∀ j, j ≠ slot → y.2 j = anchor.2 j := by
  refine ⟨rfl, by simp [rawFixedJointSectionLabel], ?_⟩
  intro j hj
  simp [rawFixedJointSectionLabel, hj]

private theorem rawFixedJointPair_on_model
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) (hPrefix : key.freshPart = .prefix)
    {y : key.Labels} (hy : y ∈ P.native.occupied)
    (hMeet : let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    {q o f : Level} (hq : y.1.2 = q) (ho : reservedOriginalMeetV2 key (P.native.source y) = o)
    (hf : freeQuantile D (y.2 P.native.slot) = f) (hqo : q ≤ o) :
    (P.native.paying.testLaw y).map Prod.snd = (rawFixedJointModelLaw D q).map (fun x =>
      (rawFixedJointExterior D a q o (rawFixedJointModelRead D q o q x), centeredSelf D f x.1)) := by
  let p := if key.tied then y.1.2 else y.1.1
  have hqp : q ≤ p := by
    rw [← hq]
    have hExterior := (paired.ordered _ (P.occupied_subset hy).1).2.1.le
    cases h : key.tied <;> simp [p,h,hExterior]
  let antitone := (protectedSchedule_antitone_iff p q).2 hqp
  let G : OriginalTree 4 := ⟨3,protectedTree,protectedSchedule p q,⟨antitone,rfl,rfl⟩,protectedLabels⟩
  have hG : IsProtectedOriginal p q G := ⟨antitone,rfl⟩
  have hSeed : IsProtectedOriginal p y.1.2 G := hq.symm ▸ hG
  have hPay := selectedRawFixedJointPair_to_seed P hPrefix hy hMeet G hSeed
  dsimp only at hPay
  rw [ho, hf, hq] at hPay
  rw [hPay, ← Measure.map_map (measurable_rawFixedJointPayoff D a q o f)
    (measurable_rawFixedJointRead D G 0 2 3 q o f), rawFixedJointModelRead_law domain hqo G hG,
    Measure.map_map (measurable_rawFixedJointPayoff D a q o f) (measurable_rawFixedJointModelRead D q o f)]
  exact congrArg ((rawFixedJointModelLaw D q).map) (funext (rawFixedJointPayoff_physical D a q o f))

private theorem rawFixedJoint_integral_on_model
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) (hPrefix : key.freshPart = .prefix)
    {y : key.Labels} (hy : y ∈ P.native.occupied)
    (hMeet : let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    {q o f : Level} (hq : y.1.2 = q) (ho : reservedOriginalMeetV2 key (P.native.source y) = o)
    (hf : freeQuantile D (y.2 P.native.slot) = f) (hqo : q ≤ o) :
    (∫ x, x.2.1 * x.2.2 ∂P.native.paying.testLaw y) =
      ∫ x, rawFixedJointExterior D a q o (rawFixedJointModelRead D q o q x) * centeredSelf D f x.1
        ∂rawFixedJointModelLaw D q := by
  have hMul : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := measurable_fst.mul measurable_snd
  have hSelf : Measurable (centeredSelf D f) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D)
      (oldTimeBound D) f).sub_const _
  have hRead : Measurable (fun x : RawFixedJointSample D =>
      (rawFixedJointExterior D a q o (rawFixedJointModelRead D q o q x), centeredSelf D f x.1)) :=
    ((measurable_rawFixedJointExterior D a q o).comp (measurable_rawFixedJointModelRead D q o q)).prodMk
      (hSelf.comp measurable_fst)
  rw [← integral_map measurable_snd.aemeasurable hMul.aestronglyMeasurable,
    rawFixedJointPair_on_model domain P hPrefix hy hMeet hq ho hf hqo,
    integral_map hRead.aemeasurable hMul.aestronglyMeasurable]

section Sections

variable {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
  {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2} {n : ℕ}
  (pieces : Fin n → ReservedPairedNativePieceV3 D π a true paired key)
  (anchor : key.Labels) (slot : Fin key.rankCount)

def rawFixedJointSectionWeight (w : ℝ) : ℝ :=
  ∑ j, if rawFixedJointSectionLabel anchor slot w ∈ (pieces j).native.occupied then
    (pieces j).native.paying.coefficient (rawFixedJointSectionLabel anchor slot w) else 0

theorem rawFixedJointSectionWeight_measurable : Measurable (rawFixedJointSectionWeight pieces anchor slot) := by
  unfold rawFixedJointSectionWeight
  exact Finset.measurable_sum _ fun j _ =>
    ((pieces j).measurableCoefficient.comp (measurable_rawFixedJointSectionLabel anchor slot)).ite
      ((pieces j).native.occupiedMeasurable.preimage (measurable_rawFixedJointSectionLabel anchor slot))
      measurable_const

theorem rawFixedJointSectionWeight_integral_on_band (band : ℕ) (g : ℝ → ℝ)
    (hBand : ∀ j w, rawFixedJointSectionLabel anchor slot w ∈ (pieces j).native.occupied →
      freeQuantile D w ∈ cdfBand D band) :
    (∫ w, rawFixedJointSectionWeight pieces anchor slot w * g w ∂freeRanks D.s) =
    ∫ w, rawFixedJointSectionWeight pieces anchor slot w * g w
      ∂(freeRanks D.s).restrict (freeQuantile D ⁻¹' cdfBand D band) := by
  let S := freeQuantile D ⁻¹' cdfBand D band
  have hS : MeasurableSet S :=
    (show (cdfBand D band).OrdConnected from ⟨Geometry.cdfBand_interval D band⟩).measurableSet.preimage
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  change _ = ∫ w in S, rawFixedJointSectionWeight pieces anchor slot w * g w ∂freeRanks D.s
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    by_cases hw : w ∈ S
    · simp [hw]
    · have hNone (j : Fin n) : rawFixedJointSectionLabel anchor slot w ∉ (pieces j).native.occupied :=
        fun hy => hw (hBand j w hy)
      simp [hw, rawFixedJointSectionWeight, hNone]

private theorem rawFixedJointSectionWeight_at {w : ℝ} {j : Fin n}
    (hDisjoint : Pairwise fun j k => Disjoint (pieces j).native.occupied (pieces k).native.occupied)
    (hj : rawFixedJointSectionLabel anchor slot w ∈ (pieces j).native.occupied) :
    rawFixedJointSectionWeight pieces anchor slot w =
      (pieces j).native.paying.coefficient (rawFixedJointSectionLabel anchor slot w) := by
  unfold rawFixedJointSectionWeight
  rw [Finset.sum_eq_single j]
  · simp only [ite_eq_left hj]
  · intro k _ hkj
    have hk := fun hk => Set.disjoint_left.mp (hDisjoint hkj) hk hj
    exact ite_eq_right hk
  · simp

theorem rawFixedJointSectionWeight_bound {B : ℝ} (hB : 0 ≤ B)
    (hDisjoint : Pairwise fun j k => Disjoint (pieces j).native.occupied (pieces k).native.occupied)
    (hBound : ∀ j w, rawFixedJointSectionLabel anchor slot w ∈ (pieces j).native.occupied →
      |(pieces j).native.paying.coefficient (rawFixedJointSectionLabel anchor slot w)| ≤ B) :
    ∀ w, |rawFixedJointSectionWeight pieces anchor slot w| ≤ B := by
  intro w
  by_cases h : ∃ j, rawFixedJointSectionLabel anchor slot w ∈ (pieces j).native.occupied
  · obtain ⟨j,hj⟩ := h
    rw [rawFixedJointSectionWeight_at pieces anchor slot hDisjoint hj]
    exact hBound j w hj
  · simpa [rawFixedJointSectionWeight, not_exists.mp h] using hB

variable {K : Constants D.β} {tag : TrialClass}

theorem rawFixedJointSectionWeight_native
    (domain : sourceTestDomain D K tag) {o : Level} (hqo : anchor.1.2 ≤ o)
    (hPrefix : key.freshPart = .prefix) (hSlot : ∀ j, (pieces j).native.slot = slot)
    (hDisjoint : Pairwise fun j k => Disjoint (pieces j).native.occupied (pieces k).native.occupied)
    (hOriginal : ∀ j w, let y := rawFixedJointSectionLabel anchor slot w
      y ∈ (pieces j).native.occupied → reservedOriginalMeetV2 key ((pieces j).native.source y) = o)
    (hMeet : ∀ j w, let y := rawFixedJointSectionLabel anchor slot w
      y ∈ (pieces j).native.occupied → let M := (pieces j).native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (w : ℝ) (nonzero : rawFixedJointSectionWeight pieces anchor slot w ≠ 0) :
    let y := rawFixedJointSectionLabel anchor slot w
    ∃ j, y ∈ (pieces j).native.occupied ∧
      rawFixedJointSectionWeight pieces anchor slot w = (pieces j).native.paying.coefficient y ∧
      (∫ x, x.2.1 * x.2.2 ∂(pieces j).native.paying.testLaw y) =
        ∫ x, rawFixedJointExterior D a anchor.1.2 o (rawFixedJointModelRead D anchor.1.2 o anchor.1.2 x) *
          centeredSelf D (freeQuantile D w) x.1 ∂rawFixedJointModelLaw D anchor.1.2 := by
  intro y
  have existsPiece : ∃ j, y ∈ (pieces j).native.occupied := by
    by_contra hn
    exact nonzero (by simp [rawFixedJointSectionWeight, ← show y = rawFixedJointSectionLabel anchor slot w from rfl,
      not_exists.mp hn])
  obtain ⟨j,hj⟩ := existsPiece
  have hRank : freeQuantile D (y.2 (pieces j).native.slot) = freeQuantile D w := by
    rw [hSlot j]
    simp [y,rawFixedJointSectionLabel]
  exact ⟨j,hj,rawFixedJointSectionWeight_at pieces anchor slot hDisjoint hj,
    rawFixedJoint_integral_on_model domain (pieces j) hPrefix hj (hMeet j w hj) rfl
      (hOriginal j w hj) hRank hqo⟩

def rawFixedJointSectionIntegrand (j : Fin n) (w : ℝ) : ℝ :=
  let y := rawFixedJointSectionLabel anchor slot w
  if y ∈ (pieces j).native.occupied then (pieces j).native.paying.coefficient y *
    (∫ x, x.2.1 * x.2.2 ∂(pieces j).native.paying.testLaw y) else 0

theorem rawFixedJointSection_integral
    (domain : sourceTestDomain D K tag) {o : Level} (hqo : anchor.1.2 ≤ o)
    (hPrefix : key.freshPart = .prefix) (hSlot : ∀ j, (pieces j).native.slot = slot)
    (hOriginal : ∀ j w, let y := rawFixedJointSectionLabel anchor slot w
      y ∈ (pieces j).native.occupied → reservedOriginalMeetV2 key ((pieces j).native.source y) = o)
    (hMeet : ∀ j w, let y := rawFixedJointSectionLabel anchor slot w
      y ∈ (pieces j).native.occupied → let M := (pieces j).native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (ν : Measure ℝ) (hIntegrable : ∀ j, Integrable (rawFixedJointSectionIntegrand pieces anchor slot j) ν) :
    ∑ j, ∫ w, rawFixedJointSectionIntegrand pieces anchor slot j w ∂ν =
      ∫ w, rawFixedJointSectionWeight pieces anchor slot w *
        (∫ x, rawFixedJointExterior D a anchor.1.2 o (rawFixedJointModelRead D anchor.1.2 o anchor.1.2 x) *
          centeredSelf D (freeQuantile D w) x.1 ∂rawFixedJointModelLaw D anchor.1.2) ∂ν := by
  rw [← integral_finsetSum _ (fun j _ => hIntegrable j)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    let y := rawFixedJointSectionLabel anchor slot w
    change (∑ j, rawFixedJointSectionIntegrand pieces anchor slot j w) =
      rawFixedJointSectionWeight pieces anchor slot w * _
    unfold rawFixedJointSectionWeight
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hy : y ∈ (pieces j).native.occupied
    · have hRank : freeQuantile D (y.2 (pieces j).native.slot) = freeQuantile D w := by
        rw [hSlot j]
        simp [y,rawFixedJointSectionLabel]
      simp only [rawFixedJointSectionIntegrand, y, ite_eq_left hy]
      rw [rawFixedJoint_integral_on_model domain (pieces j) hPrefix hy (hMeet j w hy)
        (q := anchor.1.2) rfl (hOriginal j w hy) hRank hqo]
    · simp only [rawFixedJointSectionIntegrand, y, ite_eq_right hy, zero_mul]

end Sections

end SKUpper.Route
