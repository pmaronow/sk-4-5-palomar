module
public import SKUpper.MarkedAdapters.SingleForkMaskedBoundsV4
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
public import SKUpper.Marked.GenealogySourceSections
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.Assemblies.III.SingleForkPrimitiveV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked

def singleForkBaseV4 (q : Level) :
    {H : HistoryTree 2 // IsSingleForkOriginal q H.original ∧ NamedOriginalFork H 0 [.advance] ∧ H.nextMark = 1} :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨H,hG,hN,hM,_⟩ := prescribedHistoryExistenceV2 2 1 (SKUpper.singleForkOriginal q)
      (fun _ => [.advance]) (by decide) (fun _ => ⟨1,rfl⟩)
    exact ⟨⟨H,⟨SKUpper.singleForkSchedule_antitone q,hG⟩,hM 0,hN⟩⟩)

def singleForkRealizedAppendsV4 {D : Trial} (q : Level) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) : singleForkAppendsChoice D q :=
  ⟨connectedAppendsOfRealized (singleForkBaseV4 q).val (by decide) choices realized,
    (singleForkBaseV4 q).property⟩

def OnRealizedSingleForkMasksV4 (P : (D : Trial) → ConnectedAppends D 2 → Bool → Prop) : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary → SectionFive D K tag →
  ∀ q ∈ physicalInterior, ∀ (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (reuse : Bool), P D (singleForkRealizedAppendsV4 q choices realized).val reuse

def SingleForkMaskedInnerSectionsV4 : Prop := OnRealizedSingleForkMasksV4 fun D A reuse =>
  SingleForkWithinAE (D := D) A.base fun u =>
    RankedSourceSections D (u.apply A.first).after.skeleton (singleForkWithinTests (singleForkBothFreshPart A reuse u))

def SingleForkMaskedOuterSectionsV4 : Prop := OnRealizedSingleForkMasksV4 fun D A reuse =>
  RankedSourceSections D A.base.skeleton (singleForkWithinTests fun u =>
    withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A reuse u))

def singleForkMaskIntegrableV4 (D : Trial) (A : ConnectedAppends D 2) (reuse : Bool) : Prop :=
  (SingleForkWithinAE (D := D) A.base fun u =>
    RankedSourceIntegrable D (u.apply A.first).after.skeleton
      (singleForkWithinTests (singleForkBothFreshPart A reuse u))) ∧
    RankedSourceIntegrable D A.base.skeleton (singleForkWithinTests fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A reuse u))

private theorem within_integrable {D : Trial} {k : ℕ} (H : HistoryTree k)
    (f : WithinMove H.vertices k → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ u, |f u| ≤ M)
    (sec : RankedSourceSections D H.skeleton (singleForkWithinTests f)) :
    RankedSourceIntegrable D H.skeleton (singleForkWithinTests f) := by
  obtain ⟨hOld,hSep,hSame,hBr,hInd⟩ := sec
  let _ := finite_addressRankMeasure D H.skeleton
  let _ := freeRanks_finite D
  have bounded {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
      {g : α → ℝ} (m : AEStronglyMeasurable g μ) (b : ∀ z, |g z| ≤ M) : Integrable g μ :=
    (integrable_const M).mono' m (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using b z)
  refine ⟨fun i => bounded (hOld i) (fun a => hf (.oldFresh i a)),
    bounded hSep (fun z => hf (.separate z.1 z.2)), bounded hSame ?_, bounded hBr ?_,
    bounded hInd (fun _ => by simpa only [singleForkWithinTests, abs_zero] using hM)⟩
  · intro b
    have hn : 0 ≤ cdf D (choiceAddress D H.skeleton b).2 := Paper.parisiCDF_nonneg D.profile.val _
    rw [abs_mul,abs_of_nonneg hn]
    have hu : cdf D (choiceAddress D H.skeleton b).2 ≤ 1 := Paper.parisiCDF_le_one D.profile.val _
    exact (mul_le_mul hu (hf (.same b)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro z
    split_ifs
    · exact hf (.branch z.1 z.2)
    · simpa only [abs_zero] using hM

theorem singleForkRealizedSectionsV4 (inner : SingleForkMaskedInnerSectionsV4)
    (outer : SingleForkMaskedOuterSectionsV4) : OnRealizedSingleForkMasksV4 singleForkMaskIntegrableV4 := by
  intro D K tag htag hD q hq choices hA reuse
  let A := (singleForkRealizedAppendsV4 q choices hA).val
  have hi := inner D K tag htag hD q hq choices hA reuse
  have ho := outer D K tag htag hD q hq choices hA reuse
  have innerI (u : A.FirstChoice) := within_integrable (D := D) (u.apply A.first).after _ 24
    (by norm_num) (singleForkBothFreshPart_abs_le D K tag htag hD A reuse u)
  refine ⟨?_,within_integrable (D := D) A.base _ 1752 (by norm_num)
    (singleForkBothFreshInner_abs_le D K tag htag hD A reuse) ho⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hi
  refine ⟨fun i j h => innerI _ (h₀ i j h),fun i => ?_,?_,?_,?_⟩
  · filter_upwards [h₁ i] with z hz using innerI _ hz
  · filter_upwards [h₂] with z hz using innerI _ hz
  · filter_upwards [h₃] with z hz using innerI _ hz
  · filter_upwards [h₄] with z hz using fun he => innerI _ (hz he)

theorem singleForkBothFresh_eq_add_onV4 {D : Trial} (A : ConnectedAppends D 2)
    (distinct : singleForkMaskIntegrableV4 D A false) (reused : singleForkMaskIntegrableV4 D A true) :
    sourcePrefactor D false * A.integral (fun u v =>
      let X := A.summand u v
      if isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second) then
        scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) else 0) =
      sourcePrefactor D false * A.integral (singleForkBothFreshPart A false) +
        sourcePrefactor D false * A.integral (singleForkBothFreshPart A true) := by
  let f (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
    let X := A.summand u v
    if isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second) then
      scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) else 0
  obtain ⟨hinner₀,houter₀⟩ := distinct
  obtain ⟨hinner₁,houter₁⟩ := reused
  let P (u : A.FirstChoice) :=
    withinMoveIntegral (D := D) (u.apply A.first).after (f u) =
      withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A false u) +
      withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A true u)
  have innerAdd (u : A.FirstChoice)
      (h₀ : RankedSourceIntegrable D (u.apply A.first).after.skeleton
        (singleForkWithinTests (singleForkBothFreshPart A false u)))
      (h₁ : RankedSourceIntegrable D (u.apply A.first).after.skeleton
        (singleForkWithinTests (singleForkBothFreshPart A true u))) : P u := by
    apply SKUpper.singleForkWithinIntegral_add_of_ae _ h₀ h₁
    refine ⟨fun _ _ _ => SKUpper.bothFresh_part_add A u _, fun _ => .of_forall fun _ => SKUpper.bothFresh_part_add A u _,
      .of_forall fun _ => SKUpper.bothFresh_part_add A u _, .of_forall fun _ => SKUpper.bothFresh_part_add A u _,
      .of_forall fun _ _ => SKUpper.bothFresh_part_add A u _⟩
  have outerAdd : SingleForkWithinAE (D := D) A.base P := by
    refine ⟨fun i j h => innerAdd _ (hinner₀.1 i j h) (hinner₁.1 i j h), ?_, ?_, ?_, ?_⟩
    · intro i
      filter_upwards [hinner₀.2.1 i, hinner₁.2.1 i] with a ha hb using innerAdd _ ha hb
    · filter_upwards [hinner₀.2.2.1, hinner₁.2.2.1] with z ha hb using innerAdd _ ha hb
    · filter_upwards [hinner₀.2.2.2.1, hinner₁.2.2.2.1] with a ha hb using innerAdd _ ha hb
    · filter_upwards [hinner₀.2.2.2.2, hinner₁.2.2.2.2] with z ha hb hz using
        innerAdd _ (ha hz) (hb hz)
  change sourcePrefactor D false * A.integral f = _
  unfold ConnectedAppends.integral
  rw [SKUpper.singleForkWithinIntegral_add_of_ae _ houter₀ houter₁ outerAdd,mul_add]

end SKUpper.Marked
