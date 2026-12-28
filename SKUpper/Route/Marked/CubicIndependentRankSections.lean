module
public import SKUpper.Route.Marked.CubicIndependentSplitFactor
public import SKUpper.Route.Marked.CubicScheduledFactors
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat

open Marked.NativeSchedule
open private measurable_expectedSelfOverlapV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency true

private abbrev RankSpins (D : Trial) (s : Set ℝ) :=
  s × (Fin 2 → SourceSpin D)

private def rankPair {D : Trial} {s : Set ℝ} (z : RankSpins D s) : SourceSpin D × SourceSpin D :=
  (z.2 0, z.2 1)

private def rankCut {D : Trial} {s : Set ℝ} (z : RankSpins D s) : Level :=
  freeQuantile D z.1

private theorem measurable_rankPair (D : Trial) (s : Set ℝ) :
    Measurable (rankPair (D := D) (s := s)) :=
  (measurable_of_finite fun σ : Fin 2 → SourceSpin D => (σ 0, σ 1)).comp measurable_snd

private theorem measurable_rankCut (D : Trial) (s : Set ℝ) :
    Measurable (rankCut (D := D) (s := s)) := by
  change Measurable (fun z : RankSpins D s => freeQuantile D z.1)
  exact (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
    (measurable_subtype_coe.comp measurable_fst)

private def rankScalar {D : Trial} {s : Set ℝ} (color : Fin 2) (z : RankSpins D s) : ℝ :=
  sourcePairTest D color (fun _ _ _ => 1) 0 (rankPair z).1 (rankPair z).2

private def rankRest {D : Trial} {s : Set ℝ} (full : Bool) (z : RankSpins D s) : ℝ :=
  restoredDefect D full (rankCut z) (rankPair z).1 (rankPair z).2

private theorem measurable_rankScalar (D : Trial) (s : Set ℝ) (color : Fin 2) :
    Measurable (rankScalar (D := D) (s := s) color) := by
  exact (measurable_of_finite fun σ : SourceSpin D × SourceSpin D =>
    sourcePairTest D color (fun _ _ _ => 1) 0 σ.1 σ.2).comp (measurable_rankPair D s)

set_option maxHeartbeats 250000 in
private theorem measurable_rankRest (D : Trial) (s : Set ℝ) (full : Bool) :
    Measurable (rankRest (D := D) (s := s) full) := by
  cases full
  · change Measurable (fun z : RankSpins D s =>
      sourceRestOverlap D (rankPair z).1 (rankPair z).2 - extendedMean D (rankCut z))
    have hOld : Measurable (fun z : RankSpins D s =>
        sourceRestOverlap D (rankPair z).1 (rankPair z).2) :=
      (measurable_of_finite (fun p : SourceSpin D × SourceSpin D =>
        sourceRestOverlap D p.1 p.2)).comp (measurable_rankPair D s)
    have hNew : Measurable (fun z : RankSpins D s => extendedMean D (rankCut z)) :=
      (measurable_extendedMean D).comp (measurable_rankCut D s)
    exact hOld.sub hNew
  · change Measurable (fun z : RankSpins D s =>
      sourceFullOverlap D 1 (rankPair z).1 (rankPair z).2 - expectedSelfOverlap D (rankCut z))
    have hOld : Measurable (fun z : RankSpins D s =>
        sourceFullOverlap D 1 (rankPair z).1 (rankPair z).2) :=
      (measurable_of_finite (fun p : SourceSpin D × SourceSpin D =>
        sourceFullOverlap D 1 p.1 p.2)).comp (measurable_rankPair D s)
    have hNew : Measurable (fun z : RankSpins D s => expectedSelfOverlap D (rankCut z)) :=
      (measurable_expectedSelfOverlapV6 D).comp (measurable_rankCut D s)
    exact hOld.sub hNew

private def scheduledIndependentFactor (D : Trial) {s : Set ℝ} (F : HistoryFamily s 2)
    (color : Fin 2) (full : Bool) : ScheduledSplitFactor D s :=
  ⟨2, F, ⟨rankScalar color, rankRest full, measurable_rankScalar D s color,
    measurable_rankRest D s full⟩⟩

private theorem scheduledIndependentFactor_test {D : Trial} {s : Set ℝ} {F : HistoryFamily s 2}
    (color : Fin 2) (full : Bool) (w : s)
    (P : IndependentRankCertificate (F.history w) (freeQuantile D w) w) :
    (scheduledIndependentFactor D F color full).test w =
      splitIndependentRawTest D (F.history w) color full := by
  simp only [ScheduledSplitFactor.test, RestorationSlope.SplitTestOn.test,
    scheduledIndependentFactor, rankScalar, rankRest, rankCut, rankPair,
    splitIndependentRawTest, rawIndependentTest, P.raw_meet] <;> rfl

def independentSplitPayoff {D : Trial} {I : Type} [MeasurableSpace I]
    (A : SourceChoices D) (t : ℝ) (full : Bool) (suffix : List (Fin 2))
    (before : List (ScheduledSplitFactor D I)) (X : ScheduledSplitFactor D I)
    (after : List (ScheduledSplitFactor D I)) (color : Fin 2) (x : I) (w : ℝ) : ℝ :=
  splitSourceJet A t full suffix
    (before.map (fun Y => Y.test x) ++
      [X.test x, splitIndependentRawTest D ((A X.arity (X.history.history x)).independent w) color full] ++
        after.map (fun Y => Y.test x))

private theorem measurable_of_cover {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} {s : Fin 4 → Set Ω}
    (cover : ∀ x, ∃ i, x ∈ s i) (hs : ∀ i, MeasurableSet (s i))
    (hf : ∀ i, Measurable (fun x : s i => f x)) : Measurable f := by
  intro B hB
  have hPreimage : f ⁻¹' B =
      ⋃ i, Subtype.val '' ((fun x : s i => f x) ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := cover x
      exact mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [hPreimage]
  exact .iUnion fun i => (hs i).subtype_image (hf i hB)

private theorem relabel_sameList {D : Trial} (xs : List (SplitRawTreeTest D)) :
    List.Forall₂ SplitFactorRelabel xs xs := by
  induction xs with
  | nil => exact .nil
  | cons X _ ih => exact .cons (SplitFactorRelabel.refl X) ih

private theorem measurable_independentSplitPayoff_on_chart
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I]
    (A : SourceChoices D) (geometry : AllGeometry A) (t : ℝ) (full : Bool)
    (suffix : List (Fin 2)) (before : List (ScheduledSplitFactor D I))
    (X : ScheduledSplitFactor D I) (after : List (ScheduledSplitFactor D I)) (color : Fin 2)
    (hTail : ∀ (J : Type) [MeasurableSpace J] (factors : List (ScheduledSplitFactor D J)),
      Measurable (fun j => splitSourceJet A t full suffix (factors.map fun Y => Y.test j)))
    {S : Set ℝ} (F : HistoryFamily S 2)
    (cert : ∀ w : S, Nonempty (IndependentRankCertificate (F.history w) (freeQuantile D w) w)) :
    Measurable (fun p : {p : I × ℝ | p.2 ∈ Ioo 0 (1-D.s) ∧ p.2 ∈ S} =>
      (Ioo 0 (1-D.s)).indicator
        (independentSplitPayoff A t full suffix before X after color p.val.1) p.val.2) := by
  let Ω := {p : I × ℝ | p.2 ∈ Ioo 0 (1-D.s) ∧ p.2 ∈ S}
  let coords (p : Ω) : I × S := (p.val.1, ⟨p.val.2,p.property.2⟩)
  have hm : Measurable coords :=
    measurable_subtype_coe.fst.prodMk measurable_subtype_coe.snd.subtype_mk
  let pull (Y : ScheduledSplitFactor D I) := Y.comap (Prod.fst : I × S → I) measurable_fst
  let new := scheduledIndependentFactor D F color full
  let factors := before.map pull ++ [pull X, new.comap (Prod.snd : I × S → S) measurable_snd] ++
    after.map pull
  have h := (hTail (I × S) factors).comp hm
  have he : (fun p : Ω => (Ioo 0 (1-D.s)).indicator
        (independentSplitPayoff A t full suffix before X after color p.val.1) p.val.2) =
      fun p : Ω => splitSourceJet A t full suffix (factors.map fun Y => Y.test (coords p)) := by
    funext p
    have hw : p.val.2 ∈ Ioo 0 (1-D.s) := p.property.1
    obtain ⟨P⟩ := cert (coords p).2
    rw [indicator_of_mem hw, independentSplitPayoff]
    have hTest : new.test (coords p).2 = splitIndependentRawTest D (F.history (coords p).2) color full :=
      scheduledIndependentFactor_test color full (coords p).2 P
    simp only [factors, pull, List.map_append, List.map_cons, List.map_nil, List.map_map,
      ScheduledSplitFactor.test_comap, hTest]
    apply splitSourceJet_eq_of_Forall₂ dom A geometry (splitIndependentRelabel_of_geometry A geometry)
    apply List.rel_append
    · apply List.rel_append
      · exact relabel_sameList _
      · refine .cons (SplitFactorRelabel.refl _) (.cons ?_ .nil)
        exact splitIndependent_factor_relabel (D := D)
          (independentRankCertificate_of_source _ (geometry X.arity (X.history.history p.val.1))
            p.val.2 hw) P color full
    · exact relabel_sameList _
  rw [he]
  exact h

theorem measurable_masked_independentSplitPayoff
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I]
    (A : SourceChoices D) (geometry : AllGeometry A) (t : ℝ) (full : Bool)
    (suffix : List (Fin 2)) (before : List (ScheduledSplitFactor D I))
    (X : ScheduledSplitFactor D I) (after : List (ScheduledSplitFactor D I)) (color : Fin 2)
    (hTail : ∀ (J : Type) [MeasurableSpace J] (factors : List (ScheduledSplitFactor D J)),
      Measurable (fun j => splitSourceJet A t full suffix (factors.map fun Y => Y.test j))) :
    Measurable (fun p : I × ℝ => (Ioo 0 (1-D.s)).indicator
      (independentSplitPayoff A t full suffix before X after color p.1) p.2) := by
  let left : Set ℝ := {w | freeQuantile D w = 0}
  let mid : Set ℝ := {w | 0 < freeQuantile D w ∧ freeQuantile D w < 1}
  let right : Set ℝ := {w | freeQuantile D w = 1}
  let onChart (S : Set ℝ) : Set (I × ℝ) := {p | p.2 ∈ Ioo 0 (1-D.s) ∧ p.2 ∈ S}
  let nonPaying : Set (I × ℝ) := {p | p.2 ∉ Ioo 0 (1-D.s)}
  let regions : Fin 4 → Set (I × ℝ) := ![onChart left, onChart mid, onChart right, nonPaying]
  have hRank : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hLegal : MeasurableSet {p : I × ℝ | p.2 ∈ Ioo 0 (1-D.s)} :=
    measurable_snd measurableSet_Ioo
  have hChart {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (onChart S) :=
    hLegal.inter (measurable_snd hS)
  obtain ⟨⟨F₀,c₀⟩,⟨Fᵢ,cᵢ⟩,⟨F₁,c₁⟩⟩ := independentRankChart_three D
  refine measurable_of_cover (s := regions) ?_ ?_ ?_
  · intro p
    by_cases hw : p.2 ∈ Ioo 0 (1-D.s)
    · rcases lt_or_eq_of_le (show (0 : Level) ≤ freeQuantile D p.2 from
        (freeQuantile D p.2).property.1) with hp|hp
      · rcases lt_or_eq_of_le (show freeQuantile D p.2 ≤ (1 : Level) from
          (freeQuantile D p.2).property.2) with hq|hq
        · exact ⟨1, hw, hp, hq⟩
        · exact ⟨2, hw, hq⟩
      · exact ⟨0, hw, hp.symm⟩
    · exact ⟨3, hw⟩
  · intro i
    fin_cases i
    · exact hChart (hRank (measurableSet_singleton 0))
    · exact hChart (hRank measurableSet_Ioo)
    · exact hChart (hRank (measurableSet_singleton 1))
    · exact hLegal.compl
  · intro i
    fin_cases i
    · exact measurable_independentSplitPayoff_on_chart dom A geometry t full suffix before X
        after color hTail F₀ c₀
    · exact measurable_independentSplitPayoff_on_chart dom A geometry t full suffix before X
        after color hTail Fᵢ cᵢ
    · exact measurable_independentSplitPayoff_on_chart dom A geometry t full suffix before X
        after color hTail F₁ c₁
    · change Measurable (fun p : nonPaying => (Ioo 0 (1-D.s)).indicator
        (independentSplitPayoff A t full suffix before X after color p.val.1) p.val.2)
      have he : (fun p : nonPaying => (Ioo 0 (1-D.s)).indicator
          (independentSplitPayoff A t full suffix before X after color p.val.1) p.val.2) =
          fun _ : nonPaying => 0 := funext fun p => indicator_of_notMem p.property _
      rw [he]
      exact measurable_const

end SKUpper.Route.MarkedHeat
