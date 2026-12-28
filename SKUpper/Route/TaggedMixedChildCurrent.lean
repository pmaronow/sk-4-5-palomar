module
public import SKUpper.Route.TaggedFourSpin
public import SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SKUpper.Route
open TaggedDisconnectedV3
open private withinMoveIntegral_congr_legal withinMoveIntegral_const_mul
  from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private legalMoveAppendMarks keepOriginalTag newMarks_haveRanks dropStrictFuture
  from SKUpper.Assemblies.III.TaggedEarlierV3
open private tagValue tag_branch from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

private theorem legalAppendMarks {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hg : CanonicalAppendGeometry A)
    (v : WithinMove H.vertices k) (hv : legalWithinMove D H v) :
    ∃ extra, AppendMarks (v.apply A) extra ∧ ∀ m ∈ extra, m.rank ≠ none := by
  cases v with
  | oldPair i j h => exact legalMoveAppendMarks hg _ trivial
  | oldFresh i b => exact legalMoveAppendMarks hg _ hv
  | separate b c => exact legalMoveAppendMarks hg _ hv
  | same b => exact legalMoveAppendMarks hg _ hv
  | branch b w =>
    obtain ⟨i, j, _, _, _, _, _, _, _, _, _, hm⟩ := hg.2.2.2.2.1 b w hv.1 hv.2.1 hv.2.2
    refine ⟨_, hm, fun m hmem => ?_⟩
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact newMarks_haveRanks _ _ _ m hmem
    · rcases List.mem_singleton.mp hmem with rfl
      simp

private theorem selectedTags_iff {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (r s : Level) (u : A.FirstChoice) (v : A.SecondChoice u)
    (hv : legalWithinMove D (u.apply A.first).after v) :
    selectedTags A r s u v ↔
      atOriginalTag (u.apply A.first).after ((u.apply A.first).first, (u.apply A.first).second) r ∧
      atOriginalTag (v.apply (A.second u)).after
        ((v.apply (A.second u)).first, (v.apply (A.second u)).second) s := by
  obtain ⟨extra, hm, he⟩ := legalAppendMarks (A.secondGeometry u) v hv
  unfold selectedTags ConnectedAppends.summand
  dsimp only
  exact and_congr_left' (keepOriginalTag _ hm he _ _ _)

private def secondSelectedMoment {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (s : Level) (B : Finset (Fin 3)) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  if atOriginalTag (v.apply (A.second u)).after
      ((v.apply (A.second u)).first, (v.apply (A.second u)).second) s
  then scalarPairMoment D (A.summand u v) a b B else 0

private theorem selectedMoment_integral {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) (B : Finset (Fin 3)) (u : A.FirstChoice) :
    let H := (u.apply A.first).after
    withinMoveIntegral (D := D) H (selectedMoment A a b r s B u) =
      firstTagWeight A r u * withinMoveIntegral (D := D) H (secondSelectedMoment A a b s B u) := by
  dsimp only
  rw [← TaggedDisconnectedV3.withinMoveIntegral_const_mul D _]
  apply TaggedDisconnectedV3.withinMoveIntegral_congr_legal D _ (Nat.zero_lt_of_lt (u.apply A.first).first.isLt)
  intro v hv
  unfold selectedMoment firstTagWeight secondSelectedMoment
  simp only [selectedTags_iff A r s u v hv]
  split_ifs <;> simp_all

private theorem secondSelectedMoment_firstPair {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (s : Level) (u : A.FirstChoice) (v : A.SecondChoice u) :
    secondSelectedMoment A a b s {1, 2} u v =
      taggedSecondFourSpin D (v.apply (A.second u)) (u.apply A.first).first (u.apply A.first).second s := by
  have hs : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  simp only [secondSelectedMoment, taggedSecondFourSpin, taggedScalarSpinMoment, scalarPairMoment,
    Finset.prod_insert hs, Finset.prod_singleton]
  rfl

private theorem secondSelectedMoment_originalPair {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (s : Level) (u : A.FirstChoice) (v : A.SecondChoice u) :
    secondSelectedMoment A a b s {0, 2} u v =
      taggedSecondFourSpin D (v.apply (A.second u)) ((u.apply A.first).keep.spin a)
        ((u.apply A.first).keep.spin b) s := by
  have hs : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  simp only [secondSelectedMoment, taggedSecondFourSpin, taggedScalarSpinMoment, scalarPairMoment,
    Finset.prod_insert hs, Finset.prod_singleton]
  rfl

theorem taggedFourthMoment_withinMove_eq_current {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (hGeom : CanonicalAppendGeometry A) (hk : 0 < k)
    (i j : Fin k) (s : Level) :
    withinMoveIntegral (D := D) H (fun v => taggedSecondFourSpin D (v.apply A) i j s) =
      TaggedEarlierV3.oldAndCurrentIntegral (D := D) H
        (fun v => taggedSecondFourSpin D (v.apply A) i j s) := by
  apply dropStrictFuture H hk
  intro b hb
  exact Filter.Eventually.of_forall fun w hw hgt => by
    have h := tag_branch hGeom s hb hw hgt
    unfold tagValue at h
    have ht : ¬atOriginalTag (A.branch b w).after ((A.branch b w).first,(A.branch b w).second) s := by
      intro ht
      rw [ite_eq_left ht] at h
      exact one_ne_zero h
    exact ite_eq_right ht

theorem taggedMixedCurrentBlocks {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) (u : A.FirstChoice) :
    let U := u.apply A.first
    let V := A.second u
    (withinMoveIntegral (D := D) U.after (selectedMoment A a b r s {1, 2} u) =
        firstTagWeight A r u * TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after
          (fun v => taggedSecondFourSpin D (v.apply V) U.first U.second s)) ∧
    (withinMoveIntegral (D := D) U.after (selectedMoment A a b r s {0, 2} u) =
        firstTagWeight A r u * TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after
          (fun v => taggedSecondFourSpin D (v.apply V) (U.keep.spin a) (U.keep.spin b) s)) := by
  let U := u.apply A.first
  let V := A.second u
  have hPositive : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
  constructor
  · rw [selectedMoment_integral, funext (secondSelectedMoment_firstPair A a b s u)]
    exact congrArg (firstTagWeight A r u * ·)
      (taggedFourthMoment_withinMove_eq_current V (A.secondGeometry u) hPositive U.first U.second s)
  · rw [selectedMoment_integral, funext (secondSelectedMoment_originalPair A a b s u)]
    exact congrArg (firstTagWeight A r u * ·)
      (taggedFourthMoment_withinMove_eq_current V (A.secondGeometry u) hPositive
        (U.keep.spin a) (U.keep.spin b) s)

def taggedMixedCurrentValues {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (s : Level) (u : A.FirstChoice) : ℝ × ℝ :=
  let U := u.apply A.first
  let V := A.second u
  (TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after
      (fun v => taggedSecondFourSpin D (v.apply V) U.first U.second s),
   TaggedEarlierV3.oldAndCurrentIntegral (D := D) U.after
      (fun v => taggedSecondFourSpin D (v.apply V) (U.keep.spin a) (U.keep.spin b) s))

private theorem taggedMixedConstants_of_active_values {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level)
    (hValues : ∀ u v, legalWithinMove D A.base u → legalWithinMove D A.base v →
      firstTagWeight A r u = 1 → firstTagWeight A r v = 1 →
      taggedMixedCurrentValues A a b s u = taggedMixedCurrentValues A a b s v) :
    ∃ d₁ d₂ : ℝ, ∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {1,2} u) = d₁ * firstTagWeight A r u ∧
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {0,2} u) = d₂ * firstTagWeight A r u := by
  let value := taggedMixedCurrentValues A a b s
  have hMask (u : A.FirstChoice) : firstTagWeight A r u = 0 ∨ firstTagWeight A r u = 1 := by
    dsimp only [firstTagWeight]
    split_ifs <;> simp
  have hRead (u : A.FirstChoice) :
      withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {1,2} u) =
          firstTagWeight A r u * (value u).1 ∧
      withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {0,2} u) =
          firstTagWeight A r u * (value u).2 :=
    taggedMixedCurrentBlocks A a b r s u
  by_cases hExists : ∃ u, legalWithinMove D A.base u ∧ firstTagWeight A r u = 1
  · obtain ⟨u,hu,hwu⟩ := hExists
    refine ⟨(value u).1,(value u).2,fun v hv => ?_⟩
    obtain ⟨hFirst,hSecond⟩ := hRead v
    rcases hMask v with h0 | h1
    · simp [hFirst,hSecond,h0]
    · have he : value v = value u := hValues v u hv hu h1 hwu
      simp [hFirst,hSecond,h1,he]
  · refine ⟨0,0,fun v hv => ?_⟩
    obtain ⟨hFirst,hSecond⟩ := hRead v
    have h0 := (hMask v).resolve_right (fun h1 => hExists ⟨v,hv,h1⟩)
    simp [hFirst,hSecond,h0]

theorem taggedMixedMomentsV3_of_active_current
    (h : OnPrescribedPackets (fun {D} {_} A a b r s =>
      ∀ u v, legalWithinMove D A.base u → legalWithinMove D A.base v →
        firstTagWeight A r u = 1 → firstTagWeight A r v = 1 →
        taggedMixedCurrentValues A a b s u = taggedMixedCurrentValues A a b s v)) :
    MixedMomentsV3Statement := by
  intro D K tag hTag hTrial p hp
  obtain ⟨hSingle,hProtected⟩ := h D K tag hTag hTrial p hp
  constructor
  · intro A
    exact taggedMixedConstants_of_active_values A.val 0 1 p p (hSingle A)
  · intro q hq hpq A r s hr hs
    exact taggedMixedConstants_of_active_values A.val 0 1 r s (hProtected q hq hpq A r s hr hs)

end SKUpper.Route
