module
public import SKUpper.MarkedAdapters.ClockRoundedRankLawV5
import all SKUpper.MarkedAdapters.ClockRoundedRankLawV5
import all SKUpper.MarkedAdapters.ClockRetainedScoresV5
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter SKUpper.SourceConstruction
open scoped Topology BigOperators Classical

namespace SKUpper.Marked.ClockRetained

open private clockGraft clockGraft_eq_of_meets from SKUpper.MarkedAdapters.ClockRoundedRankLawV5
open private appendLabel freshLabels_injective future_contactTable oldFresh_labelPattern oldFresh_contactTable
  choice_legalAddress twoExit_contactTable from SKUpper.MarkedAdapters.RoundedRankLawV4
open private meets_two from SKUpper.MarkedAdapters.RetainedIndependentPairV4
open private rounded_admissible from SKUpper.MarkedAdapters.ClockRetainedScoresV5

set_option maxHeartbeats 1300000

private theorem roundedClockFutureGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (b : AddressChoice H.vertices) (w : ℝ)
    (hb : legalChoice D H.skeleton b) (hw : w ∈ Ioo 0 (1 - D.s))
    (hl : (choiceAddress D H.skeleton b).2 < freeQuantile D w)
    (R : CascadeRow ((D.N-1)+2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow R) :
    clockGraft D (A.branch b w) R color P M j =
      clockGraft D (B.branch b w) R color P M j := by
  have left : FutureGeometry D H b w (A.branch b w) := hA.2.2.2.2.1 b w hb hw hl
  have right : FutureGeometry D H b w (B.branch b w) := hB.2.2.2.2.1 b w hb hw hl
  have hInjective {C : AddressedAppend H} (h : FutureGeometry D H b w C) :
      Function.Injective (appendLabel C) := by
    obtain ⟨_, _, _, _, _, _, _, f₁, f₂, _, _, _⟩ := h
    exact freshLabels_injective _ f₁ f₂
  apply clockGraft_eq_of_meets D _ _ R color P M j hR
  · intro i l
    exact ⟨fun e => congrArg _ (hInjective left e), fun e => congrArg _ (hInjective right e)⟩
  · intro i l
    exact (future_contactTable D _ b w hb left M j i l).trans
      (future_contactTable D _ b w hb right M j i l).symm

private theorem roundedClockOldFreshGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (i : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (R : CascadeRow ((D.N-1)+2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow R) :
    clockGraft D (A.oldFresh i b) R color P M j =
      clockGraft D (B.oldFresh i b) R color P M j := by
  have left : OldFreshGeometry D H i b (A.oldFresh i b) := hA.2.1 i b hb
  have right : OldFreshGeometry D H i b (B.oldFresh i b) := hB.2.1 i b hb
  apply clockGraft_eq_of_meets D _ _ R color P M j hR
  · intro u v
    obtain ⟨_, _, e₁, f₁, _, _⟩ := left
    obtain ⟨_, _, e₂, f₂, _, _⟩ := right
    exact (oldFresh_labelPattern _ e₁ f₁ u v).trans (oldFresh_labelPattern _ e₂ f₂ u v).symm
  · intro u v
    exact (oldFresh_contactTable D _ i b hb left M j u v).trans
      (oldFresh_contactTable D _ i b hb right M j u v).symm

private theorem roundedClockSeparateGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hc : legalChoice D H.skeleton c)
    (R : CascadeRow ((D.N-1)+2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow R) :
    clockGraft D (A.separate b c) R color P M j =
      clockGraft D (B.separate b c) R color P M j := by
  obtain ⟨_, _, la, ra, f₁a, f₂a, da, _, _⟩ := hA.2.2.1 b c hb hc
  obtain ⟨_, _, lb, rb, f₁b, f₂b, db, _, _⟩ := hB.2.2.1 b c hb hc
  have ainj := freshLabels_injective _ f₁a f₂a
  have binj := freshLabels_injective _ f₁b f₂b
  apply clockGraft_eq_of_meets D _ _ R color P M j hR
  · intro i l
    exact ⟨fun e => congrArg _ (ainj e), fun e => congrArg _ (binj e)⟩
  · intro i l
    exact (twoExit_contactTable _ (choice_legalAddress hb) (choice_legalAddress hc)
      la ra f₁a f₂a da M j i l).trans
      (twoExit_contactTable _ (choice_legalAddress hb) (choice_legalAddress hc)
        lb rb f₁b f₂b db M j i l).symm

private theorem roundedClockSameGraft_eq {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (R : CascadeRow ((D.N-1)+2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow R) :
    clockGraft D (A.same b) R color P M j =
      clockGraft D (B.same b) R color P M j := by
  obtain ⟨_, la, f₁a, f₂a, da, _, _⟩ := hA.2.2.2.1 b hb
  obtain ⟨_, lb, f₁b, f₂b, db, _, _⟩ := hB.2.2.2.1 b hb
  have ainj := freshLabels_injective _ f₁a f₂a
  have binj := freshLabels_injective _ f₁b f₂b
  have legal := choice_legalAddress hb
  apply clockGraft_eq_of_meets D _ _ R color P M j hR
  · intro i l
    exact ⟨fun e => congrArg _ (ainj e), fun e => congrArg _ (binj e)⟩
  · intro i l
    exact (twoExit_contactTable _ legal legal la la f₁a f₂a da M j i l).trans
      (twoExit_contactTable _ legal legal lb lb f₁b f₂b db M j i l).symm

open private roundedAppendMeet oldTerminal from SKUpper.MarkedAdapters.RoundedRankLawV4
open private vertexMeet_old_pair nativeMeet_eq_vertexMeet from
  SKUpper.MarkedAdapters.RoundedRankGeometryV4

private theorem roundedClockOldPair_invariant {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A B : AddressedSource D H)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B)
    (i l : Fin k) (hil : i ≠ l)
    (R : CascadeRow ((D.N-1)+2)) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow R) :
    clockGraft D (A.oldPair i l hil) R color P M j =
      clockGraft D (B.oldPair i l hil) R color P M j := by
  let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
  have role_eq (C : AddressedSource D H) (hc : CanonicalAppendGeometry C) (u : Fin k ⊕ Bool) :
      appendLabel (C.oldPair i l hil) u = (C.oldPair i l hil).keep.spin (owner u) := by
    rcases u with u | u
    · rfl
    · cases u
      · exact (hc.1 i l hil).1
      · exact (hc.1 i l hil).2.1
  have table (C : AddressedSource D H) (hc : CanonicalAppendGeometry C) (u w : Fin k ⊕ Bool) :
      roundedAppendMeet (C.oldPair i l hil) M j u w =
        M.round j (addressMeet H.skeleton (oldTerminal H (owner u)) (oldTerminal H (owner w))) := by
    let E := C.oldPair i l hil
    change M.round j (meetLevel E.after.original.level (E.after.original.labels (appendLabel E u))
      (E.after.original.labels (appendLabel E w))) = _
    rw [nativeMeet_eq_vertexMeet, role_eq C hc u, role_eq C hc w]
    exact congrArg (M.round j) (vertexMeet_old_pair E (owner u) (owner w))
  apply clockGraft_eq_of_meets D _ _ R color P M j hR
  · intro u w
    rw [role_eq A hA u, role_eq A hA w, role_eq B hB u, role_eq B hB w]
    exact (A.oldPair i l hil).keep.spin_injective.eq_iff.trans
      (B.oldPair i l hil).keep.spin_injective.eq_iff.symm
  · intro u w
    exact (table A hA u w).trans (table B hB u w).symm

private theorem clockIndependentValue_eqV5 {k : ℕ} {H : HistoryTree k}
    (D : Trial) (A : AddressedSource D H) (hA : CanonicalAppendGeometry A)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    pairWeight (A.independent w).original 0 1 (extendedMean D ∘ M.round j) *
      rowTestValue D R (M.tree (A.independent w).original j)
        (rawIndependentTest D (A.independent w) (pairSpins D color)).test =
    let q := M.round j (freeQuantile D w)
    extendedMean D q * rowTestValue D R (independentPairTreeV4 q)
      (fun σ => pairSpins D color 0 (σ 0) (σ 1)) := by
  let J := A.independent w
  obtain ⟨z,_,hc,_⟩ := hA.2.2.2.2.2 w hw
  have hp : meetLevel J.original.level (J.original.labels 0) (J.original.labels 1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans hc
  have hp' : meetLevel (M.tree J.original j).level ((M.tree J.original j).labels 0)
      ((M.tree J.original j).labels 1) = M.round j (freeQuantile D w) := congrArg (M.round j) hp
  change extendedMean D (M.round j (meetLevel J.original.level (J.original.labels 0) (J.original.labels 1))) *
    rowTestValue D R (M.tree J.original j) (fun σ => pairSpins D color 0 (σ 0) (σ 1)) = _
  rw [hp]
  exact congrArg (extendedMean D (M.round j (freeQuantile D w)) * ·)
    (rowTestValue_eq_of_labelled_meetsV4 D R hr _ _ _ (meets_two hp'))

theorem roundedClockScore_invariantV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    (X : RawTreeTest D) (hk : 0 < X.arity) (A B : AddressedSource D X.history)
    (hA : CanonicalAppendGeometry A) (hB : CanonicalAppendGeometry B) (j : ℕ) (x : ℝ) :
    roundedClockScoreV5 ζ color X A j x = roundedClockScoreV5 ζ color X B j x := by
  let H := X.history
  let T := H.skeleton
  let M := sourceMesh H.original
  let R := M.row (clock.row D ζ color x) j
  let p := fun q : Level => Paper.parisiCDF (D.profile.val.map (M.round j)) (M.round j q)
  let F := clockSlots X A color (extendedMean D ∘ M.round j) (roundedValue (clock.row D ζ color x) M j)
  let G := clockSlots X B color (extendedMean D ∘ M.round j) (roundedValue (clock.row D ζ color x) M j)
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  have hr := rounded_admissible _ (clock.admissible D K tag domain ζ color x) M j
  have hlegal : ∀ᵐ b ∂ω, legalChoice D T b := (addressRankMeasureLaw D _ _ T hk).2.1
  have hrank : ∀ᵐ w ∂ν, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  have old (i l : Fin X.arity) : F.oldPair i l = G.oldPair i l := by
    by_cases h : i ≠ l
    · simp only [F,G,clockSlots,dite_eq_left h]
      change clockGraft D (A.oldPair i l h) R color X.test M j =
        clockGraft D (B.oldPair i l h) R color X.test M j
      exact roundedClockOldPair_invariant D A B hA hB i l h R color X.test M j hr
    · simp only [F,G,clockSlots,dite_eq_right h]
  have fresh (i : Fin X.arity) : (∫ b, F.oldFresh i b ∂ω) = ∫ b, G.oldFresh i b ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    exact roundedClockOldFreshGraft_eq D A B hA hB i b hb R color X.test M j hr
  have separate : (∫ a, ∫ b, F.separate a b ∂ω ∂ω) = ∫ a, ∫ b, G.separate a b ∂ω ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlegal] with a ha
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    exact roundedClockSeparateGraft_eq D A B hA hB a b ha hb R color X.test M j hr
  have same : (∫ a, p (choiceAddress D T a).2 * F.same a ∂ω) =
      ∫ a, p (choiceAddress D T a).2 * G.same a ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlegal] with a ha
    exact congrArg (p (choiceAddress D T a).2 * ·)
      (roundedClockSameGraft_eq D A B hA hB a ha R color X.test M j hr)
  have branch : (∫ a, ∫ w in {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)},
      F.branch a w ∂ν ∂ω) = ∫ a, ∫ w in {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)},
        G.branch a w ∂ν ∂ω := by
    apply integral_congr_ae
    filter_upwards [hlegal] with a ha
    let s := {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)}
    have hs : MeasurableSet s := measurableSet_lt measurable_const ((M.measurable j).comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))
    change (∫ w in s, F.branch a w ∂ν) = ∫ w in s, G.branch a w ∂ν
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hrank, ae_restrict_mem hs] with w hw hws
    change M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w) at hws
    have hl : (choiceAddress D T a).2 < freeQuantile D w :=
      lt_of_not_ge fun h => hws.not_ge (M.monotone j h)
    exact roundedClockFutureGraft_eq D A B hA hB a w ha hw hl R color X.test M j hr
  have independent : (∫ w, F.independent w ∂ν) = ∫ w, G.independent w ∂ν := by
    apply integral_congr_ae
    filter_upwards [hrank] with w hw
    change roundedValue (clock.row D ζ color x) M j X * _ = roundedValue (clock.row D ζ color x) M j X * _
    exact congrArg (roundedValue (clock.row D ζ color x) M j X * ·)
      ((clockIndependentValue_eqV5 D A hA R hr color M j hw).trans
        (clockIndependentValue_eqV5 D B hB R hr color M j hw).symm)
  change -(incidentVariance D / 2) * clockRankEvaluation D T p (M.round j) F =
    -(incidentVariance D / 2) * clockRankEvaluation D T p (M.round j) G
  apply congrArg (-(incidentVariance D / 2) * ·)
  change (∑ i, ∑ l, if i = l then 0 else F.oldPair i l) -
      2 * (∑ i, ∫ b, F.oldFresh i b ∂ω) + (∫ a, ∫ b, F.separate a b ∂ω ∂ω) +
      (∫ a, p (choiceAddress D T a).2 * F.same a ∂ω) +
      (∫ a, ∫ w in {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)},
        F.branch a w ∂ν ∂ω) + D.s * (∫ w, F.independent w ∂ν) =
    (∑ i, ∑ l, if i = l then 0 else G.oldPair i l) -
      2 * (∑ i, ∫ b, G.oldFresh i b ∂ω) + (∫ a, ∫ b, G.separate a b ∂ω ∂ω) +
      (∫ a, p (choiceAddress D T a).2 * G.same a ∂ω) +
      (∫ a, ∫ w in {w | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D w)},
        G.branch a w ∂ν ∂ω) + D.s * (∫ w, G.independent w ∂ν)
  simp only [old,fresh,separate,same,branch,independent]

theorem clockRoundedSlopeRemainder_of_oneSourceV5
    (select : ∀ (D : Trial) (k : ℕ) (H : HistoryTree k), AddressedSource D H)
    (geometry : ∀ D k H, 0 < k → CanonicalAppendGeometry (select D k H))
    (h : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
      incidentVariance D ≠ 0 → ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D),
      0 < X.arity → ∀ x ∈ Icc (0:ℝ) 1,
      Tendsto (fun j => profileSlope (clock.profile D ζ color X) j x -
        roundedClockScoreV5 ζ color X (select D X.arity X.history) j x) atTop (𝓝 0)) :
    ClockRoundedSlopeRemainderV5 := by
  intro D K tag domain hz ζ color X hk A hA x hx
  apply (h D K tag domain hz ζ color X hk x hx).congr
  intro j
  rw [roundedClockScore_invariantV5 D K tag domain ζ color X hk (select D X.arity X.history) A
    (geometry D X.arity X.history hk) hA j x]

end SKUpper.Marked.ClockRetained
