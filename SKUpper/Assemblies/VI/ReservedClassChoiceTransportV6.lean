module
public import SKUpper.Assemblies.VI.ReservedClassReadoutV5
public import SKUpper.Assemblies.VI.ReservedClassTermTransportV6
public import SKUpper.Assemblies.VI.ReservedRankedSourceTransportV6
public import SKUpper.Statements.II.VarianceMapTransport
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

namespace ReservedWithinMoveAEV6

variable {D : Trial} {k : ℕ} {H : HistoryTree k}
  {P Q : WithinMove H.vertices k → Prop}

theorem mono (h : ReservedWithinMoveAEV6 D H P) (f : ∀ u, P u → Q u) : ReservedWithinMoveAEV6 D H Q :=
  ⟨fun i j ne => f _ (h.oldPair i j ne), fun i => (h.oldFresh i).mono fun _ => f _,
    h.separate.mono fun _ ha => ha.mono fun _ => f _,
    h.same.mono fun _ ha hp => f _ (ha hp), h.branch.mono fun _ ha => ha.mono fun _ => f _⟩

theorem of_and {R : WithinMove H.vertices k → Prop} (h : ReservedWithinMoveAEV6 D H P)
    (h' : ReservedWithinMoveAEV6 D H Q) (f : ∀ u, P u → Q u → R u) :
    ReservedWithinMoveAEV6 D H R := by
  constructor
  · intro i j ne
    exact f _ (h.oldPair i j ne) (h'.oldPair i j ne)
  · intro i
    filter_upwards [h.oldFresh i, h'.oldFresh i] with a ha hb
    exact f _ ha hb
  · filter_upwards [h.separate, h'.separate] with a ha hb
    filter_upwards [ha, hb] with b hf hg
    exact f _ hf hg
  · filter_upwards [h.same, h'.same] with a ha hb
    exact fun hn => f _ (ha hn) (hb hn)
  · filter_upwards [h.branch, h'.branch] with a ha hb
    filter_upwards [ha, hb] with w hf hg
    exact f _ hf hg

theorem integral_congr {F G : WithinMove H.vertices k → ℝ}
    (h : ReservedWithinMoveAEV6 D H (fun u => F u = G u)) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  let μ := addressRankMeasure D H.skeleton
  have oldPair (i j : Fin k) :
      (if ne : i ≠ j then F (.oldPair i j ne) else 0) =
        if ne : i ≠ j then G (.oldPair i j ne) else 0 := by
    by_cases ne : i ≠ j
    · simp only [dite_eq_left ne, h.oldPair i j ne]
    · simp only [dite_eq_right ne]
  have oldFresh (i : Fin k) :
      (∫ a, F (.oldFresh i a) ∂μ) = ∫ a, G (.oldFresh i a) ∂μ :=
    integral_congr_ae (h.oldFresh i)
  have separate :
      (∫ a, (∫ b, F (.separate a b) ∂μ) ∂μ) = ∫ a, (∫ b, G (.separate a b) ∂μ) ∂μ :=
    integral_congr_ae (h.separate.mono fun _ ha => integral_congr_ae ha)
  have same :
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂μ) =
        ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h.same] with a ha
    by_cases nz : cdf D (choiceAddress D H.skeleton a).2 ≠ 0
    · rw [ha nz]
    · simp [not_ne_iff.mp nz]
  have branch :
      (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}, F (.branch a w)
          ∂freeRanks D.s) ∂μ) =
        ∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}, G (.branch a w)
          ∂freeRanks D.s) ∂μ :=
    integral_congr_ae (h.branch.mono fun _ ha => integral_congr_ae ha)
  simp only [μ] at oldFresh separate same branch
  simp only [withinMoveIntegral, rankedSourceEvaluation, oldPair, oldFresh, separate, same, branch]

end ReservedWithinMoveAEV6

namespace ReservedMoveTransportV6

variable {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
  (M : ReservedMoveTransportV6 D H J)

theorem ae_pull {Q : WithinMove J.vertices l → Prop} (h : ReservedWithinMoveAEV6 D J Q) :
    ReservedWithinMoveAEV6 D H (fun u => Q (M.move u)) := by
  have pull {p : AddressChoice J.vertices → Prop} (hp : ∀ᵐ a ∂addressRankMeasure D J.skeleton, p a) :
      ∀ᵐ a ∂addressRankMeasure D H.skeleton, p (M.rank a) :=
    ae_of_ae_map M.measurableRank.aemeasurable (M.rankLaw.symm ▸ hp)
  constructor
  · intro i j ne
    exact h.oldPair (M.name i) (M.name j) (fun eq => ne (M.name.injective eq))
  · intro i
    exact pull (h.oldFresh (M.name i))
  · exact (pull h.separate).mono fun _ ha => pull ha
  · filter_upwards [pull h.same, M.levels] with a ha same
    exact fun hn => ha (by rwa [← same])
  · filter_upwards [pull h.branch, M.levels] with a ha same
    rw [same]
    exact ha

theorem within_eq (F : WithinMove J.vertices l → ℝ) (hF : RankedSourceReadoutBorelV6 (withinMoveReadoutV6 F)) :
    withinMoveIntegral (D := D) H (F ∘ M.move) = withinMoveIntegral (D := D) J F := by
  change rankedSourceEvaluation D H.skeleton (withinMoveReadoutV6 (F ∘ M.move)) = _
  have pulled :
      withinMoveReadoutV6 (F ∘ M.move) = (withinMoveReadoutV6 F).pullNamesV6 M.name M.rank := by
    have pairs (i j : Fin k) :
        (if h : i ≠ j then (F ∘ M.move) (.oldPair i j h) else 0) =
          if h : M.name i ≠ M.name j then F (.oldPair (M.name i) (M.name j) h) else 0 := by
      by_cases h : i = j
      · subst j
        simp
      · have hh : M.name i ≠ M.name j := fun eq => h (M.name.injective eq)
        simp only [dite_eq_left h, dite_eq_left hh, Function.comp_apply, move, WithinMove.mapNamesV6]
    have p := funext fun i => funext (pairs i)
    simp only [withinMoveReadoutV6, RankedSourceTests.pullNamesV6]
    rw [p]
    rfl
  rw [pulled]
  exact rankedSourceEvaluation_namedRankMap_eqV6 D H.skeleton J.skeleton M.name M.rank
    M.measurableRank M.rankLaw M.levels _ hF

theorem within_eq_ae (F : WithinMove H.vertices k → ℝ) (G B : WithinMove J.vertices l → ℝ)
    (hB : RankedSourceReadoutBorelV6 (withinMoveReadoutV6 B))
    (right : ReservedWithinMoveAEV6 D J (fun v => B v = G v))
    (left : ReservedWithinMoveAEV6 D H (fun u => F u = B (M.move u))) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) J G := by
  calc
    _ = withinMoveIntegral (D := D) H (B ∘ M.move) := left.integral_congr
    _ = withinMoveIntegral (D := D) J B := M.within_eq _ hB
    _ = _ := right.integral_congr

theorem within_eq_of_congr (F : WithinMove H.vertices k → ℝ) (G B : WithinMove J.vertices l → ℝ)
    (hB : RankedSourceReadoutBorelV6 (withinMoveReadoutV6 B))
    (right : ReservedWithinMoveAEV6 D J (fun v => B v = G v))
    (eq : ReservedWithinMoveAEV6 D H (fun u => F u = G (M.move u))) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) J G := by
  have left : ReservedWithinMoveAEV6 D H (fun u => F u = B (M.move u)) := by
    apply ReservedWithinMoveAEV6.of_and eq (M.ae_pull right)
    intro u h₁ h₂
    exact h₁.trans h₂.symm
  exact M.within_eq_ae F G B hB right left

end ReservedMoveTransportV6

theorem ReservedConnectedMoveTransportV6.value_eq {D : Trial} {strict : Bool} {c : Fin 13}
    {A B : ConnectedAppends D 4} (R : ReservedConnectedMoveTransportV6 D strict c A B) (q : Level)
    (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement)
    (borel : ReservedConnectedClassBorelV6 B q strict c) :
    componentClassValueWith D q A strict c = componentClassValueWith D q B strict c := by
  have inner : ReservedWithinMoveAEV6 D A.base
      (fun u => reservedClassOuterV6 A q strict c u = reservedClassOuterV6 B q strict c (R.first.move u)) := by
    apply ReservedWithinMoveAEV6.of_and R.second (R.first.ae_pull borel.inner)
    intro u transported sections
    obtain ⟨next, relation⟩ := transported
    obtain ⟨G, meas, eq⟩ := sections
    apply next.within_eq_of_congr _ _ G meas eq
    exact relation.mono fun v ⟨M⟩ => M.value_eq clock row matchLaw q
  obtain ⟨G, meas, eq⟩ := borel.outer
  rw [componentClassValueWith_eq_classTermsV6, componentClassValueWith_eq_classTermsV6]
  congr 1
  exact R.first.within_eq_of_congr _ _ G meas eq inner

theorem ReservedClassChoiceSpanV6.value_eq {D : Trial} {q : Level} {strict : Bool} {c : Fin 13}
    {A B : ConnectedAppends D 4} (span : ReservedClassChoiceSpanV6 q strict c A B)
    (clock : VarianceClockGeometry D) (row : AdmissibleRow (responseScalarRow D))
    (matchLaw : MatchLabelledAncestorLevelsStatement) :
    componentClassValueWith D q A strict c = componentClassValueWith D q B strict c :=
  (span.fromOld.value_eq q clock row matchLaw span.borel).trans
    (span.fromPaired.value_eq q clock row matchLaw span.borel).symm

theorem reservedClassReadoutChoiceAgreementV5_of_pointwise
    (sameMark : ∀ (D : Trial) (K : Constants D.β) i E precision X,
      ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
      ∀ B : ℝ, ReservedExteriorOn D i X B →
      ∀ (P : ReservedPairedAppendsV3 D reservedClassExteriorV5),
        ReservedClassRankChartsV5 D (orderedTest X) P →
        ∀ r : ReservedClassReadoutV5, ∀ᵐ z ∂orderedTest X, ∀ hz : z ∈ reservedClassExteriorV5,
          let p := if r.tied then z.2 else z.1
          ∀ h : Nonempty (protectedAppendsChoice D p z.2),
            componentClassValueWith D z.2 (Classical.choice h).val (!r.tied) r.classNumber =
              componentClassValueWith D z.2 (P.appends r.tied ⟨z,hz⟩) (!r.tied) r.classNumber) :
    ReservedClassReadoutChoiceAgreementV5Statement := by
  intro D K i E precision X test nonzero B exterior P charts r
  filter_upwards [ae_reservedClassExteriorV5 exterior,
    sameMark D K i E precision X test nonzero B exterior P charts r] with z hz h
  have available : Nonempty (protectedAppendsChoice D (if r.tied then z.2 else z.1) z.2) := by
    cases r
    · exact ⟨P.strict ⟨z,hz⟩⟩
    · exact ⟨P.strict ⟨z,hz⟩⟩
    · exact ⟨P.tied ⟨z,hz⟩⟩
  have sign : decide (z.2 < (if r.tied then z.2 else z.1)) = !r.tied := by
    cases r <;> simp [ReservedClassReadoutV5.tied, hz.2.1]
  change componentClassValue D (if r.tied then z.2 else z.1) z.2 r.classNumber = _
  rw [componentClassValue, dite_eq_left available, sign, reservedPairedClassReadoutV5, dite_eq_left hz]
  exact h hz available

theorem reservedClassReadoutChoiceAgreementV5_of_choiceSpan
    (spans : ReservedClassReadoutChoiceSpanV6Statement)
    (transport : VarianceMapTransportStatement)
    (matchLaw : MatchLabelledAncestorLevelsStatement) :
    ReservedClassReadoutChoiceAgreementV5Statement := by
  apply reservedClassReadoutChoiceAgreementV5_of_pointwise
  intro D K i E precision X test nonzero B exterior P charts r
  obtain ⟨clock, mass⟩ := trialClock_for_reservedTestV4 transport test
  have row := responseScalarRow_admissibleV4 D clock mass
  filter_upwards [spans D K i E precision X test nonzero B exterior P charts r] with z h
  intro hz
  dsimp only
  intro available
  exact (h hz available).elim fun span => span.value_eq clock row matchLaw

end SKUpper
