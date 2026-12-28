module
public import SKUpper.Route.Marked.NativeFiveObservations
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.Marked.GenealogyRanks
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.SourceConstruction MeasureTheory Set
open scoped BigOperators
open private roundedGraftTestValue from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks

namespace SKUpper.Route.MarkedHeat

@[expose] public def nativeFiveSum (E : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource E H) (payoff : AddressedAppend H → ℝ) : ℝ :=
  let μ := addressRankMeasure E H.skeleton
  (∑ i : Fin k, ∑ l : Fin k, if h : i ≠ l then payoff (A.oldPair i l h) else 0) -
    2 * (∑ i, ∫ a, payoff (A.oldFresh i a) ∂μ) +
    (∫ z, payoff (A.separate z.1 z.2) ∂μ.prod μ) +
    (∫ a, cdf E (choiceAddress E H.skeleton a).2 * payoff (A.same a) ∂μ) +
    (∫ z, if (choiceAddress E H.skeleton z.1).2 < freeQuantile E z.2
        then payoff (A.branch z.1 z.2) else 0 ∂μ.prod (freeRanks E.s))

@[expose] public def defectObservation (D : Trial) {k : ℕ} (P : SourceTest D k) (color : Fin 2)
    (q : Level) (y : (Fin k ⊕ Bool) → SourceSpin D) : ℝ :=
  P (y ∘ Sum.inl) * sourcePairTest D color (sourceDefect D) q (y (.inr false)) (y (.inr true))

public theorem roundedWithinEvaluation_eq_nativeFive (D : Trial) {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (j : ℕ) (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (A : AddressedSource D H) (ga : CanonicalAppendGeometry A)
    (B : AddressedSource (roundedTrialV5 D (sourceMesh H.original) j) H) (gb : CanonicalAppendGeometry B)
    (hr : AdmissibleRow ((sourceMesh H.original).row (twoProbeRow D η) j)) :
    let M := sourceMesh H.original
    let R := M.row (twoProbeRow D η) j
    roundedWithinEvaluation D A η color P M j =
      nativeFiveSum (roundedTrialV5 D M j) B (fun C =>
        graftMeetObservation D R C C.after.original (defectObservation D P color)) := by
  classical
  let M := sourceMesh H.original
  let R := M.row (twoProbeRow D η) j
  let E := roundedTrialV5 D M j
  let μ := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let pay := fun C : AddressedAppend H => graftMeetObservation D R C C.after.original (defectObservation D P color)
  let meshPay := fun C : AddressedAppend H => roundedGraftTestValue D C η color P M j
  let F := roundedWithinTerms D A η color P M j
  let _ : IsFiniteMeasure μ := finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := SKUpper.Marked.freeRanks_finite D
  have h := fiveNativeObservations D H j R hr A ga B gb (defectObservation D P color)
  change (∀ i l (ne : i ≠ l), meshPay (A.oldPair i l ne) = pay (B.oldPair i l ne)) ∧
    (∀ i a, legalChoice D H.skeleton a → meshPay (A.oldFresh i a) = pay (B.oldFresh i a)) ∧
    (∀ a b, legalChoice D H.skeleton a → legalChoice D H.skeleton b →
      meshPay (A.separate a b) = pay (B.separate a b)) ∧
    (∀ a, legalChoice D H.skeleton a → meshPay (A.same a) = pay (B.same a)) ∧
    (∀ a w, legalChoice D H.skeleton a → w ∈ Ioo 0 (1-D.s) →
      M.round j (choiceAddress D H.skeleton a).2 < M.round j (freeQuantile D w) →
        meshPay (A.branch a w) = pay (B.branch a w)) at h
  let legal := {a | legalChoice D H.skeleton a}
  let ranks := Ioo 0 (1-D.s)
  have hl : MeasurableSet legal := measurable_legalChoice D H.skeleton
  have hw : MeasurableSet ranks := measurableSet_Ioo
  have la : ∀ᵐ a ∂μ, a ∈ legal := (addressRankMeasureLaw D _ _ H.skeleton hk).2.1
  have wa : ∀ᵐ w ∂ν, w ∈ ranks := ae_restrict_mem hw
  have aa : ∀ᵐ p ∂μ.prod μ, p ∈ legal ×ˢ legal := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hl.prod hl)).mpr
    filter_upwards [la] with a ha
    filter_upwards [la] with b hb
    exact ⟨ha,hb⟩
  have aw : ∀ᵐ p ∂μ.prod ν, p ∈ legal ×ˢ ranks := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hl.prod hw)).mpr
    filter_upwards [la] with a ha
    filter_upwards [wa] with w hw
    exact ⟨ha,hw⟩
  have old (i l : Fin k) : (if i=l then 0 else F.oldPair i l) =
      (if ne : i ≠ l then pay (B.oldPair i l ne) else 0) := by
    by_cases ne : i ≠ l
    · simpa only [F,roundedWithinTerms,ite_eq_right ne,dite_eq_left ne,meshPay] using h.1 i l ne
    · simp [not_not.mp ne]
  have fresh (i : Fin k) : (∫ a, F.oldFresh i a ∂μ) = ∫ a, pay (B.oldFresh i a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [la] with a ha
    exact h.2.1 i a ha
  have sep : (∫ p, F.separate p.1 p.2 ∂μ.prod μ) = ∫ p, pay (B.separate p.1 p.2) ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [aa] with p hp
    exact h.2.2.1 _ _ hp.1 hp.2
  have same : (∫ a, F.same a ∂μ) = ∫ a, cdf E (choiceAddress E H.skeleton a).2 * pay (B.same a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [la] with a ha
    change cdf E (retainedAddress H j (choiceAddress D H.skeleton a)).2 * meshPay (A.same a) = _
    rw [addressChoice_retained D H j a ha,h.2.2.2.1 a ha]
  have future : (∫ p, F.branch p.1 p.2 ∂μ.prod ν) =
      ∫ p, if (choiceAddress E H.skeleton p.1).2 < freeQuantile E p.2
        then pay (B.branch p.1 p.2) else 0 ∂μ.prod ν := by
    apply integral_congr_ae
    filter_upwards [aw] with p hp
    have ha := addressChoice_retained D H j p.1 hp.1
    have hq := freeQuantile_retained_original D H j p.2 ⟨hp.2.1,hp.2.2.le⟩
    change (if (retainedAddress H j (choiceAddress D H.skeleton p.1)).2 < M.round j (freeQuantile D p.2)
      then meshPay (A.branch p.1 p.2) else 0) = _
    change _ = if (choiceAddress (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton p.1).2 <
      freeQuantile (roundedTrialV5 D (sourceMesh H.original) j) p.2 then _ else 0
    rw [← ha,hq]
    split_ifs with act
    · exact h.2.2.2.2 _ _ hp.1 hp.2 act
    · rfl
  change roundedWithinEvaluation D A η color P M j = nativeFiveSum E B pay
  unfold nativeFiveSum
  rw [show addressRankMeasure E H.skeleton = μ from retained_addressRankMeasure_eq D H j]
  change (∑ i, ∑ l, if i=l then 0 else F.oldPair i l) -
    2 * (∑ i, ∫ a, F.oldFresh i a ∂μ) + (∫ p, F.separate p.1 p.2 ∂μ.prod μ) +
    (∫ a, F.same a ∂μ) + (∫ p, F.branch p.1 p.2 ∂μ.prod ν) = _
  simp_rw [old,fresh,sep,same,future]
  rfl

end SKUpper.Route.MarkedHeat
