module
public import SKUpper.Route.TaggedTiedFourStar
public import SKUpper.Statements.III.CompensatedSourceParts
import QuantitativeFollowup.ParisiFreeQuantile

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper.Route

open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem outgoingCount_eq_one_at_terminal {v k : ℕ} (T : MarkedSkeleton v k)
    (hinj : Function.Injective T.terminal) (q : Fin (v+1)) (hq : T.level q = 1) :
    outgoingCount T q = 1 := by
  obtain ⟨i,hi⟩ := T.occupied q hq
  have hchildren :
      (Finset.univ.filter fun j : Fin (v+1) => j ≠ 0 ∧ T.parent j = q) = ∅ := by
    apply Finset.filter_false_of_mem
    intro j _ hj
    have hjl := (T.parentEarlier j hj.1).2
    rw [hj.2,hq] at hjl
    exact hjl.not_ge (T.level j).property.2
  have hlabels : (Finset.univ.filter fun j : Fin k => T.terminal j = q) = {i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => hinj (h.trans hi.symm),fun h => (congrArg T.terminal h).trans hi⟩
  unfold outgoingCount
  rw [hchildren,hlabels]
  rfl

theorem tiedFourFirst_original_ae_belowTerminal {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level)) :
    let T := A.val.base.skeleton
    ∀ᵐ b ∂addressRankMeasure D T, (choiceAddress D T b).2 < (1 : Level) := by
  intro T
  have hinj : Function.Injective T.terminal := (protectedTie_fourOriginalStar hp A).distinct
  let Y := AddressChoice A.val.base.vertices
  have hBelow : MeasurableSet {b : Y | (choiceAddress D T b).2 < (1 : Level)} :=
    (measurable_choiceAddress D T).snd measurableSet_Iio
  rw [addressRankMeasure,ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · by_cases hi : T.level i = 1
    · rw [outgoingCount_eq_one_at_terminal T hinj i hi]
      simp
    · apply Measure.ae_smul_measure
      apply (ae_dirac_iff hBelow).2
      change T.level i < (1 : Level)
      exact lt_of_le_of_ne (T.level i).property.2 hi
  · have he : Measurable (fun w : ℝ => (Sum.inr (i,w) : Y)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    apply (ae_map_iff he.aemeasurable hBelow).2
    exact (ae_restrict_of_ae atom).mono fun w hw => by
      change freeQuantile D w < (1 : Level)
      exact lt_of_le_of_ne (freeQuantile D w).property.2 hw

def tiedFourFirstNonterminal {D : Trial} {p : Level} (A : protectedAppendsChoice D p p) :
    A.val.FirstChoice → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ b | .same b => (choiceAddress D A.val.base.skeleton b).2 < (1 : Level)
  | .separate b c =>
      (choiceAddress D A.val.base.skeleton b).2 < (1 : Level) ∧
        (choiceAddress D A.val.base.skeleton c).2 < (1 : Level)
  | .branch _ _ => False

theorem tiedFourFirst_oldAndCurrentIntegral_congr {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level))
    {F G : A.val.FirstChoice → ℝ}
    (h : ∀ u, currentMoveLegal (D := D) A.val.base u → tiedFourFirstNonterminal A u → F u = G u) :
    oldAndCurrentIntegral (D := D) A.val.base F = oldAndCurrentIntegral (D := D) A.val.base G := by
  let T := A.val.base.skeleton
  let ν := addressRankMeasure D T
  have legal : ∀ᵐ b ∂ν, legalChoice D T b :=
    (addressRankMeasureLaw D A.val.base.vertices 4 T (by decide)).2.1
  have paid := legal.and (tiedFourFirst_original_ae_belowTerminal A hp atom)
  have pair :
      (∑ i, ∑ j, if hij : i ≠ j then F (.oldPair i j hij) else 0) =
      ∑ i, ∑ j, if hij : i ≠ j then G (.oldPair i j hij) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · simp only [dite_eq_left hij, h (.oldPair i j hij) trivial trivial]
    · simp only [dite_eq_right hij]
  have fresh (i : Fin 4) :
      (∫ b, F (.oldFresh i b) ∂ν) = ∫ b, G (.oldFresh i b) ∂ν :=
    integral_congr_ae (paid.mono fun b hb => h (.oldFresh i b) hb.1 hb.2)
  have separate :
      (∫ b, ∫ c, F (.separate b c) ∂ν ∂ν) = ∫ b, ∫ c, G (.separate b c) ∂ν ∂ν :=
    integral_congr_ae (paid.mono fun b hb =>
      integral_congr_ae (paid.mono fun c hc => h (.separate b c) ⟨hb.1,hc.1⟩ ⟨hb.2,hc.2⟩))
  have same :
      (∫ b, cdf D (choiceAddress D A.val.base.skeleton b).2 * F (.same b) ∂ν) =
      ∫ b, cdf D (choiceAddress D A.val.base.skeleton b).2 * G (.same b) ∂ν :=
    integral_congr_ae (paid.mono fun b hb => congrArg (_ * ·) (h (.same b) hb.1 hb.2))
  simp only [oldAndCurrentIntegral,show addressRankMeasure D A.val.base.skeleton = ν from rfl,
    pair,fresh,separate,same]

theorem tiedFourFirst_oldAndCurrentIntegral_congr_of_source {D : Trial} {p : Level}
    (source : CompensatedSourceMarkedLimitWithAtomsStatement) (K : Constants D.β)
    (tag : TrialClass) (htag : tag ≠ .ordinary) (dom : SectionFive D K tag)
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p) {F G : A.val.FirstChoice → ℝ}
    (h : ∀ u, currentMoveLegal (D := D) A.val.base u → tiedFourFirstNonterminal A u → F u = G u) :
    oldAndCurrentIntegral (D := D) A.val.base F = oldAndCurrentIntegral (D := D) A.val.base G :=
  tiedFourFirst_oldAndCurrentIntegral_congr A hp
    ((source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1 1) h

theorem tiedFourFirst_restrictedScalarJointMoment_congr {D : Trial} {p : Level}
    (source : CompensatedSourceMarkedLimitWithAtomsStatement) (K : Constants D.β)
    (tag : TrialClass) (htag : tag ≠ .ordinary) (dom : SectionFive D K tag)
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p) (i j : Fin 4)
    {G : A.val.FirstChoice → ℝ}
    (h : ∀ u, currentMoveLegal (D := D) A.val.base u → tiedFourFirstNonterminal A u →
      let U := u.apply A.val.first
      (if atOriginalTag U.after (U.first,U.second) p then
        restrictedSecondMoment A.val i j p u else 0) = G u) :
    restrictedScalarJointMoment D A.val i j p p = oldAndCurrentIntegral (D := D) A.val.base G := by
  have atom := (source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1
  rw [restrictedMoment_firstTag A.val i j p p atom]
  exact tiedFourFirst_oldAndCurrentIntegral_congr A hp (atom 1) h

end SKUpper.Route
