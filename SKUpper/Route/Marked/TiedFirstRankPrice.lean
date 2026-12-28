module
public import SKUpper.Route.Marked.TiedFirstRankMoments
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route

open TaggedEarlierV3 TaggedLaterV3 TiedFirstRank

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace TiedFirstRank

variable {D : Trial} {p : Level}

theorem oldFresh_integral (g : VarianceClockGeometry D) (hp : p ∈ physicalInterior)
    (A : protectedAppendsChoice D p p) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (x : ℝ) (i : Fin 4) :
    (∫ a, read A x (.oldFresh i a) ∂addressRankMeasure D A.val.base.skeleton) =
      (3 * cdf D p) * oneTagRow (rawJet D p x) i (oldJet (rawJet D p x) i) +
      ∑ j, if i = j then 0 else
        pairRow (rawJet D p x) i j (oldJet (rawJet D p x) i) (averageRankJet D p x j) := by
  let raw := rawJet D p x
  let old := oldJet raw i
  have hread (j : Fin 4) :
      (fun w => read A x (.oldFresh i (rankChoice A j w))) =ᵐ[tailRanks D p]
        (fun w => if i = j then 0 else pairRow raw i j old (rankJet D p x j w)) :=
    (ae_strictTail D p).mono fun w hw => read_oldFresh_rank A hp x i j hw
  have hpos (j : Fin 4) : Integrable (fun w => read A x (.oldFresh i (rankChoice A j w)))
      (tailRanks D p) := by
    refine Integrable.congr ?_ (hread j).symm
    by_cases e : i = j
    · simp [e]
    · simpa only [e,ite_false] using pairRow_right_integrable g p x e old
  rw [integral_eq_cone_of_off_cone A _ (fun a ha hn => by
    exact ite_eq_right fun h => hn (gate_oldFresh_in_cone A hp i a ha h))]
  rw [integral_cone hp A hatom _ hpos,read_oldFresh_tag A hp]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_congr_ae (hread j)]
  by_cases e : i = j
  · simp [e]
  · simp only [e,ite_false]
    exact integral_pairRow_right g p x e old

theorem same_integral (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) (x : ℝ) :
    (∫ a, cdf D (choiceAddress D A.val.base.skeleton a).2 * read A x (.same a)
      ∂addressRankMeasure D A.val.base.skeleton) =
      cdf D p * (3 * cdf D p) * twoTagRow (rawJet D p x) := by
  let F (a : AddressChoice A.val.base.vertices) :=
    cdf D (choiceAddress D A.val.base.skeleton a).2 * read A x (.same a)
  have hzero (i : Fin 4) : (fun w => F (rankChoice A i w)) =ᵐ[tailRanks D p] (fun _ => 0) :=
    (ae_strictTail D p).mono fun w hw => by simp [F,read,gate_same_rank A i hw]
  change (∫ a, F a ∂addressRankMeasure D A.val.base.skeleton) = _
  rw [integral_eq_cone_of_off_cone A F (fun a _ hn => by
    simp [F,read,show ¬taggedTiedFirstBeforeGate A (.same a) from
      fun h => hn (gate_same_in_cone A hp a h)])]
  rw [integral_cone hp A hatom F (fun i =>
    (integrable_zero _ _ _).congr (hzero i).symm)]
  have hiz (i : Fin 4) : (∫ w, F (rankChoice A i w) ∂tailRanks D p) = 0 :=
    integral_eq_zero_of_ae (hzero i)
  simp only [hiz,Finset.sum_const_zero,add_zero,F,tag_address A hp,read_same_tag A hp]
  ring

theorem separate_integral (g : VarianceClockGeometry D) (hp : p ∈ physicalInterior)
    (A : protectedAppendsChoice D p p) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (x : ℝ) :
    (∫ a, ∫ b, read A x (.separate a b) ∂addressRankMeasure D A.val.base.skeleton
      ∂addressRankMeasure D A.val.base.skeleton) =
      (3 * cdf D p)^2 * twoTagRow (rawJet D p x) +
      2 * (3 * cdf D p) * (∑ i, oneTagRow (rawJet D p x) i (averageRankJet D p x i)) +
      ∑ i, ∑ j, if i = j then 0 else
        pairRow (rawJet D p x) i j (averageRankJet D p x i) (averageRankJet D p x j) := by
  let raw := rawJet D p x
  let m := 3 * cdf D p
  let J := rankJet D p x
  let avg := averageRankJet D p x
  let ν := tailRanks D p
  let F (a b : AddressChoice A.val.base.vertices) := read A x (.separate a b)
  let I (a : AddressChoice A.val.base.vertices) := ∫ b, F a b ∂coneRanks A
  change (∫ a, ∫ b, F a b ∂addressRankMeasure D A.val.base.skeleton
    ∂addressRankMeasure D A.val.base.skeleton) = _
  rw [integral_integral_eq_cone_of_off_cone A F
    (fun a b hn => ite_eq_right fun h => hn h.2.1)
    (fun a b hn => ite_eq_right fun h => hn h.2.2)]
  change (∫ a, I a ∂coneRanks A) = _
  have htag (j : Fin 4) :
      (fun w => F (tagChoice A) (rankChoice A j w)) =ᵐ[ν]
        (fun w => oneTagRow raw j (J j w)) :=
    (ae_strictTail D p).mono fun w hw => read_separate_tag_rank A hp x j hw
  have htagI : I (tagChoice A) = m * twoTagRow raw + ∑ j, oneTagRow raw j (avg j) := by
    unfold I
    rw [integral_cone hp A hatom _ (fun j => (oneTag_integrable g p x j).congr (htag j).symm)]
    change m * F (tagChoice A) (tagChoice A) + (∑ j, ∫ w, F (tagChoice A) (rankChoice A j w) ∂ν) = _
    rw [show F (tagChoice A) (tagChoice A) = twoTagRow raw from read_separate_tag_tag A hp x]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (integral_congr_ae (htag j)).trans (integral_oneTag g p x j)
  let L (i j : Fin 4) (v : ℝ × ℝ) :=
    if i = j then 0 else pairRow raw i j v (avg j)
  have hrankI (i : Fin 4) (w : ℝ) (hw : p < freeQuantile D w) :
      I (rankChoice A i w) = m * oneTagRow raw i (J i w) + ∑ j, L i j (J i w) := by
    have hread (j : Fin 4) :
        (fun z => F (rankChoice A i w) (rankChoice A j z)) =ᵐ[ν]
          (fun z => if i = j then 0 else pairRow raw i j (J i w) (J j z)) :=
      (ae_strictTail D p).mono fun z hz => read_separate_rank_rank A hp x i j hw hz
    have hI (j : Fin 4) : Integrable (fun z => F (rankChoice A i w) (rankChoice A j z)) ν := by
      refine Integrable.congr ?_ (hread j).symm
      by_cases e : i = j
      · simp [e]
      · simpa only [e,ite_false] using pairRow_right_integrable g p x e (J i w)
    unfold I
    rw [integral_cone hp A hatom _ hI]
    change m * F (rankChoice A i w) (tagChoice A) + (∑ j, ∫ z, F (rankChoice A i w) (rankChoice A j z) ∂ν) = _
    rw [show F (rankChoice A i w) (tagChoice A) = oneTagRow raw i (J i w)
      from read_separate_rank_tag A hp x i hw]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_congr_ae (hread j)]
    by_cases e : i = j
    · simp [L,e]
    · simp only [L,e,ite_false]
      exact integral_pairRow_right g p x e (J i w)
  have hL (i j : Fin 4) : Integrable (fun w => L i j (J i w)) ν := by
    by_cases e : i = j
    · simp [L,e]
    · simpa only [L,e,ite_false] using pairRow_left_integrable g p x i j (avg j)
  have hLA (i : Fin 4) : Integrable (fun w => ∑ j, L i j (J i w)) ν :=
    integrable_finsetSum _ fun j _ => hL i j
  have hRI (i : Fin 4) : Integrable (fun w => I (rankChoice A i w)) ν :=
    (((oneTag_integrable g p x i).const_mul m).add (hLA i)).congr
      ((ae_strictTail D p).mono fun w hw => (hrankI i w hw).symm)
  have hLI (i j : Fin 4) : (∫ w, L i j (J i w) ∂ν) = L i j (avg i) := by
    by_cases e : i = j
    · simp [L,e]
    · simp only [L,e,ite_false]
      exact integral_pairRow_left g p x i j (avg j)
  have hSum (i : Fin 4) :
      (∫ w, I (rankChoice A i w) ∂ν) =
        m * oneTagRow raw i (avg i) + ∑ j, L i j (avg i) := by
    have hOne : (∫ w, oneTagRow raw i (J i w) ∂ν) = oneTagRow raw i (avg i) :=
      integral_oneTag g p x i
    rw [integral_congr_ae ((ae_strictTail D p).mono fun w hw => hrankI i w hw),
      integral_add ((oneTag_integrable g p x i).const_mul m) (hLA i), integral_const_mul,
      hOne, integral_finsetSum Finset.univ (fun j _ => hL i j)]
    simp only [hLI]
  rw [integral_cone hp A hatom I hRI,htagI]
  change m * _ + (∑ i, ∫ w, I (rankChoice A i w) ∂ν) = _
  simp only [hSum,Finset.sum_add_distrib,← Finset.mul_sum]
  change m * (m * twoTagRow raw + _) + (m * _ + ∑ i, ∑ j, L i j (avg i)) =
    m^2 * twoTagRow raw + 2*m * _ + ∑ i, ∑ j, L i j (avg i)
  ring

end TiedFirstRank

theorem tiedFour_firstSignedChildJets_eq_fourChildTrace
    (flow : PhysicalColumnScalarFlowProductStatement) {D : Trial} (hN : 2 ≤ D.N)
    (g : VarianceClockGeometry D) {p : Level} (hp : p ∈ physicalInterior)
    (A : protectedAppendsChoice D p p) (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p)
    (x : ℝ) :
    oldAndCurrentIntegral (D := D) A.val.base (fun u =>
      if taggedTiedFirstBeforeGate A u then childPairCoefficient (tiedFourFirstChildJets A u x)
      else 0) = fourChildTrace D p x := by
  change oldAndCurrentIntegral (D := D) A.val.base (read A x) = _
  let raw := rawJet D p x
  let old := oldJet raw
  let avg := averageRankJet D p x
  let tested := childJetAt (testedChildOnRanks D p) x
  let introJet := childJetAt (unusedChildOnRanks D p) x
  have hold (i j : Fin 4) :
      (if h : i ≠ j then read A x (.oldPair i j h) else 0) =
        if i = j then 0 else pairRow raw i j (old i) (old j) := by
    by_cases h : i = j
    · simp [h]
    · simp only [h,dite_eq_left h,ite_false,read_oldPair]
      rfl
  rw [← firstRowsOnRanks_eq D p]
  unfold oldAndCurrentIntegral
  dsimp only
  simp only [hold,oldFresh_integral g hp A hatom,separate_integral g hp A hatom,
    same_integral hp A hatom, Finset.sum_add_distrib,← Finset.mul_sum]
  exact firstRows_eq_signed (cdf D p) raw tested introJet old avg
    (centered_rankJet flow hN g p x)

end SKUpper.Route
