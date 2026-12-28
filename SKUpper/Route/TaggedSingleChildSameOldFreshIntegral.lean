module
public import SKUpper.Route.TaggedSingleChildSameOldFreshReadout
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.MatchedReuseRankSumV6
import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical Topology

namespace SKUpper.Route
open private scalarTransition_at_levels from SKUpper.Assemblies.III.TaggedLaterV3
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private addressRankMeasure_structural_singleton measurableSet_structural from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private addressRanks_ae from SKUpper.Assemblies.III.MatchedReuseRankSumV6
open private child_unique from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem physicalCutIndicator_ae {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ T.level q) :
    ∀ᵐ b ∂addressRankMeasure D T, choiceAddress D T b = (q,T.level q) ↔ b = .inl q := by
  have hm : MeasurableSet {w : ℝ | freeQuantile D w ≠ T.level q} :=
    (parisiFreeQuantile_measurable D.profile.val D.s) (measurableSet_singleton _).compl
  filter_upwards [addressRanks_ae T hm atom] with b hb
  cases b with
  | inl v =>
    refine ⟨fun h => congrArg Sum.inl (congrArg Prod.fst h), ?_⟩
    intro eq
    have hv : v = q := Sum.inl.inj eq
    subst v
    rfl
  | inr vw =>
    simp only [reduceCtorEq,iff_false]
    exact fun h => hb vw.2 (by simp [choiceRanks]) (congrArg Prod.snd h)

private theorem physicalCutIndicator_integral {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k) (q : Fin (v+1))
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ T.level q) (x : ℝ) :
    (∫ b, if choiceAddress D T b = (q,T.level q) then x else 0 ∂addressRankMeasure D T) =
      ((outgoingCount T q : ℝ) - 1) * cdf D (T.level q) * x := by
  have h : (fun b => if choiceAddress D T b = (q,T.level q) then x else 0) =ᵐ[addressRankMeasure D T]
      ({Sum.inl q} : Set (AddressChoice v)).indicator (fun _ => x) := by
    filter_upwards [physicalCutIndicator_ae T q atom] with b h
    simp only [h,indicator_apply,mem_singleton_iff]
  rw [integral_congr_ae h,integral_indicator (measurableSet_structural q),setIntegral_const,smul_eq_mul,
    addressRankMeasure_structural_singleton]

def singleSameStrictTail (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  1 - (deriv (scalarColumnGradient D (varianceMap D p)) x +
    cdf D p * (scalarColumnGradient D (varianceMap D p) x) ^ 2)

theorem singleSameSecondOldFresh_eq_transition_sum {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let ν := addressRankMeasure D T
    let a := varianceMap D p
    let m := scalarColumnGradient D a
    let S := singleSameStrictTail D p
    (∑ i, ∫ b, singleSameSecondPayoff A (.oldFresh i b) ∂ν) =
      scalarColumnTransition D 0 a (fun x =>
        12 * cdf D p * (m x) ^ 4 + 12 * (m x)^2 * S x) 0 := by
  intro u U T ν a m S
  let t := U.keep.vertex (singleTaggedVertex A)
  obtain ⟨own,hAnc⟩ := singleSameFirst_childRoster A hp
  let e₀ : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
  have hcard : U.arity = 4 := by simpa using (Fintype.card_congr e₀).symm
  have hp1 : p < (1 : Level) := hp.2
  have ht : T.level t = p := (singleSameFirst_contact A hp1).level
  have h4 : outgoingCount T t = 4 := by
    exact (structuralSame_degree A.val.first A.val.firstGeometry (singleTaggedVertex A)
      ((singleTaggedVertex_level A).trans_lt hp1)).trans (congrArg (· + 2) (singleTaggedVertex_degree A hp))
  let _ : IsFiniteMeasure ν := Marked.finite_addressRankMeasure D T
  have hm : Measurable m :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable
  let R (j : Fin U.arity) (x : ℝ) (b : AddressChoice U.after.vertices) :=
    singleChildRankPair D T (own j).1 j 0 (fun _ => x) b
  have hR (j : Fin U.arity) : Measurable (fun z : AddressChoice U.after.vertices × ℝ => R j z.2 z.1) := by
    have vec : Measurable (fun z : AddressChoice U.after.vertices × ℝ => (fun _ : Fin 1 => z.2)) :=
      Measurable.of_eval fun _ => measurable_snd
    exact (singleChildRankPair_measurable_joint hρ T (own j).1 j 0).comp (vec.prodMk measurable_fst)
  have root : MeasurableSet {b : AddressChoice U.after.vertices | choiceAddress D T b = (t,p)} :=
    measurableSet_eq_fun (measurable_choiceAddress D T) measurable_const
  have hTest (i : Fin U.arity) : Measurable (fun z : AddressChoice U.after.vertices × ℝ =>
      sameSecondOldFreshReadout A own i z.1 z.2) := by
    have hcut : Measurable (fun z : AddressChoice U.after.vertices × ℝ =>
        if choiceAddress D T z.1 = (t,p) then m z.2 ^ 4 else 0) :=
      Measurable.ite (measurable_fst root) ((hm.comp measurable_snd).pow_const 4) measurable_const
    have ht := Finset.measurable_sum (Finset.univ.erase i) (fun j _ => hR j)
    exact hcut.add (((hm.comp measurable_snd).pow_const 2).mul ht)
  have hB (i : Fin U.arity) (b : AddressChoice U.after.vertices) (x : ℝ) :
      |sameSecondOldFreshReadout A own i b x| ≤ 5 := by
    have hM : |m x| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact Paper.norm_parisiGradient_le_one _ _ _
    have hS : |∑ j ∈ Finset.univ.erase i, R j x b| ≤ 4 := by
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase i, |R j x b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => singleChildRankPair_abs_le_one hρ T (own j).1 j 0 (fun _ => x) b)
        _ ≤ _ := by norm_num [Finset.card_erase_of_mem (Finset.mem_univ i),hcard]
    have hMpow (k : ℕ) : |m x ^ k| ≤ 1 := by
      rw [abs_pow,← one_pow k]
      exact pow_le_pow_left₀ (abs_nonneg _) hM k
    have hC : |if choiceAddress D T b = (t,p) then m x ^ 4 else 0| ≤ 1 := by
      split_ifs
      · exact hMpow 4
      · norm_num
    change |(if choiceAddress D T b = (t,p) then m x ^ 4 else 0) +
      m x ^ 2 * ∑ j ∈ Finset.univ.erase i, R j x b| ≤ 5
    have prod : |m x ^ 2 * ∑ j ∈ Finset.univ.erase i, R j x b| ≤ 4 := by
      rw [abs_mul]
      exact (mul_le_mul (hMpow 2) hS (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
    exact (abs_add_le _ _).trans ((add_le_add hC prod).trans_eq (by norm_num))
  have each (j : Fin U.arity) (x : ℝ) : (∫ b, R j x b ∂ν) = S x := by
    have hp' : T.parent (own j).1 = t := (Finset.mem_filter.mp (own j).2).2.2
    have hn' : (own j).1 ≠ 0 := (Finset.mem_filter.mp (own j).2).2.1
    have uniq (l : Fin U.arity) (h : l ≠ j) : ¬onAncestry T (own j).1 (T.terminal l) := by
      intro hl
      have he := child_unique T (own l).2 (own j).2 (hAnc l) hl
      exact h (own.injective (Subtype.ext he))
    have h := singleChildRankPair_eq_future hρ T (own j).1 hn' j (hAnc j) uniq 0 (fun _ => x)
    dsimp only at h
    rw [hp',ht] at h
    exact h.trans (taggedStrictPairTail_eq D clock flow hN 0 p (fun _ => x))
  have charge (x : ℝ) : (∫ b, if choiceAddress D T b = (t,p) then m x ^ 4 else 0 ∂ν) =
      3 * cdf D p * m x ^ 4 := by
    have h := physicalCutIndicator_integral (D := D) T t (by rwa [ht]) (m x ^ 4)
    rw [h4,ht] at h
    norm_num at h
    exact h
  let F := fun x => 3 * cdf D p * m x ^ 4 + 3 * m x ^ 2 * S x
  have integrals (i : Fin U.arity) (x : ℝ) : (∫ b, sameSecondOldFreshReadout A own i b x ∂ν) = F x := by
    have hI (j : Fin U.arity) : Integrable (R j x) ν :=
      singleChildRankPair_integrable hρ T (own j).1 j 0 (fun _ => x)
    have hCut : Integrable (fun b => if choiceAddress D T b = (t,p) then m x ^ 4 else 0) ν := by
      have hMeas : Measurable (fun b : AddressChoice U.after.vertices =>
          if choiceAddress D T b = (t,p) then m x ^ 4 else 0) :=
        Measurable.ite root measurable_const measurable_const
      apply (integrable_const |m x ^ 4|).mono' hMeas.aestronglyMeasurable
      exact .of_forall fun b => by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact le_rfl
        · simpa only [abs_zero] using abs_nonneg (m x ^ 4)
    have hSum := integrable_finsetSum (Finset.univ.erase i) (fun j _ => hI j)
    change (∫ b, (if choiceAddress D T b = (t,p) then m x ^ 4 else 0) +
      m x ^ 2 * ∑ j ∈ Finset.univ.erase i, R j x b ∂ν) = _
    have hAdd : (∫ b, (if choiceAddress D T b = (t,p) then m x ^ 4 else 0) +
        m x ^ 2 * ∑ j ∈ Finset.univ.erase i, R j x b ∂ν) =
        (∫ b, if choiceAddress D T b = (t,p) then m x ^ 4 else 0 ∂ν) +
          ∫ b, m x ^ 2 * ∑ j ∈ Finset.univ.erase i, R j x b ∂ν :=
      integral_add hCut (hSum.const_mul (m x ^ 2))
    rw [hAdd,charge,integral_const_mul,
      integral_finsetSum (Finset.univ.erase i) (fun j _ => hI j)]
    simp only [each,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,hcard]
    dsimp [F]
    ring
  let xOf := fun w => parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D)
    (0 : Level) a a.property.1 (0,w)
  have hX : Measurable xOf := (measurable_parisiPhysicalRestartEndpoint _
    (Real.sqrt_pos.2 clock.1.2.2.1).ne' _ (0 : Level) a a.property.1).comp (measurable_const.prodMk measurable_id)
  have htrans (F : ℝ → ℝ) : scalarColumnTransition D 0 a F 0 =
      ∫ w, F (xOf w) ∂Paper.canonicalWienerMeasure := by
    change scalarColumnTransition D ((0 : Level) : ℝ) a F 0 = _
    rw [scalarTransition_at_levels D (0 : Level) a a.property.1]
    rfl
  have pay (i : Fin U.arity) : (∫ b, singleSameSecondPayoff A (.oldFresh i b) ∂ν) =
      ∫ w, F (xOf w) ∂Paper.canonicalWienerMeasure := by
    have hLegal : ∀ᵐ b ∂ν, legalChoice D T b :=
      (addressRankMeasureLaw D U.after.vertices U.arity T (Nat.zero_lt_of_lt U.first.isLt)).2.1
    have hEq : (fun b => singleSameSecondPayoff A (.oldFresh i b)) =ᵐ[ν]
        fun b => ∫ w, sameSecondOldFreshReadout A own i b (xOf w) ∂Paper.canonicalWienerMeasure :=
      hLegal.mono fun b hb => (sameSecondOldFresh_eq_transition_of_legal A hp hρ clock flow hN own hAnc i b hb).trans
        (htrans (sameSecondOldFreshReadout A own i b))
    rw [integral_congr_ae hEq]
    let G := fun (z : AddressChoice U.after.vertices × C(Paper.Overlap,ℝ)) =>
      sameSecondOldFreshReadout A own i z.1 (xOf z.2)
    have hG : Measurable G := (hTest i).comp (measurable_fst.prodMk (hX.comp measurable_snd))
    have hi : Integrable G (ν.prod Paper.canonicalWienerMeasure) :=
      (integrable_const (5 : ℝ)).mono' hG.aestronglyMeasurable
        (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB i z.1 (xOf z.2))
    rw [integral_integral_swap hi]
    exact integral_congr_ae (.of_forall fun w => integrals i (xOf w))
  rw [show (∑ i, ∫ b, singleSameSecondPayoff A (.oldFresh i b) ∂ν) =
    ∑ _ : Fin U.arity, ∫ w, F (xOf w) ∂Paper.canonicalWienerMeasure from
    Finset.sum_congr rfl (fun i _ => pay i),
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,hcard,htrans]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun w => by dsimp [F]; ring

end SKUpper.Route
