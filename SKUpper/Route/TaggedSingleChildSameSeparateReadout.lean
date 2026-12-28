module
public import SKUpper.Route.TaggedSingleChildSameGates
public import SKUpper.Route.TaggedSingleChildTailRanks
public import SKUpper.Route.TaggedSingleChildSameScalar
public import SKUpper.Route.TaggedSingleChildFreshCut
import all SKUpper.Route.TaggedSingleChildSameOld
import SKUpper.Assemblies.III.ScalarColumnFlowBasics
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import all SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route
open private CommonTaggedFork from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private legal_choice_addr through_child meet_vertex atVertex through children child_unique meet_gt
  from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
open private addressMeet_comm from SKUpper.W.K_III_7_2_twice_tagged_prefix_68d995144b3f.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000

def sameSecondSeparateOffCutReadout {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    (Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}) →
      AddressChoice U.after.vertices → AddressChoice U.after.vertices → ℝ → ℝ := by
  intro u U T t own b c x
  let m := scalarColumnGradient D (varianceMap D p) x
  let R (j : Fin U.arity) := singleChildRankPair D T (own j).1 j 0 (fun _ => x)
  let cut (z : AddressChoice U.after.vertices) : ℝ := if choiceAddress D T z = (t,p) then 1 else 0
  exact m ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R i b * R j c) +
    m ^ 4 * (cut b * (∑ j, R j c) + cut c * (∑ i, R i b))

private theorem placedPairNormalization {D : Trial} (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {v k : ℕ} (T : MarkedSkeleton v k) (t : Fin (v+1)) (p : Level)
    (ht : T.level t = p) (j : Fin k) (child : Fin (v+1)) (hChild : child ∈ children T t)
    (hAnc : onAncestry T child (T.terminal j)) (b : AddressChoice v)
    (hb : legalChoice D T b)
    (place : choiceAddress D T b = (t,p) ∨ onAncestry T child (choiceAddress D T b).1)
    (x : RowEntrance 1) :
    sourceFutureSquare (responseScalarRow D) x.1 (varianceMap D p)
      (varianceMap D (addressMeet T (T.terminal j,1) (choiceAddress D T b))) x.2
      (fun σ => Paper.spinSign (σ 0)) =
      if choiceAddress D T b = (t,p) then scalarColumnGradient D (varianceMap D p) (x.2 0) ^ 2
      else singleChildRankPair D T child j 0 (fun _ => x.2 0) b := by
  let α := choiceAddress D T b
  have hA : legalAddress T α := by
    cases b with
    | inl i => exact Or.inl rfl
    | inr iw => obtain ⟨i,w⟩ := iw; exact hb.2
  have hJ : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
  have hTh := (through_child T hJ hChild hAnc).1
  have hPar : T.parent child = t := (Finset.mem_filter.mp hChild).2.2
  have hNonzero : child ≠ 0 := (Finset.mem_filter.mp hChild).2.1
  have hAt : atVertex T t = (t,p) := Prod.ext rfl ht
  change sourceFutureSquare (responseScalarRow D) x.1 (varianceMap D p)
      (varianceMap D (addressMeet T (T.terminal j,1) α)) x.2 (fun σ => Paper.spinSign (σ 0)) =
    if α = (t,p) then scalarColumnGradient D (varianceMap D p) (x.2 0) ^ 2
    else singleChildRankPair D T child j 0 (fun _ => x.2 0) b
  by_cases hp : α = (t,p)
  · have e : addressMeet T (T.terminal j,1) α = p :=
      (addressMeet_comm T _ _).trans ((congrArg (fun a => addressMeet T a (T.terminal j,1))
        (hp.trans hAt.symm)).trans (((meet_vertex T t hJ).2 hTh).trans ht))
    rw [ite_eq_left hp, e,taggedSourceFutureSquare_eq_columnTransition D clock flow hN _ _ le_rfl]
    change scalarColumnTransition D (varianceMap D p) (varianceMap D p)
      (fun z => scalarColumnGradient D (varianceMap D p) z ^ 2) (x.2 0) = _
    exact scalarColumnTransition_self D hN _ _
      (((Paper.continuous_parisiGradient _ _).comp
        (continuous_const.prodMk continuous_id)).measurable.pow_const 2) _
  · have h := place.resolve_left hp
    have hmt := (meet_gt T t hJ hA hTh (through_child T hA hChild h).1).2 ⟨child,hChild,hAnc,h⟩
    have hle := clock.1.2.2.2.2.1.monotone (ht.ge.trans hmt.le)
    rw [ite_eq_right hp,taggedSourceFutureSquare_eq_columnTransition D clock flow hN _ _ hle]
    change _ = if onAncestry T child α.1 then
      taggedMixedChildMeetValue D 0 (T.level (T.parent child)) (fun _ => x.2 0)
        (addressMeet T α (T.terminal j,1)) else 0
    rw [ite_eq_left h,hPar,ht,addressMeet_comm T α (T.terminal j,1)]
    have eq := taggedMixedChildMeetValue_at_legalAddress hρ T child hNonzero j hAnc α hA h
      0 (fun _ => x.2 0)
    dsimp only at eq
    rw [hPar,ht,addressMeet_comm T α (T.terminal j,1)] at eq
    exact ((taggedScalarPairFrom_eq_columnTransition D clock flow hN 0 _ _ hle (fun _ => x.2 0)).symm.trans
      eq.symm)

private theorem sameSeparatePlacedTransition {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (e : Fin 4 ≃ Fin U.arity)
      (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ j, onAncestry T (own j).1 (T.terminal j)) →
      ∀ (b c : AddressChoice U.after.vertices), legalChoice D T b → legalChoice D T c →
      (choiceAddress D T b = (t,p) ∨ onAncestry T (own (e 0)).1 (choiceAddress D T b).1) →
      (choiceAddress D T c = (t,p) ∨ onAncestry T (own (e 1)).1 (choiceAddress D T c).1) →
      let a := varianceMap D p
      let m := scalarColumnGradient D a
      let W := fun (i : Fin U.arity) (z : AddressChoice U.after.vertices) (x : ℝ) =>
        if choiceAddress D T z = (t,p) then m x ^ 2 else
          singleChildRankPair D T (own i).1 i 0 (fun _ => x) z
      singleSameSecondPayoff A (.separate b c) =
        scalarColumnTransition D 0 a (fun x => (W (e 0) b x * W (e 1) c x) * m x ^ 2) 0 := by
  intro u U T t e own hAnc b c hb hc hP hQ a m W
  have ht : T.level t = p := (singleSameFirst_contact A (show p < (1 : Level) from hp.2)).level
  obtain ⟨hGate,hEq⟩ := singleSameSecondSeparate_atTag_of_placements_unordered
    A hp clock flow hN e own hAnc b c hb hc hP hQ
  unfold singleSameSecondPayoff
  rw [ite_eq_left hGate]
  refine hEq.trans ?_
  have hTest (i : Fin U.arity) (z : AddressChoice U.after.vertices) : Measurable (W i z) := by
    by_cases hz : choiceAddress D T z = (t,p)
    · have hm : Measurable m :=
        ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable
      simpa only [W,ite_eq_left hz] using hm.pow_const 2
    · have h : Measurable (fun x : ℝ => singleChildRankPair D T (own i).1 i 0 (fun _ => x) z) :=
        (singleChildRankPair_measurable_joint hρ T (own i).1 i 0).comp
          ((Measurable.of_eval fun _ => measurable_id).prodMk measurable_const)
      simpa only [W,ite_eq_right hz] using h
  have hm : Measurable m :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable
  have hRead : Measurable (fun x => (W (e 0) b x * W (e 1) c x) * m x ^ 2) :=
    ((hTest (e 0) b).mul (hTest (e 1) c)).mul (hm.pow_const 2)
  refine Eq.trans ?_ (taggedScalarRootPrefixIntegral_eq_transition D clock a _ hRead)
  apply integral_congr_ae
  exact .of_forall fun x => congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (placedPairNormalization hρ clock flow hN T t p ht (e 0) (own (e 0)).1
      (own (e 0)).2 (hAnc _) b hb hP x) (placedPairNormalization hρ clock flow hN T t p ht (e 1)
      (own (e 1)).1 (own (e 1)).2 (hAnc _) c hc hQ x)) rfl

theorem sameSecondSeparateOffCut_eq_transition_of_legal {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ j, onAncestry T (own j).1 (T.terminal j)) →
      ∀ (b c : AddressChoice U.after.vertices), legalChoice D T b → legalChoice D T c →
      (if choiceAddress D T b = (t,p) ∧ choiceAddress D T c = (t,p) then 0
        else singleSameSecondPayoff A (.separate b c)) =
        scalarColumnTransition D 0 (varianceMap D p) (sameSecondSeparateOffCutReadout A own b c) 0 := by
  intro u U T t own hAnc b c hb hc
  let α := choiceAddress D T b
  let γ := choiceAddress D T c
  let a := varianceMap D p
  let m := scalarColumnGradient D a
  let P := sameSecondSeparateOffCutReadout A own b c
  let B (z : AddressChoice U.after.vertices) (i : Fin U.arity) :=
    onAncestry T (own i).1 (choiceAddress D T z).1
  let C (z : AddressChoice U.after.vertices) := choiceAddress D T z = (t,p)
  let R (z : AddressChoice U.after.vertices) (x : ℝ) (i : Fin U.arity) :=
    singleChildRankPair D T (own i).1 i 0 (fun _ => x) z
  let X := A.val.summand u (.separate b c)
  let order : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
  have ht : T.level t = p := (singleSameFirst_contact A (show p < (1 : Level) from hp.2)).level
  have unique (z : AddressChoice U.after.vertices) (i j : Fin U.arity) (hi : B z i) (hj : B z j) : i = j :=
    own.injective (Subtype.ext (child_unique T (own i).2 (own j).2 hi hj))
  have cutNo (z : AddressChoice U.after.vertices) (hz : legalChoice D T z)
      (hc : C z) (j : Fin U.arity) : ¬ B z j := by
    intro h
    have lt := (through_child T (legal_choice_addr hz) (own j).2 h).2
    have e : (choiceAddress D T z).2 = p := congrArg Prod.snd hc
    exact lt.ne (ht.trans e.symm)
  have rankZero (z : AddressChoice U.after.vertices) (x : ℝ) (i : Fin U.arity)
      (no : ¬ B z i) : R z x i = 0 := ite_eq_right no
  have allZero (z : AddressChoice U.after.vertices) (x : ℝ)
      (no : ∀ i, ¬ B z i) : (∑ i, R z x i) = 0 :=
    Finset.sum_eq_zero fun i _ => rankZero z x i (no i)
  have oneSum (z : AddressChoice U.after.vertices) (x : ℝ) (i : Fin U.arity) (hi : B z i) :
      (∑ j, R z x j) = R z x i := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hn
    exact rankZero z x j (fun h => hn (unique z j i h hi))
  have leftZero (x : ℝ) (no : ∀ i, ¬ B b i) :
      (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Finset.sum_eq_zero fun j _ => by rw [rankZero b x i (no i),zero_mul]
  have rightZero (x : ℝ) (no : ∀ j, ¬ B c j) :
      (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Finset.sum_eq_zero fun j _ => by rw [rankZero c x j (no j),mul_zero]
  have twoSum (x : ℝ) (i j : Fin U.arity) (hi : B b i) (hj : B c j) (hne : i ≠ j) :
      (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) = R b x i * R c x j := by
    calc
      _ = ∑ l ∈ Finset.univ.erase i, R b x i * R c x l := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro k _ hn
        exact Finset.sum_eq_zero fun l _ => by
          rw [rankZero b x k (fun h => hn (unique b k i h hi)),zero_mul]
      _ = _ := by
        apply Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩)
        intro k _ hn
        rw [rankZero c x k (fun h => hn (unique c k j h hj)),mul_zero]
  have hGate := singleSameSecondSeparate_tag_iff A hp own b c hb hc
  change atOriginalTag X.history X.second p ↔
    (C b ∨ ∃ i, B b i) ∧ (C c ∨ ∃ i, B c i) ∧ ¬∃ i, B b i ∧ B c i at hGate
  have others (i : Fin U.arity) : ∃ j : Fin U.arity, i ≠ j := by
    let e := singleSameFirstLabels A
    by_cases h : i = e 0
    · exact ⟨e 1,fun h' => Fin.zero_ne_one (e.injective (h.symm.trans h'))⟩
    · exact ⟨e 0,h⟩
  have hZero : scalarColumnTransition D 0 a (fun _ => 0) 0 = 0 := by
    simp [scalarColumnTransition,scalarTransitionExpectation]
  change (if C b ∧ C c then 0 else singleSameSecondPayoff A (.separate b c)) = scalarColumnTransition D 0 a P 0
  by_cases hcB : C b
  · by_cases hcC : C c
    · rw [ite_eq_left (And.intro hcB hcC)]
      have hP : P = fun _ => 0 := by
        funext x
        change m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
          m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i)) = 0
        rw [leftZero x (cutNo b hb hcB),allZero b x (cutNo b hb hcB),allZero c x (cutNo c hc hcC)]
        ring
      rw [hP,hZero]
    · rw [ite_eq_right (fun h => hcC h.2)]
      by_cases hv : ∃ j, B c j
      · obtain ⟨j,hj⟩ := hv
        obtain ⟨i,hji⟩ := others j
        obtain ⟨e,he₀,he₁⟩ := taggedFourLabels_at_firstTwo order i j hji.symm
        have h := sameSeparatePlacedTransition A hp hρ clock flow hN e own hAnc b c hb hc
          (Or.inl hcB) (Or.inr (he₁.symm ▸ hj))
        rw [h]
        congr 1
        funext x
        change ((if C b then m x ^ 2 else R b x (e 0)) * (if C c then m x ^ 2 else R c x (e 1))) * m x ^ 2 =
          m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
          m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i))
        rw [he₁,leftZero x (cutNo b hb hcB),oneSum c x j hj]
        simp only [hcB,hcC,ite_true,ite_false]
        ring
      · have hF : ¬ atOriginalTag X.history X.second p := fun h => (hGate.mp h).2.1.elim hcC hv
        have hP : P = fun _ => 0 := by
          funext x
          change m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
            m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i)) = 0
          rw [leftZero x (cutNo b hb hcB),allZero b x (cutNo b hb hcB),allZero c x (fun j h => hv ⟨j,h⟩)]
          ring
        unfold singleSameSecondPayoff
        rw [ite_eq_right hF,hP,hZero]
  · rw [ite_eq_right (fun h => hcB h.1)]
    by_cases hcC : C c
    · by_cases hv : ∃ i, B b i
      · obtain ⟨i,hi⟩ := hv
        obtain ⟨j,hij⟩ := others i
        obtain ⟨e,he₀,he₁⟩ := taggedFourLabels_at_firstTwo order i j hij
        have h := sameSeparatePlacedTransition A hp hρ clock flow hN e own hAnc b c hb hc
          (Or.inr (he₀.symm ▸ hi)) (Or.inl hcC)
        rw [h]
        congr 1
        funext x
        change ((if C b then m x ^ 2 else R b x (e 0)) * (if C c then m x ^ 2 else R c x (e 1))) * m x ^ 2 =
          m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
          m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i))
        rw [he₀,rightZero x (cutNo c hc hcC),oneSum b x i hi]
        simp only [hcB,hcC,ite_true,ite_false]
        ring
      · have hF : ¬ atOriginalTag X.history X.second p := fun h => (hGate.mp h).1.elim hcB hv
        have hP : P = fun _ => 0 := by
          funext x
          change m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
            m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i)) = 0
          rw [rightZero x (cutNo c hc hcC),allZero c x (cutNo c hc hcC),allZero b x (fun i h => hv ⟨i,h⟩)]
          ring
        unfold singleSameSecondPayoff
        rw [ite_eq_right hF,hP,hZero]
    · by_cases h : atOriginalTag X.history X.second p
      · obtain ⟨hB,hC,hn⟩ := hGate.mp h
        obtain ⟨i,hi⟩ := hB.resolve_left hcB
        obtain ⟨j,hj⟩ := hC.resolve_left hcC
        have hij : i ≠ j := fun h => hn ⟨i,hi,h.symm ▸ hj⟩
        obtain ⟨e,he₀,he₁⟩ := taggedFourLabels_at_firstTwo order i j hij
        rw [sameSeparatePlacedTransition A hp hρ clock flow hN e own hAnc b c hb hc
          (Or.inr (he₀.symm ▸ hi)) (Or.inr (he₁.symm ▸ hj))]
        congr 1
        funext x
        change ((if C b then m x ^ 2 else R b x (e 0)) * (if C c then m x ^ 2 else R c x (e 1))) * m x ^ 2 =
          m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
          m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i))
        rw [he₀,he₁,twoSum x i j hi hj hij]
        simp only [hcB,hcC,ite_false]
        ring
      · have hP : P = fun _ => 0 := by
          funext x
          change m x ^ 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) +
            m x ^ 4 * ((if C b then 1 else 0) * (∑ j, R c x j) + (if C c then 1 else 0) * (∑ i, R b x i)) = 0
          have hS : (∑ i, ∑ j ∈ Finset.univ.erase i, R b x i * R c x j) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            apply Finset.sum_eq_zero
            intro j hj
            by_cases hi : B b i
            · have none : ¬B c j := by
                intro hc
                refine h (hGate.mpr ⟨Or.inr ⟨i,hi⟩,Or.inr ⟨j,hc⟩,?_⟩)
                rintro ⟨k,ha,hc'⟩
                exact (Finset.mem_erase.mp hj).1 ((unique c k j hc' hc).symm.trans (unique b k i ha hi))
              rw [rankZero c x j none,mul_zero]
            · rw [rankZero b x i hi,zero_mul]
          rw [ite_eq_right hcB,ite_eq_right hcC,hS]
          ring
        unfold singleSameSecondPayoff
        rw [ite_eq_right h,hP,hZero]

end SKUpper.Route
