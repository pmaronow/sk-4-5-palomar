module
public import SKUpper.Route.TaggedSingleChildSameFresh
public import SKUpper.Route.TaggedSingleChildSameGates
public import SKUpper.Route.TaggedSingleChildTailRanks
public import SKUpper.Route.TaggedSingleChildSameScalar
public import SKUpper.Route.TaggedSingleChildFreshCut
import all SKUpper.Route.TaggedSingleChildSameOld
import all SKUpper.Route.TaggedFourSpin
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
set_option maxHeartbeats 1850000

def sameSecondOldFreshReadout {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    (Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}) →
      Fin U.arity → AddressChoice U.after.vertices → ℝ → ℝ := by
  intro u U T t own i b x
  let value := scalarColumnGradient D (varianceMap D p) x
  exact (if choiceAddress D T b = (t,p) then value ^ 4 else 0) +
    value ^ 2 * ∑ j ∈ Finset.univ.erase i, singleChildRankPair D T (own j).1 j 0 (fun _ => x) b

theorem sameSecondOldFresh_eq_transition_of_legal {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) :
    let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
    let U := u.apply A.val.first
    let T := U.after.skeleton
    let t := U.keep.vertex (singleTaggedVertex A)
    ∀ (own : Fin U.arity ≃ {c : Fin (U.after.vertices+1) // c ∈ taggedVertexChildren T t}),
      (∀ j, onAncestry T (own j).1 (T.terminal j)) →
      ∀ (i : Fin U.arity) (b : AddressChoice U.after.vertices), legalChoice D T b →
      singleSameSecondPayoff A (.oldFresh i b) =
        scalarColumnTransition D 0 (varianceMap D p) (sameSecondOldFreshReadout A own i b) 0 := by
  intro u U T t own hAnc i b hb
  let α := choiceAddress D T b
  let a := varianceMap D p
  let m := scalarColumnGradient D a
  let P := sameSecondOldFreshReadout A own i b
  let v : A.val.SecondChoice u := .oldFresh i b
  let X := A.val.summand u v
  let E := (A.val.second u).oldFresh i b
  have ht : T.level t = p := (singleSameFirst_contact A (show p < (1 : Level) from hp.2)).level
  have hA : legalAddress T α := legal_choice_addr hb
  have hAt : atVertex T t = (t,p) := Prod.ext rfl ht
  have hChild (j : Fin U.arity) : (own j).1 ∈ children T t := (own j).2
  have hm : Measurable m :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable
  have hgate := singleSameSecondOldFresh_tag_iff A hp own hAnc i b hb
  change atOriginalTag X.history X.second p ↔ α = (t,p) ∨
    ∃ j, j ≠ i ∧ onAncestry T (own j).1 α.1 at hgate
  change (if atOriginalTag X.history X.second p then scalarPairMoment D X 0 1 {0,1,2} else 0) =
    scalarColumnTransition D 0 a P 0
  have oneLabel (j l : Fin U.arity) (hj : onAncestry T (own j).1 α.1)
      (hl : onAncestry T (own l).1 α.1) : j = l :=
    own.injective (Subtype.ext (child_unique T (hChild j) (hChild l) hj hl))
  have noArmAtVertex (hCut : α = (t,p)) (l : Fin U.arity) : ¬onAncestry T (own l).1 α.1 := by
    intro h
    have hlt := (through_child T hA (hChild l) h).2
    exact (lt_irrefl p) (by simpa only [ht,show α.2 = p from congrArg Prod.snd hCut] using hlt)
  have sumZero {x : ℝ} (h : ∀ j : Fin U.arity, j ≠ i → ¬onAncestry T (own j).1 α.1) :
      (∑ j ∈ Finset.univ.erase i, singleChildRankPair D T (own j).1 j 0 (fun _ => x) b) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (h j (Finset.mem_erase.mp hj).1)
  by_cases hCut : α = (t,p)
  · have hTrue := hgate.2 (Or.inl hCut)
    rw [ite_eq_left hTrue]
    let e₀ : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
    have hj : ∃ j : Fin U.arity, i ≠ j := by
      by_cases hi : i = e₀ 0
      · exact ⟨e₀ 1,fun h => Fin.zero_ne_one (e₀.injective (hi.symm.trans h))⟩
      · exact ⟨e₀ 0, hi⟩
    obtain ⟨j,hj⟩ := hj
    obtain ⟨e,e₀i,e₁j⟩ := taggedFourLabels_at_firstTwo e₀ i j hj
    have h := (singleSameSecondOldFresh_atTag_of_placement A hp hρ e own hAnc b hb (Or.inl hCut)).2
    have hX : X = A.val.summand u (.oldFresh (e 0) b) :=
      congrArg (fun q => A.val.summand u (.oldFresh q b)) e₀i.symm
    rw [hX,h]
    have hr : addressMeet T (T.terminal (e 1),1) α = p := by
      have hLeg : legalAddress T (T.terminal (e 1),1) := Or.inl (T.ends (e 1)).symm
      have hTh : through T t (T.terminal (e 1),1) := ⟨(singleSameFirst_contact A
        (show p < (1 : Level) from hp.2)).descends (e 1),(T.level t).property.2⟩
      exact (addressMeet_comm T _ _).trans ((congrArg (fun a => addressMeet T a (T.terminal (e 1),1))
        (hCut.trans hAt.symm)).trans (((meet_vertex T t hLeg).2 hTh).trans ht))
    rw [show addressMeet T (T.terminal (e 1),1) (choiceAddress D T b) = p from hr]
    simp_rw [taggedScalarPairFrom_tied, taggedScalarTerminalMean_eq_gradient D clock flow hN]
    have hF : P = fun x => m x ^ 4 := by
      funext x
      change (if α = (t,p) then m x ^ 4 else 0) + m x ^ 2 * _ = _
      rw [ite_eq_left hCut,sumZero (fun l _ => noArmAtVertex hCut l),mul_zero,add_zero]
    rw [hF]
    have hI : (∫ g, ∫ x, m (x 0) ^ 2 * m (x 0) ^ 2 ∂edgeEndpoint (responseScalarRow D) g 0 a 0
        ∂rowRoot (responseScalarRow D)) = ∫ g, ∫ x, m (x 0) ^ 4 ∂edgeEndpoint (responseScalarRow D) g 0 a 0
        ∂rowRoot (responseScalarRow D) := by
      apply integral_congr_ae
      exact .of_forall fun g => integral_congr_ae (.of_forall fun x => by ring)
    rw [hI]
    exact taggedScalarPrefixIntegral_eq_transition D clock a _ (hm.pow_const 4)
  · by_cases hSome : ∃ j, j ≠ i ∧ onAncestry T (own j).1 α.1
    · obtain ⟨j,hji,hAj⟩ := hSome
      have hTrue := hgate.2 (Or.inr ⟨j,hji,hAj⟩)
      rw [ite_eq_left hTrue]
      let order : Fin 4 ≃ Fin U.arity := singleSameFirstLabels A
      obtain ⟨e,he₀,he₁⟩ := taggedFourLabels_at_firstTwo order i j (Ne.symm hji)
      have heB : onAncestry T (own (e 1)).1 α.1 := he₁.symm ▸ hAj
      have h := (singleSameSecondOldFresh_atTag_of_placement A hp hρ e own hAnc b hb (Or.inr heB)).2
      have hX : X = A.val.summand u (.oldFresh (e 0) b) :=
        congrArg (fun q => A.val.summand u (.oldFresh q b)) he₀.symm
      have hMoment : scalarPairMoment D (A.val.summand u (.oldFresh (e 0) b)) 0 1 {0,1,2} =
          ∫ g, ∫ x, taggedScalarTerminalMean (responseScalarRow D) g a x ^ 2 *
            taggedScalarPairFrom (responseScalarRow D) g a
              (varianceMap D (addressMeet T (T.terminal (e 1),1) α)) x
            ∂edgeEndpoint (responseScalarRow D) g 0 a 0 ∂rowRoot (responseScalarRow D) := h
      rw [hX,hMoment,show addressMeet T (T.terminal (e 1),1) α = addressMeet T (T.terminal j,1) α from
        congrArg (fun l => addressMeet T (T.terminal l,1) α) he₁]
      let Q := singleChildRankPair D T (own j).1 j 0
      have hF : P = fun x => m x ^ 2 * Q (fun _ => x) b := by
        funext x
        change (if α = (t,p) then m x ^ 4 else 0) + m x ^ 2 * _ = _
        rw [ite_eq_right hCut,zero_add]
        congr 1
        apply Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
        intro l _ hne
        exact ite_eq_right (fun ha => hne (oneLabel l j ha hAj))
      rw [hF]
      have hInv {x : ℝ} (g : Couplings 1) (z : Fin 1 → ℝ) (hz : z 0 = x) :
          taggedScalarPairFrom (responseScalarRow D) g a (varianceMap D (addressMeet T (T.terminal j,1) α)) z =
            Q (fun _ => x) b := by
        have pChild : T.parent (own j).1 = t := (Finset.mem_filter.mp (own j).2).2.2
        have h0 : (own j).1 ≠ 0 := (Finset.mem_filter.mp (own j).2).2.1
        have hL : legalAddress T (T.terminal j,1) := Or.inl (T.ends j).symm
        have hpos := (meet_gt T t hL hA (through_child T hL (hChild j) (hAnc j)).1
          (through_child T hA (hChild j) hAj).1).2 ⟨(own j).1,hChild j,hAnc j,hAj⟩
        have order := clock.1.2.2.2.2.1.monotone (ht.ge.trans hpos.le)
        unfold Q singleChildRankPair
        rw [ite_eq_left hAj]
        change _ = taggedMixedChildMeetValue D 0 (T.level (T.parent (own j).1))
          (fun _ => x) (addressMeet T α (T.terminal j,1))
        rw [pChild,ht,addressMeet_comm T α (T.terminal j,1)]
        have hlocal := taggedMixedChildMeetValue_at_legalAddress hρ T (own j).1 h0 j (hAnc j)
          α hA hAj 0 (fun _ => x)
        dsimp only at hlocal
        rw [pChild,ht,addressMeet_comm T α (T.terminal j,1)] at hlocal
        let r := varianceMap D (addressMeet T (T.terminal j,1) α)
        calc
          _ = tiedFourPairContinuation D a r (z 0) :=
            taggedScalarPairFrom_eq_columnTransition D clock flow hN g a r order z
          _ = tiedFourPairContinuation D a r x := congrArg (tiedFourPairContinuation D a r) hz
          _ = taggedScalarPairFrom (responseScalarRow D) 0 a r (fun _ => x) :=
            (taggedScalarPairFrom_eq_columnTransition D clock flow hN 0 a r order (fun _ => x)).symm
          _ = _ := hlocal.symm
      have pointwise : (∫ g, ∫ x, taggedScalarTerminalMean (responseScalarRow D) g a x ^ 2 *
          taggedScalarPairFrom (responseScalarRow D) g a (varianceMap D (addressMeet T (T.terminal j,1) α)) x
          ∂edgeEndpoint (responseScalarRow D) g 0 a 0 ∂rowRoot (responseScalarRow D)) =
          ∫ g, ∫ x, m (x 0) ^ 2 * Q (fun _ => x 0) b ∂edgeEndpoint (responseScalarRow D) g 0 a 0
          ∂rowRoot (responseScalarRow D) := by
        apply integral_congr_ae
        exact .of_forall fun g => integral_congr_ae (.of_forall fun x =>
          congrArg₂ (· * ·)
            (congrArg (· ^ (2 : ℕ)) (taggedScalarTerminalMean_eq_gradient D clock flow hN g a x))
            (hInv g x rfl))
      rw [pointwise]
      have hQ : Measurable (fun x : ℝ => Q (fun _ => x) b) :=
        (singleChildRankPair_measurable_joint hρ T (own j).1 j 0).comp
          ((Measurable.of_eval fun _ => measurable_id).prodMk measurable_const)
      exact taggedScalarPrefixIntegral_eq_transition D clock a _ ((hm.pow_const 2).mul hQ)
    · have hfalse : ¬atOriginalTag X.history X.second p := (hgate.not).2 (not_or.mpr ⟨hCut,hSome⟩)
      rw [ite_eq_right hfalse]
      have hF : P = fun _ => 0 := by
        funext x
        change (if α = (t,p) then m x ^ 4 else 0) + m x ^ 2 * _ = _
        rw [ite_eq_right hCut,sumZero (fun j hji hj => hSome ⟨j,hji,hj⟩),mul_zero,add_zero]
      rw [hF]
      simp [scalarColumnTransition,scalarTransitionExpectation]

end SKUpper.Route
