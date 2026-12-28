module
public import SKUpper.Route.Marked.ThirdNativeExtraProvenance
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1
import SKUpper.Assemblies.VI.ReservedCanonicalAttachmentSitesV12
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

open SKUpper.Route (NativeThermalContacts nativeThermalMoveContacts readNativeThermalContacts_eq_move)
open private PositiveMeets root_degree_one root_meet_pos level_zero_vertex
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private SKUpper.Route.pairMeet_keepAppend SKUpper.Route.terminalTop_legal
  from SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1

def PositiveRootMeets {k : ℕ} (H : HistoryTree k) : Prop :=
  ∀ i j, 0 < pairMeet H.original (i,j)

private theorem positive_skeleton {k : ℕ} {H : HistoryTree k} (h : PositiveRootMeets H) :
    PositiveMeets H.skeleton := by
  intro i j
  exact (sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j) ▸ h i j

theorem structuralRoot_coefficient_zero {k : ℕ} {H : HistoryTree k} (D : Trial)
    (h : PositiveRootMeets H) : addressCoefficient D H.skeleton (.inl 0) = 0 := by
  have hd := root_degree_one H.skeleton (positive_skeleton h)
  simp [addressCoefficient, legalChoice, hd]

private theorem paid_address_positive {D : Trial} {k : ℕ} {H : HistoryTree k}
    (positive : PositiveRootMeets H) (b : AddressChoice H.vertices)
    (hpay : addressCoefficient D H.skeleton b ≠ 0)
    (hRank : ∀ w ∈ choiceRanks b, freeQuantile D w ≠ 0) :
    0 < (choiceAddress D H.skeleton b).2 := by
  apply lt_of_le_of_ne bot_le
  intro he
  cases b with
  | inl i =>
    have hi : H.skeleton.level i = 0 := he.symm
    obtain rfl := level_zero_vertex H.skeleton hi
    exact hpay (structuralRoot_coefficient_zero D positive)
  | inr p =>
    exact hRank p.2 (by simp [choiceRanks]) he.symm

set_option maxHeartbeats 1000000 in

theorem positiveRootMeets_after_within {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (hk : 0 < k)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (hpay : u.coefficient D H.skeleton ≠ 0) (positive : PositiveRootMeets H)
    (hRank : ∀ w ∈ u.creationRanks, freeQuantile D w ≠ 0) :
    PositiveRootMeets (u.apply A).after := by
  let B := u.apply A
  have hTree := positive_skeleton positive
  have leaf (i : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
      (bp : 0 < (choiceAddress D H.skeleton b).2) :
      0 < addressMeet H.skeleton (H.skeleton.terminal i,1) (choiceAddress D H.skeleton b) :=
    root_meet_pos H.skeleton hTree (terminalTop_legal H.skeleton i)
      (reservedLegalChoice_addressV9 D H.skeleton b hb) one_ne_zero bp.ne'
  have contacts (i : Fin k) : let C := nativeThermalMoveContacts (D := D) H i u
      0 < C.first ∧ 0 < C.second ∧ 0 < C.fork := by
    cases u with
    | oldPair a b _ => exact ⟨positive i a,positive i b,positive a b⟩
    | oldFresh a b =>
      have hb := paid_address_positive positive b
        (fun h => hpay (by simp [WithinMove.coefficient,h])) hRank
      exact ⟨positive i a,leaf i b hu hb,leaf a b hu hb⟩
    | separate b c =>
      have hb := paid_address_positive positive b
        (fun h => hpay (by simp [WithinMove.coefficient,h]))
        (fun w hw => hRank w (List.mem_append_left _ hw))
      have hc := paid_address_positive positive c
        (fun h => hpay (by simp [WithinMove.coefficient,h]))
        (fun w hw => hRank w (List.mem_append_right _ hw))
      exact ⟨leaf i b hu.1 hb,leaf i c hu.2 hc,root_meet_pos H.skeleton hTree
        (reservedLegalChoice_addressV9 D H.skeleton b hu.1)
        (reservedLegalChoice_addressV9 D H.skeleton c hu.2) hb.ne' hc.ne'⟩
    | same b =>
      have hb := paid_address_positive positive b
        (fun h => hpay (by simp [WithinMove.coefficient,h])) hRank
      exact ⟨leaf i b hu hb,leaf i b hu hb,hb⟩
    | branch b w =>
      have hb := paid_address_positive positive b
        (fun h => hpay (by simp [WithinMove.coefficient,h]))
        (fun r hr => hRank r (List.mem_append_left _ hr))
      exact ⟨leaf i b hu.1 hb,leaf i b hu.1 hb,hb.trans hu.2.2⟩
  have originalFirst (i : Fin k) : 0 < pairMeet B.after.original (B.keep.spin i,B.first) := by
    have e : pairMeet B.after.original (B.keep.spin i,B.first) =
        (nativeThermalMoveContacts (D := D) H i u).first :=
      congrArg NativeThermalContacts.first (readNativeThermalContacts_eq_move A geo u hu i)
    rw [e]
    exact (contacts i).1
  have originalSecond (i : Fin k) : 0 < pairMeet B.after.original (B.keep.spin i,B.second) := by
    have e : pairMeet B.after.original (B.keep.spin i,B.second) =
        (nativeThermalMoveContacts (D := D) H i u).second :=
      congrArg NativeThermalContacts.second (readNativeThermalContacts_eq_move A geo u hu i)
    rw [e]
    exact (contacts i).2.1
  have fresh : 0 < pairMeet B.after.original (B.first,B.second) := by
    have e : pairMeet B.after.original (B.first,B.second) =
        (nativeThermalMoveContacts (D := D) H ⟨0,hk⟩ u).fork :=
      congrArg NativeThermalContacts.fork (readNativeThermalContacts_eq_move A geo u hu ⟨0,hk⟩)
    rw [e]
    exact (contacts ⟨0,hk⟩).2.2
  have flip (i j : Fin B.arity) (h : 0 < pairMeet B.after.original (i,j)) :
      0 < pairMeet B.after.original (j,i) :=
    (show pairMeet B.after.original (i,j) = pairMeet B.after.original (j,i) from
      Marked.meetLevel_commV3 _ _ _ _) ▸ h
  have self (i : Fin B.arity) : 0 < pairMeet B.after.original (i,i) := by
    rw [pairMeet, meetLevel, observationCommonLevel_self, B.after.original.schedule.2.1]
    exact zero_lt_one
  intro i j
  rcases B.exhaustive i with ⟨i,rfl⟩ | rfl | rfl <;>
    rcases B.exhaustive j with ⟨j,rfl⟩ | rfl | rfl
  · rw [pairMeet_keepAppend]
    exact positive i j
  · exact originalFirst i
  · exact originalSecond i
  · exact flip _ _ (originalFirst j)
  · exact self _
  · exact fresh
  · exact flip _ _ (originalSecond j)
  · exact flip _ _ fresh
  · exact self _

theorem first_zero_pair_rank {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (hk : 0 < k)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (hpay : u.coefficient D H.skeleton ≠ 0) (positive : PositiveRootMeets H)
    (zeroPair : HasOldMeet (u.apply A).after 0) : ∃ w ∈ u.creationRanks, freeQuantile D w = 0 := by
  by_contra noRank
  have retained := positiveRootMeets_after_within A geo hk u hu hpay positive
    (fun w hw he => noRank ⟨w,hw,he⟩)
  obtain ⟨i,j,hij⟩ := zeroPair
  exact (retained i j).ne' hij

theorem zero_pair_three_moves_rank {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geoA : CanonicalAppendGeometry A) (hk : 0 < k)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (pu : u.coefficient D H.skeleton ≠ 0)
    (B : AddressedSource D (u.apply A).after) (geoB : CanonicalAppendGeometry B)
    (v : WithinMove (u.apply A).after.vertices (u.apply A).arity)
    (hv : legalMove D (u.apply A).after.skeleton v)
    (pv : v.coefficient D (u.apply A).after.skeleton ≠ 0)
    (C : AddressedSource D (v.apply B).after) (geoC : CanonicalAppendGeometry C)
    (w : WithinMove (v.apply B).after.vertices (v.apply B).arity)
    (hw : legalMove D (v.apply B).after.skeleton w)
    (pw : w.coefficient D (v.apply B).after.skeleton ≠ 0)
    (positive : PositiveRootMeets H) (zeroPair : HasOldMeet (w.apply C).after 0) :
    ∃ r ∈ u.creationRanks ++ v.creationRanks ++ w.creationRanks, freeQuantile D r = 0 := by
  by_contra noRank
  have hU := positiveRootMeets_after_within A geoA hk u hu pu positive (fun r hr he =>
    noRank ⟨r,List.mem_append_left _ (List.mem_append_left _ hr),he⟩)
  have hV := positiveRootMeets_after_within B geoB (Nat.zero_lt_of_lt (u.apply A).first.isLt) v hv pv hU
    (fun r hr he => noRank ⟨r,List.mem_append_left _ (List.mem_append_right _ hr),he⟩)
  have hW := positiveRootMeets_after_within C geoC (Nat.zero_lt_of_lt (v.apply B).first.isLt) w hw pw hV
    (fun r hr he => noRank ⟨r,List.mem_append_right _ hr,he⟩)
  obtain ⟨i,j,hij⟩ := zeroPair
  exact (hW i j).ne' hij

theorem oldMeet_paid_rank_two_predecessors {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geoA : CanonicalAppendGeometry A) (hk : 0 < k)
    (u : WithinMove H.vertices k) (hu : legalMove D H.skeleton u)
    (pu : u.coefficient D H.skeleton ≠ 0)
    (B : AddressedSource D (u.apply A).after) (geoB : CanonicalAppendGeometry B)
    (v : WithinMove (u.apply A).after.vertices (u.apply A).arity)
    (hv : legalMove D (u.apply A).after.skeleton v)
    (pv : v.coefficient D (u.apply A).after.skeleton ≠ 0)
    (positive : PositiveRootMeets H) {z : Level} (hz : z < 1)
    (noBase : 0 < z → ¬ ∃ i, H.skeleton.level i = z)
    (old : HasOldMeet (v.apply B).after z) :
    ∃ r ∈ u.creationRanks ++ v.creationRanks, freeQuantile D r = z := by
  rcases (show 0 ≤ z by exact bot_le).lt_or_eq with hz₀ | hEq
  · obtain ⟨i,hi⟩ := oldMeet_has_vertex old
    rcases within_level_provenance B geoB v hv i (hi.trans_ne hz.ne) with ⟨j,hj⟩ | ⟨w,hw,he⟩
    · have hJ := hj.trans hi
      rcases within_level_provenance A geoA u hu j (hJ.trans_ne hz.ne) with ⟨l,hl⟩ | ⟨w,hw,he⟩
      · exact (noBase hz₀ ⟨l,hl.trans hJ⟩).elim
      · exact ⟨w,List.mem_append_left _ hw,he.trans hJ⟩
    · exact ⟨w,List.mem_append_right _ hw,he.trans hi⟩
  · subst z
    by_contra none
    have hU := positiveRootMeets_after_within A geoA hk u hu pu positive (fun r hr he =>
      none ⟨r,List.mem_append_left _ hr,he⟩)
    obtain ⟨r,hr,he⟩ := first_zero_pair_rank B geoB (Nat.zero_lt_of_lt (u.apply A).first.isLt)
      v hv pv hU old
    exact none ⟨r,List.mem_append_right _ hr,he⟩

theorem protected_positiveRootMeets {H : HistoryTree 4} {p q : Level}
    (shape : IsProtectedOriginal p q H.original) (hp : 0 < p) (hq : 0 < q) : PositiveRootMeets H := by
  obtain ⟨_,e⟩ := shape
  intro i j
  rw [e]
  fin_cases i <;> fin_cases j <;> first | exact hp | exact hq | exact zero_lt_one

theorem singleFork_positiveRootMeets {H : HistoryTree 2} {p : Level}
    (shape : IsSingleForkOriginal p H.original) (hp : 0 < p) : PositiveRootMeets H := by
  obtain ⟨_,e⟩ := shape
  intro i j
  rw [e]
  fin_cases i <;> fin_cases j <;> first | exact hp | exact zero_lt_one

theorem independent_positiveRootMeets {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (w : ℝ)
    (hw : w ∈ Ioo 0 (1-D.s)) (positive : 0 < freeQuantile D w) :
    PositiveRootMeets (A.independent w) := by
  let J := A.independent w
  have eq : pairMeet J.original (0,1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans
      (geo.2.2.2.2.2 w hw).choose_spec.2.1
  have rev : pairMeet J.original (1,0) = freeQuantile D w :=
    (show pairMeet J.original (1,0) = pairMeet J.original (0,1) from Marked.meetLevel_commV3 _ _ _ _).trans eq
  have own (i : Fin 2) : 0 < pairMeet J.original (i,i) := by
    rw [pairMeet,meetLevel,observationCommonLevel_self,J.original.schedule.2.1]
    exact zero_lt_one
  intro i j
  fin_cases i <;> fin_cases j
  · exact own 0
  · exact eq.symm ▸ positive
  · exact rev.symm ▸ positive
  · exact own 1

end SKUpper.Route.MarkedHeat.ThirdNative
