module
public import SKUpper.Assemblies.III.RouteSingleSeparatePlacementGeometry
public import SKUpper.Route.TaggedTiedFourVertexPartition
import all SKUpper.Route.TaggedMixedChildPlacement
import all SKUpper.Assemblies.III.RouteSingleSeparatePlacementGeometry
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route.SingleSeparatePlacement

open private taggedCutPairs_mem taggedCutPartSet_some taggedInCutPart_unique
  from SKUpper.Route.TaggedMixedChildPlacement
open private SingleSeparatePlacement.pairMeet_self from SKUpper.Assemblies.III.RouteSingleSeparatePlacementGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section Buckets

variable {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
  {q : Fin (H.vertices+1)} (R : SingleFirstSeparateChildRoster H.skeleton q)
  (E : Fin 2 → Endpoint D H V) (s : Fin 2 → Option (Fin (H.vertices+1)))

def occurrenceLabels : List (Fin V.arity) :=
  (List.ofFn fun j : Fin k => V.keep.spin j) ++ [(E 0).label,(E 1).label]

theorem mem_occurrenceLabels (l : Fin V.arity) :
    l ∈ occurrenceLabels E ↔ ∃ r, roleLabel E r = l := by
  unfold occurrenceLabels
  rw [List.mem_append,List.mem_ofFn]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (⟨j,hj⟩ | h | h)
    · exact ⟨.inl j,hj⟩
    · exact ⟨.inr 0,h.symm⟩
    · exact ⟨.inr 1,h.symm⟩
  · rintro ⟨j,hj⟩
    cases j with
    | inl j => exact .inl ⟨j,hj⟩
    | inr j =>
      fin_cases j
      · exact .inr (.inl hj.symm)
      · exact .inr (.inr hj.symm)

def occurrenceKey (l : Fin V.arity) : Fin (H.vertices+1) ⊕ Fin 2 :=
  if h : ∃ r, roleLabel E r = l then roleKey R s h.choose else .inr 0

theorem occurrenceKey_role (contacts : ∀ i j, roleKey R s i = roleKey R s j ↔
      H.skeleton.level q < pairMeet V.after.original (roleLabel E i,roleLabel E j))
    (interior : H.skeleton.level q < 1) (r : Role k) :
    occurrenceKey R E s (roleLabel E r) = roleKey R s r := by
  have h : ∃ j, roleLabel E j = roleLabel E r := ⟨r,rfl⟩
  rw [occurrenceKey,dite_eq_left h]
  apply (contacts _ _).2
  rw [h.choose_spec,pairMeet_self]
  exact interior

private theorem owner_eq_iff {i : Fin (H.vertices+1)} (hi : i ∈ taggedVertexChildren H.skeleton q) (j : Fin k) :
    (R.owner j).val = i ↔ j ∈ (R.C i).labels := by
  rw [← R.attached i hi j]
  refine ⟨fun e => e ▸ R.reaches j,fun h => ?_⟩
  have a : some (R.owner j).val ∈ taggedCutPartSet H.skeleton q :=
    (taggedCutPartSet_some _ _ _).mpr (R.owner j).property
  have b : some i ∈ taggedCutPartSet H.skeleton q := (taggedCutPartSet_some _ _ _).mpr hi
  have h' : taggedInCutPart H.skeleton q (some i) (H.skeleton.terminal j,1) := h
  have hOld : taggedInCutPart H.skeleton q (some (R.owner j).val) (H.skeleton.terminal j,1) := R.reaches j
  exact Option.some.inj (taggedInCutPart_unique _ _ a b hOld h')

private theorem childLabels_nodup (i : Fin (H.vertices+1)) (hi : i ∈ taggedVertexChildren H.skeleton q) :
    (R.C i).labels.Nodup := by
  have fit := R.fits i hi
  cases h : R.C i with
  | empty => simp [SingleSeparateChild.labels]
  | one l => simp [SingleSeparateChild.labels]
  | two l r =>
    rw [h] at fit
    have hlr : l ≠ r := fun e => fit.distinct (congrArg H.skeleton.terminal e)
    simp [SingleSeparateChild.labels,hlr]

theorem continuingBucket_perm (contacts : ∀ i j, roleKey R s i = roleKey R s j ↔
      H.skeleton.level q < pairMeet V.after.original (roleLabel E i,roleLabel E j))
    (interior : H.skeleton.level q < 1)
    (i : Fin (H.vertices+1)) (hi : i ∈ taggedVertexChildren H.skeleton q) :
    ((occurrenceLabels E).filter (fun l => decide (occurrenceKey R E s l = .inl i))).Perm
      (((R.C i).labels.map V.keep.spin) ++
        (if s 0 = some i then [(E 0).label] else []) ++ (if s 1 = some i then [(E 1).label] else [])) := by
  let f (l : Fin V.arity) := decide (occurrenceKey R E s l = .inl i)
  have oldKey (j : Fin k) : occurrenceKey R E s (V.keep.spin j) = .inl i ↔ j ∈ (R.C i).labels := by
    rw [show V.keep.spin j = roleLabel E (.inl j) from rfl,
      occurrenceKey_role R E s contacts interior]
    simpa only [roleKey,Sum.inl.injEq] using owner_eq_iff R hi j
  have newKey (r : Fin 2) : occurrenceKey R E s (E r).label = .inl i ↔ s r = some i := by
    rw [show (E r).label = roleLabel E (.inr r) from rfl,occurrenceKey_role R E s contacts interior]
    cases h : s r <;> simp [roleKey,placementKey,h]
  have rest : ((List.ofFn V.keep.spin).filter f).Perm ((R.C i).labels.map V.keep.spin) := by
    have nl := (List.nodup_ofFn_ofInjective V.keep.spin_injective).filter f
    have nr := List.Nodup.map V.keep.spin_injective (childLabels_nodup R i hi)
    apply (List.perm_ext_iff_of_nodup nl nr).2
    intro l
    simp only [List.mem_filter,List.mem_ofFn,List.mem_map,f,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j,rfl⟩,h⟩
      exact ⟨j,(oldKey j).mp h,rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨⟨j,rfl⟩,(oldKey j).mpr h⟩
  unfold occurrenceLabels
  rw [List.filter_append]
  have extra :
      [(E 0).label,(E 1).label].filter f =
        (if s 0 = some i then [(E 0).label] else []) ++ (if s 1 = some i then [(E 1).label] else []) := by
    by_cases a : s 0 = some i <;> by_cases b : s 1 = some i <;> simp [f,newKey,a,b]
  rw [extra,← List.append_assoc]
  exact (rest.append_right _).append_right _

theorem offChildrenBucket_nil (contacts : ∀ i j, roleKey R s i = roleKey R s j ↔
      H.skeleton.level q < pairMeet V.after.original (roleLabel E i,roleLabel E j))
    (interior : H.skeleton.level q < 1)
    (hp : (s 0,s 1) ∈ taggedCutPairs H.skeleton q)
    (i : Fin (H.vertices+1)) (hi : i ∉ taggedVertexChildren H.skeleton q) :
    (occurrenceLabels E).filter (fun l => decide (occurrenceKey R E s l = .inl i)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro l hl
  obtain ⟨r,rfl⟩ := (mem_occurrenceLabels E l).mp hl
  rw [occurrenceKey_role R E s contacts interior r]
  simp only [decide_eq_true_eq]
  cases r with
  | inl j =>
    intro h
    exact hi (Sum.inl.inj h ▸ (R.owner j).property)
  | inr r =>
    have hPart (r : Fin 2) : s r ∈ taggedCutPartSet H.skeleton q := by
      have p := (taggedCutPairs_mem _ _ _).mp hp
      fin_cases r
      · exact p.1
      · exact p.2.1
    have hs := hPart r
    cases h : s r with
    | none => simp [roleKey,placementKey,h]
    | some j =>
      rw [h] at hs
      intro eq
      have hj : j = i := Sum.inl.inj (show Sum.inl j = Sum.inl i by
        simpa only [roleKey,h,placementKey] using eq)
      exact hi (hj ▸ (taggedCutPartSet_some _ _ _).mp hs)

theorem birthBucket_eq (contacts : ∀ i j, roleKey R s i = roleKey R s j ↔
      H.skeleton.level q < pairMeet V.after.original (roleLabel E i,roleLabel E j))
    (interior : H.skeleton.level q < 1) (r : Fin 2) :
    (occurrenceLabels E).filter (fun l => decide (occurrenceKey R E s l = .inr r)) =
      if s r = none then [(E r).label] else [] := by
  let f (l : Fin V.arity) := decide (occurrenceKey R E s l = .inr r)
  have noOld : (List.ofFn V.keep.spin).filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    rw [show V.keep.spin j = roleLabel E (.inl j) from rfl]
    simp [f,occurrenceKey_role R E s contacts interior,roleKey]
  have new (i : Fin 2) : f (E i).label = decide (s i = none ∧ i = r) := by
    change decide (occurrenceKey R E s (roleLabel E (.inr i)) = .inr r) = _
    rw [occurrenceKey_role R E s contacts interior]
    cases eq : s i <;> simp [roleKey,placementKey,eq]
  rw [occurrenceLabels,List.filter_append,show _ = [] from noOld,List.nil_append]
  change List.filter f [(E 0).label,(E 1).label] = _
  fin_cases r <;> simp [List.filter_cons,new]

end Buckets

theorem firstFour_perm {D : Trial} {H : HistoryTree 2}
    {S : AddressedSource D H} (geom : CanonicalAppendGeometry S)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
    (hc : legalChoice D H.skeleton c) :
    let U := S.separate b c
    [U.keep.spin 0,U.keep.spin 1,U.first,U.second].Perm (List.ofFn (fun j : Fin U.arity => j)) := by
  intro U
  obtain ⟨i,j,_,_,h₀,h₁,_,_,_⟩ := geom.2.2.1 b c hb hc
  have nl : [U.keep.spin 0,U.keep.spin 1,U.first,U.second].Nodup := by
    have old : U.keep.spin 0 ≠ U.keep.spin 1 := U.keep.spin_injective.ne (by decide)
    have a (r : Fin 2) : U.keep.spin r ≠ U.first := h₀.1 r
    have b (r : Fin 2) : U.keep.spin r ≠ U.second := h₁.1 r
    simp [old,a,b,U.distinct]
  apply (List.perm_ext_iff_of_nodup nl (List.nodup_ofFn_ofInjective Function.injective_id)).2
  intro t
  have mem : t ∈ List.ofFn (fun j : Fin U.arity => j) := List.mem_ofFn.mpr ⟨t,rfl⟩
  refine ⟨fun _ => mem,fun _ => ?_⟩
  rcases U.exhaustive t with ⟨r,rfl⟩ | rfl | rfl
  · fin_cases r <;> simp
  · simp
  · simp

end SKUpper.Route.SingleSeparatePlacement
