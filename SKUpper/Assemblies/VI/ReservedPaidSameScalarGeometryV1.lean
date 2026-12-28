module
public import SKUpper.Assemblies.VI.ReservedPaidSameScalarReadoutV1
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

@[expose] public section
noncomputable section
open FourPapersCommon Set
open scoped Classical

namespace SKUpper.Route

open Marked.FiveScore

set_option maxHeartbeats 2400000

abbrev paidSameFirstMoveV1 {D : Trial} (A : ConnectedAppends D 4) : A.FirstChoice :=
  .oldPair 0 1 (by decide)

abbrev paidSameSecondMoveV1 {D : Trial} (A : ConnectedAppends D 4) (w : ℝ) :
    A.SecondChoice (paidSameFirstMoveV1 A) :=
  let U := (paidSameFirstMoveV1 A).apply A.first
  .same (.inr (U.after.skeleton.terminal (U.keep.spin 0),w))

private def paidSameNames : Fin 6 ≃ Fin 4 ⊕ Bool where
  toFun i := if h : i.val < 4 then .inl ⟨i.val,h⟩ else .inr (decide (i.val = 5))
  invFun
    | .inl i => ⟨i.val,by omega⟩
    | .inr false => 4
    | .inr true => 5
  left_inv i := by fin_cases i <;> decide
  right_inv i := by
    rcases i with i | i
    · fin_cases i <;> decide
    · cases i <;> decide

private def protectedMeetTable (q p : Level) (i j : Fin 4) : Level :=
  if i = j then 1 else if i.val < 2 ∧ j.val < 2 then p else q

private theorem protectedMeet_eq_table {D : Trial} {q p : Level}
    (A : protectedAppendsChoice D p q) (i j : Fin 4) :
    pairMeet A.val.base.original (i,j) = protectedMeetTable q p i j := by
  obtain ⟨_,hG⟩ := A.property.1
  rw [hG]
  fin_cases i <;> fin_cases j <;> rfl

private theorem same_paid_terminal_contacts {D : Trial} {q p : Level}
    (A : protectedAppendsChoice D p q) (hqp : q ≤ p) (hp : p < 1) (w : ℝ) :
    let U := (paidSameFirstMoveV1 A.val).apply A.val.first
    let T := U.after.skeleton
    let a := (T.terminal (U.keep.spin 0), freeQuantile D w)
    ∀ i : Fin 4,
      addressMeet T (T.terminal (U.keep.spin i),1) a =
          (if i = 0 then freeQuantile D w else if i = 1 then p else q) ∧
      addressMeet T a (T.terminal (U.keep.spin i),1) =
          (if i = 0 then freeQuantile D w else if i = 1 then p else q) := by
  intro U T a i
  by_cases hi : i = 0
  · subst i
    change (if _ then _ else _) = _ ∧ (if _ then _ else _) = _
    simp only [show a.1 = T.terminal (U.keep.spin 0) from rfl, ite_true]
    exact ⟨min_eq_right (freeQuantile D w).property.2, min_eq_left (freeQuantile D w).property.2⟩
  · have he : pairMeet U.after.original (U.keep.spin i,U.keep.spin 0) =
        protectedMeetTable q p i 0 :=
      (pairMeet_keep U i 0).trans (protectedMeet_eq_table A i 0)
    have hr : pairMeet U.after.original (U.keep.spin 0,U.keep.spin i) =
        protectedMeetTable q p 0 i :=
      (pairMeet_keep U 0 i).trans (protectedMeet_eq_table A 0 i)
    have h_lt : pairMeet U.after.original (U.keep.spin i,U.keep.spin 0) < 1 := by
      rw [he]
      unfold protectedMeetTable
      rw [ite_eq_right hi]
      split_ifs
      · exact hp
      · exact hqp.trans_lt hp
    let u := T.terminal (U.keep.spin i)
    let v := T.terminal (U.keep.spin 0)
    have hmeet : addressMeet T (u,1) (v,1) =
        pairMeet U.after.original (U.keep.spin i,U.keep.spin 0) :=
      (sameOriginalTerminal_of_contraction _ _ T U.after.original ⟨U.after.contraction⟩ _ _).symm
    have hmeetr : addressMeet T (v,1) (u,1) =
        pairMeet U.after.original (U.keep.spin 0,U.keep.spin i) :=
      (sameOriginalTerminal_of_contraction _ _ T U.after.original ⟨U.after.contraction⟩ _ _).symm
    have ne : u ≠ v := by
      intro h
      have hone : addressMeet T (u,1) (v,1) = 1 := by rw [h]; simp [addressMeet]
      rw [hmeet] at hone
      exact h_lt.ne hone
    have hL : ¬ onAncestry T u v := terminal_not_ancestor T (T.ends _) ne
    have hR : ¬ onAncestry T v u := terminal_not_ancestor T (T.ends _) ne.symm
    change addressMeet T (u,1) (v,freeQuantile D w) = _ ∧
      addressMeet T (v,freeQuantile D w) (u,1) = _
    have a₁ : addressMeet T (u,1) (v,freeQuantile D w) = addressMeet T (u,1) (v,1) := by
      simp only [addressMeet, ne, hL, hR, ite_false]
    have a₂ : addressMeet T (v,freeQuantile D w) (u,1) = addressMeet T (v,1) (u,1) := by
      simp only [addressMeet, ne.symm, hL, hR, ite_false]
    rw [a₁,a₂,hmeet,hmeetr,he,hr]
    fin_cases i <;> simp_all [protectedMeetTable]

private theorem pairMeet_selfV1 {k : ℕ} (G : OriginalTree k) (i : Fin k) :
    pairMeet G (i,i) = 1 := by
  rw [pairMeet, meetLevel, commonIndex_selfV5, G.schedule.2.1]

theorem reservedPaidSame_actual_rolesV1
    {D : Trial} {q p : Level} (A : protectedAppendsChoice D p q) (hqp : q ≤ p) (hp : p < 1)
    (w : ℝ) (hpu : p ≤ freeQuantile D w)
    (legal :
      let U := (paidSameFirstMoveV1 A.val).apply A.val.first
      legalChoice D U.after.skeleton (.inr (U.after.skeleton.terminal (U.keep.spin 0),w))) :
    let X := A.val.summand (paidSameFirstMoveV1 A.val) (paidSameSecondMoveV1 A.val w)
    ∃ e : Fin 6 ≃ Fin X.arity, X.original 0 = e 0 ∧ X.original 1 = e 1 ∧
      X.first = (e 0,e 1) ∧ X.second = (e 4,e 5) ∧
      ∀ i j, pairMeet X.history.original (e i,e j) =
        pairMeet (paidSameOriginalV1 q p (freeQuantile D w) hqp hpu) (i,j) := by
  let a := paidSameFirstMoveV1 A.val
  let b := paidSameSecondMoveV1 A.val w
  let U := a.apply A.val.first
  let V := b.apply (A.val.second a)
  let T := U.after.skeleton
  let r := (T.terminal (U.keep.spin 0), freeQuantile D w)
  let old := V.keep.spin ∘ U.keep.spin
  let X := A.val.summand a b
  let G := X.history.original
  have initial := A.val.firstGeometry.1 0 1 (by decide)
  have valid : legalChoice D T (.inr (T.terminal (U.keep.spin 0),w)) := legal
  obtain ⟨j,hPlaced,f₁,f₂,hDistinct,_,_⟩ :=
    (A.val.secondGeometry a).2.2.2.1 (.inr (T.terminal (U.keep.spin 0),w)) valid
  have placed : Located V r j := hPlaced
  have leg : legalAddress T r := valid.2
  have e₀ : U.first = U.keep.spin 0 := initial.1
  have e₁ : U.second = U.keep.spin 1 := initial.2.1
  have ontoU : Function.Surjective U.keep.spin := by
    intro i
    rcases U.exhaustive i with ⟨j,hj⟩ | hi | hi
    · exact ⟨j,hj⟩
    · exact ⟨0,e₀.symm.trans hi.symm⟩
    · exact ⟨1,e₁.symm.trans hi.symm⟩
  let named : Fin 4 ⊕ Bool → Fin V.arity := fun l =>
    match l with
    | .inl i => old i
    | .inr false => V.first
    | .inr true => V.second
  have inj : Function.Injective named := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (U.keep.spin_injective (V.keep.spin_injective h))
    · cases j
      · exact (f₁.1 _ h).elim
      · exact (f₂.1 _ h).elim
    · cases i
      · exact (f₁.1 _ h.symm).elim
      · exact (f₂.1 _ h.symm).elim
    · cases i <;> cases j
      · rfl
      · exact (V.distinct h).elim
      · exact (V.distinct h.symm).elim
      · rfl
  have onto : Function.Surjective named := by
    intro i
    rcases V.exhaustive i with ⟨j,hj⟩ | hi | hi
    · obtain ⟨l,rfl⟩ := ontoU j
      exact ⟨Sum.inl l,hj⟩
    · exact ⟨Sum.inr false,hi.symm⟩
    · exact ⟨Sum.inr true,hi.symm⟩
  let e := paidSameNames.trans (Equiv.ofBijective named ⟨inj,onto⟩)
  have oldMeet (i j : Fin 4) :
      pairMeet G (old i,old j) = protectedMeetTable q p i j :=
    (pairMeet_keep V _ _).trans ((pairMeet_keep U _ _).trans (protectedMeet_eq_table A i j))
  have contact := same_paid_terminal_contacts A hqp hp w
  let cost := fun i : Fin 4 => if i = 0 then freeQuantile D w else if i = 1 then p else q
  have oneFresh (l : Fin V.arity) (f : FreshExit V j l) (i : Fin 4) :
      pairMeet G (old i,l) = cost i ∧ pairMeet G (l,old i) = cost i := by
    have h := oldExit_contacts V leg placed f (U.keep.spin i)
    constructor
    · exact (nativeMeet_eq_vertexMeet V.after _ _).trans (h.1.trans (contact i).1)
    · exact (nativeMeet_eq_vertexMeet V.after _ _).trans (h.2.trans (contact i).2)
  have first := oneFresh V.first f₁
  have second := oneFresh V.second f₂
  have atLevel : V.after.skeleton.level j = freeQuantile D w :=
    (congrArg Prod.snd placed).symm.trans (V.keep.same_time r leg)
  have both : pairMeet G (V.first,V.second) = freeQuantile D w := by
    change meetLevel V.after.original.level (V.after.original.labels V.first)
      (V.after.original.labels V.second) = freeQuantile D w
    rw [nativeMeet_eq_vertexMeet, twoFresh_vertexMeet V f₁ f₂ hDistinct]
    change addressMeet V.after.skeleton
      (j,V.after.skeleton.level j) (j,V.after.skeleton.level j) = freeQuantile D w
    unfold addressMeet
    rw [ite_eq_left rfl,min_self,atLevel]
  have both' : pairMeet G (V.second,V.first) = freeQuantile D w := by
    rw [pairMeet, nativeMeet_eq_vertexMeet, vertexMeet_swap, ← nativeMeet_eq_vertexMeet]
    exact both
  refine ⟨e,rfl,rfl,Prod.ext (congrArg V.keep.spin e₀) (congrArg V.keep.spin e₁),rfl,?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact oldMeet _ _
    | exact (first _).1
    | exact (first _).2
    | exact (second _).1
    | exact (second _).2
    | exact both
    | exact both'
    | exact pairMeet_selfV1 _ _

theorem reservedPaidSameActualBlock_rankVariationV1
    {D : Trial} (hRow : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {q p : Level} (A : protectedAppendsChoice D p q) (hqp : q ≤ p) (hp : p < 1)
    (cell : Set ℝ) (hpu : ∀ w ∈ cell, p ≤ freeQuantile D w)
    (legal : ∀ w ∈ cell,
      let U := (paidSameFirstMoveV1 A.val).apply A.val.first
      legalChoice D U.after.skeleton (.inr (U.after.skeleton.terminal (U.keep.spin 0),w)))
    (B : Finset (Fin 3)) :
    eVariationOn (fun w => scalarPairMoment D
      (A.val.summand (paidSameFirstMoveV1 A.val) (paidSameSecondMoveV1 A.val w)) 0 1 B) cell ≤ 6 := by
  exact reservedPaidSameBlock_rankVariationV1 D hRow clock zero one hqp cell
    (fun _ => A.val.base)
    (fun w => A.val.summand (paidSameFirstMoveV1 A.val) (paidSameSecondMoveV1 A.val w))
    hpu (fun w hw => reservedPaidSame_actual_rolesV1 A hqp hp w (hpu w hw) (legal w hw)) B

end SKUpper.Route
