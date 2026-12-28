module
public import SKUpper.Assemblies.VI.ReservedProtectedStrictRelabelV10
public import SKUpper.Marked.GenealogyProtected
import all SKUpper.Marked.GenealogyProtected

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace SKUpper
open ProtectedGenealogy

namespace ReservedMoveTransportV6

def transV10 {D : Trial} {k l m : ℕ} {H : HistoryTree k} {I : HistoryTree l} {J : HistoryTree m}
    (M : ReservedMoveTransportV6 D H I) (N : ReservedMoveTransportV6 D I J) :
    ReservedMoveTransportV6 D H J where
  name := M.name.trans N.name
  rank := N.rank ∘ M.rank
  measurableRank := N.measurableRank.comp M.measurableRank
  rankLaw := by rw [← Measure.map_map N.measurableRank M.measurableRank, M.rankLaw, N.rankLaw]
  levels := by
    have levels := ae_of_ae_map M.measurableRank.aemeasurable (M.rankLaw.symm ▸ N.levels)
    filter_upwards [M.levels,levels] with x hm hn
    exact hm.trans hn

end ReservedMoveTransportV6

def reservedProtectedStrictBaseV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    HistoryTree 4 := strictHistory protectedLabels hq hqp hp

theorem reservedProtectedStrictBase_terminal_valV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i : Fin 4) : ((reservedProtectedStrictBaseV10 hq hqp hp).skeleton.terminal i).val = i.val + 3 := by
  fin_cases i <;> rfl

theorem reservedProtectedStrictBase_lateParentV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    (reservedProtectedStrictBaseV10 hq hqp hp).skeleton.parent 2 = 1 := by
  change strictPlan.parent (2 : Fin 7) = 1
  rfl

theorem reservedProtectedStrictBase_earlyParentV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    (reservedProtectedStrictBaseV10 hq hqp hp).skeleton.parent 1 = 0 := by
  change strictPlan.parent (1 : Fin 7) = 0
  rfl

theorem reservedProtectedStrictBase_levelsV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    (reservedProtectedStrictBaseV10 hq hqp hp).skeleton.level 1 = q ∧
      (reservedProtectedStrictBaseV10 hq hqp hp).skeleton.level 2 = p := by
  exact ⟨rfl,rfl⟩

theorem reservedProtectedStrictBase_sideParentsV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (j : Fin 2) :
    let T := (reservedProtectedStrictBaseV10 hq hqp hp).skeleton
    T.parent (T.terminal (protectedStrictLeftSpinV10 j)) = 2 ∧
      T.parent (T.terminal (protectedStrictRightSpinV10 j)) = 1 := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

def reservedProtectedStrictBaseReducedV10 {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    ReservedStrictReducedV10 (reservedProtectedStrictBaseV10 hq hqp hp).skeleton p q where
  early := 1
  late := 2
  sides j := (reservedProtectedStrictBaseV10 hq hqp hp).skeleton.terminal (protectedStrictRightSpinV10 j)
  earlyLevel := (reservedProtectedStrictBase_levelsV10 hq hqp hp).1
  lateLevel := (reservedProtectedStrictBase_levelsV10 hq hqp hp).2
  earlyParent := reservedProtectedStrictBase_earlyParentV10 hq hqp hp
  lateParent := reservedProtectedStrictBase_lateParentV10 hq hqp hp
  terminalInjective := by
    intro i j same
    have eq := congrArg Fin.val same
    rw [reservedProtectedStrictBase_terminal_valV10, reservedProtectedStrictBase_terminal_valV10] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  leftParents j := (reservedProtectedStrictBase_sideParentsV10 hq hqp hp j).1
  sideParents j := (reservedProtectedStrictBase_sideParentsV10 hq hqp hp j).2
  rightCases := fun _ => Or.inl rfl
  sideInjective := by
    intro i j same
    have eq := congrArg Fin.val same
    change ((reservedProtectedStrictBaseV10 hq hqp hp).skeleton.terminal (protectedStrictRightSpinV10 i)).val =
      ((reservedProtectedStrictBaseV10 hq hqp hp).skeleton.terminal (protectedStrictRightSpinV10 j)).val at eq
    rw [reservedProtectedStrictBase_terminal_valV10, reservedProtectedStrictBase_terminal_valV10] at eq
    exact ReservedStrictReducedV10.right_injective (Fin.ext (Nat.add_right_cancel eq))
  side_ne_late := by
    intro j h
    have e := congrArg Fin.val h
    change ((reservedProtectedStrictBaseV10 hq hqp hp).skeleton.terminal (protectedStrictRightSpinV10 j)).val = 2 at e
    rw [reservedProtectedStrictBase_terminal_valV10] at e
    omega
  cover := by
    intro i
    change Fin 7 at i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3,rfl⟩)))

structure ReservedStrictReferenceV10 (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) where
  history : HistoryTree 4
  graph : ReservedStrictReducedV10 history.skeleton p q
  transport : ReservedMoveTransportV6 D history (reservedProtectedStrictBaseV10 hq hqp hp)
  names : ∀ i, transport.name i = i
  early : transport.rank (.inl graph.early) =
    .inl (reservedProtectedStrictBaseReducedV10 hq hqp hp).early
  late : transport.rank (.inl graph.late) =
    .inl (reservedProtectedStrictBaseReducedV10 hq hqp hp).late
  side : ∀ j w, transport.rank (.inr (graph.sides j,w)) =
    .inr ((reservedProtectedStrictBaseReducedV10 hq hqp hp).sides j,w)

namespace ReservedStrictReferenceV10

def initial (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    ReservedStrictReferenceV10 D hq hqp hp where
  history := reservedProtectedStrictBaseV10 hq hqp hp
  graph := reservedProtectedStrictBaseReducedV10 hq hqp hp
  transport := ⟨Equiv.refl _,id,measurable_id,Measure.map_id,Eventually.of_forall fun _ => rfl⟩
  names := fun _ => rfl
  early := rfl
  late := rfl
  side := fun _ _ => rfl

variable {D : Trial} {p q : Level} {hq : 0 < q} {hqp : q < p} {hp : p < 1}
  (R : ReservedStrictReferenceV10 D hq hqp hp)

def pad (j : Fin 2) (hj : R.graph.bare j) : ReservedStrictReferenceV10 D hq hqp hp := by
  let i := R.history.skeleton.terminal (protectedStrictRightSpinV10 j)
  let a : TreeAddress R.history.vertices := (i,p)
  let P := Subdivision.nativePromotion R.history a (R.graph.pad_lower j hj hqp) (R.graph.pad_upper j hp)
  let M := Subdivision.nativePromotion_moveTransportV6 D R.history a (R.graph.pad_lower j hj hqp)
    (R.graph.pad_upper j hp)
  refine ⟨P.after,R.graph.pad j hj hqp hp,M.transV10 R.transport,?_ ,?_,?_,?_⟩
  · intro s
    exact R.names s
  · change R.transport.rank (.inl (i.predAbove (Subdivision.keep i R.graph.early))) = _
    rw [Fin.predAbove_succAbove]
    exact R.early
  · change R.transport.rank (.inl (i.predAbove (Subdivision.keep i R.graph.late))) = _
    rw [Fin.predAbove_succAbove]
    exact R.late
  · intro s w
    change R.transport.rank (.inr (i.predAbove (if s = j then Subdivision.pivot i
      else Subdivision.keep i (R.graph.sides s)), w)) = _
    by_cases hs : s = j
    · subst s
      rw [ite_eq_left rfl,Fin.predAbove_castSucc_of_le i i le_rfl]
      rw [← show R.graph.sides j = i from hj]
      exact R.side j w
    · rw [ite_eq_right hs,Fin.predAbove_succAbove]
      exact R.side s w

theorem pad_bare_iff (j s : Fin 2) (hj : R.graph.bare j) :
    (R.pad j hj).graph.bare s ↔ s ≠ j ∧ R.graph.bare s :=
  R.graph.pad_bare_iff j s hj hqp hp

end ReservedStrictReferenceV10
end SKUpper
