module
public import SKUpper.Assemblies.VI.ReservedProtectedStrictReferenceV10
public import SKUpper.Assemblies.ProtectedSchedule
import all SKUpper.Marked.GenealogyProtected

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
open ProtectedGenealogy

structure ReservedProtectedStrictRankNormalizationV10
    (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (H : HistoryTree 4) where
  actual : ReservedProtectedStrictShapeV10 H p q
  transport : ReservedMoveTransportV6 D H (reservedProtectedStrictBaseV10 hq hqp hp)
  names : ∀ i, transport.name i = i
  early : transport.rank (.inl actual.early) =
    .inl (reservedProtectedStrictBaseReducedV10 hq hqp hp).early
  late : transport.rank (.inl actual.late) =
    .inl (reservedProtectedStrictBaseReducedV10 hq hqp hp).late
  side : ∀ j w, transport.rank (.inr (actual.sides j,w)) =
    .inr ((reservedProtectedStrictBaseReducedV10 hq hqp hp).sides j,w)

theorem reservedProtectedStrictBaseNormalizeV10 {D : Trial} {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (A : protectedAppendsChoice D p q) :
    Nonempty (ReservedProtectedStrictRankNormalizationV10 D hq hqp hp A.val.base) := by
  obtain ⟨S⟩ := reservedProtectedStrict_shapeV10 hq hqp hp A.val.base
    A.property.1 A.property.2.1 A.property.2.2.1
  let initial := ReservedStrictReferenceV10.initial D hq hqp hp
  have initBare (j : Fin 2) : initial.graph.bare j := rfl
  let left := if bare : S.reduced.bare 0 then initial else initial.pad 0 (initBare 0)
  have left0 : left.graph.bare 0 ↔ S.reduced.bare 0 := by
    by_cases hb : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left hb]
      exact ⟨fun _ => hb,fun _ => initBare 0⟩
    · rw [show left = initial.pad 0 (initBare 0) from dite_eq_right hb, initial.pad_bare_iff 0 0 (initBare 0)]
      exact ⟨fun he => (he.1 rfl).elim,fun he => (hb he).elim⟩
  have left1 : left.graph.bare 1 := by
    by_cases hb : S.reduced.bare 0
    · rw [show left = initial from dite_eq_left hb]
      exact initBare 1
    · rw [show left = initial.pad 0 (initBare 0) from dite_eq_right hb, initial.pad_bare_iff 0 1 (initBare 0)]
      exact ⟨by decide,initBare 1⟩
  let both := if bare : S.reduced.bare 1 then left else left.pad 1 left1
  have matchSides (j : Fin 2) : S.reduced.bare j ↔ both.graph.bare j := by
    by_cases hb : S.reduced.bare 1
    · rw [show both = left from dite_eq_left hb]
      fin_cases j
      · exact left0.symm
      · exact ⟨fun _ => left1,fun _ => hb⟩
    · rw [show both = left.pad 1 left1 from dite_eq_right hb,left.pad_bare_iff 1 j left1]
      fin_cases j
      · exact ⟨fun he => ⟨by decide,left0.mpr he⟩,fun he => left0.mp he.2⟩
      · exact ⟨fun he => (hb he).elim,fun he => (he.1 rfl).elim⟩
  obtain ⟨R,names,e,l,side⟩ := S.reduced.related both.graph hq hqp hp matchSides
  refine ⟨⟨S,R.moveTransport.transV10 both.transport,?_ ,?_,?_,?_⟩⟩
  · intro i
    change both.transport.name (R.spin i) = i
    rw [names,both.names]
  · change both.transport.rank (.inl (R.vertex S.early)) = _
    rw [show R.vertex S.early = both.graph.early from e]
    exact both.early
  · change both.transport.rank (.inl (R.vertex S.late)) = _
    rw [show R.vertex S.late = both.graph.late from l]
    exact both.late
  · intro j w
    change both.transport.rank (.inr (R.vertex (S.sides j),w)) = _
    rw [show R.vertex (S.sides j) = both.graph.sides j from side j]
    exact both.side j w

theorem reservedProtectedStrictBase_originalV10 {p q : Level} (hq : 0 < q) (hqp : q < p)
    (hp : p < 1) :
    IsProtectedOriginal p q (reservedProtectedStrictBaseV10 hq hqp hp).original := by
  have h : Antitone (protectedSchedule p q) := protectedSchedule_antitone_iff.2 hqp.le
  exact ⟨h,strictHistory_original protectedLabels hq hqp hp h⟩

theorem reservedProtectedStrictBase_namedPointsV10 {p q : Level} (hq : 0 < q) (hqp : q < p)
    (hp : p < 1) :
    let H := reservedProtectedStrictBaseV10 hq hqp hp
    let G := reservedProtectedStrictBaseReducedV10 hq hqp hp
    H.contraction.point protectedStrictEarlyPathV10 = (G.early,q) ∧
      H.contraction.point protectedStrictLatePathV10 = (G.late,p) := by
  have e := strictHistory_early protectedLabels hq hqp hp
  have l := strictHistory_late protectedLabels hq hqp hp
  change (strictHistory protectedLabels hq hqp hp).contraction.point [.advance] = ((1 : Fin 7),q) at e
  change (strictHistory protectedLabels hq hqp hp).contraction.point [.advance,.left,.advance] = ((2 : Fin 7),p) at l
  exact ⟨e,l⟩

end SKUpper
