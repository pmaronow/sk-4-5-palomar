module
public import SKUpper.Marked.NativeScheduleSeeds
public import SKUpper.Assemblies.Infrastructure.SelectedReservedReadout
import all SKUpper.Marked.NativeScheduleSeeds
import all SKUpper.Marked.NativeMoveSchedule
import all SKUpper.Marked.GenealogyProtected

public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule

@[expose] def connectedScheduledAtV1 {D : Trial} {I : Type} {k : ℕ}
    (A : ScheduledAppends D I k) (x : I) : ConnectedAppends D k :=
  ⟨A.base x,A.first x,A.firstGeometry x,A.second x,A.secondGeometry x⟩

private def strictChoice {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (z : ProtectedExterior) : protectedAppendsChoice D z.val.1 z.val.2 := by
  refine ⟨connectedScheduledAtV1 (strictAppends choices g) z, strict_original z, ?_, ?_, rfl⟩
  · refine ⟨⟨0,none,1⟩,List.mem_cons_self,rfl,rfl,?_⟩
    change timePoint (strictFamily.relevel z) (strictRef.contraction.point [.advance]) = _
    rw [ProtectedGenealogy.strictHistory_early]
    rfl
  · refine ⟨⟨1,none,2⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,?_⟩
    change timePoint (strictFamily.relevel z) (strictRef.contraction.point [.advance,.left,.advance]) = _
    rw [ProtectedGenealogy.strictHistory_late]
    rfl

private def tiedChoice {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (z : ProtectedExterior) : protectedAppendsChoice D z.val.2 z.val.2 := by
  refine ⟨connectedScheduledAtV1 (tiedAppends choices g) z, tied_original z, ?_, ?_, rfl⟩
  · exact ⟨⟨0,none,1⟩,List.mem_cons_self,rfl,rfl,rfl⟩
  · exact ⟨⟨1,none,1⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,rfl⟩

private abbrev referenceCollapse :=
  ProtectedGenealogy.collapse protectedLabels referenceEarly_pos reference_order referenceLate_lt

private theorem strict_other_level (i : Fin 7) (hi : i ≠ referenceCollapse.late) :
    strictRef.skeleton.level i = 0 ∨ strictRef.skeleton.level i = referenceEarly ∨
      strictRef.skeleton.level i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (hi rfl).elim
  all_goals exact Or.inr (Or.inr rfl)

private def relevelCollapse (z : ProtectedExterior) :
    ExteriorCollapse z.val.1 z.val.2 (strictFamily.history z) (tiedFamily.history z) where
  early := referenceCollapse.early
  late := referenceCollapse.late
  strict := z.property.2.1
  earlyLevel := strict_atEarly z
  lateLevel := strict_atLate z
  lateParent := referenceCollapse.lateParent
  vertex := referenceCollapse.vertex
  fuse := referenceCollapse.fuse
  onto := referenceCollapse.onto
  identifies := referenceCollapse.identifies
  keepLevel := by
    intro i
    change tiedFamily.relevel z (tiedRef.skeleton.level (referenceCollapse.vertex i)) =
      if i = referenceCollapse.late then z.val.2 else strictFamily.relevel z (strictRef.skeleton.level i)
    rw [referenceCollapse.keepLevel]
    by_cases hi : i = referenceCollapse.late
    · simpa only [ite_eq_left hi] using tied_atEarly z
    · rw [ite_eq_right hi,ite_eq_right hi]
      rcases strict_other_level i hi with he | he | he
      · rw [he,timeZero,timeZero]
      · rw [he,tied_atEarly,strict_atEarly]
      · rw [he,timeOne,timeOne]
  root := referenceCollapse.root
  parent := referenceCollapse.parent
  spin := referenceCollapse.spin
  terminals := referenceCollapse.terminals
  marks := rfl
  nextMark := rfl

def protectedReuseSelectionOfScheduledV1 {D : Trial} (choices : SourceChoices D)
    (g : AllGeometry choices) : ProtectedReuseSelectionV2 D := fun p q hq hqp hp =>
  let z : ProtectedExterior := ⟨(p,q),hq,hqp,hp⟩
  ⟨strictChoice choices g z,tiedChoice choices g z,relevelCollapse z,fun _ => rfl⟩

theorem selectedProtectedMoves_eq_scheduledV1 {D : Trial} {exterior : Set (Level × Level)}
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (tied : Bool) (z : exterior) :
    (ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered).appends tied z =
      connectedScheduledAtV1 (if tied then tiedAppends choices g else strictAppends choices g)
        ⟨z.val,ordered z z.property⟩ := by
  cases tied <;> rfl

end SKUpper.Route
