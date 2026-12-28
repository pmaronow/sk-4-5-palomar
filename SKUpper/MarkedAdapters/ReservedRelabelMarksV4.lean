module
public import SKUpper.MarkedAdapters.ReservedCanonicalLawV4
import all SKUpper.Assemblies.VI.ReservedNativePromotionMarksV7
import all SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open Set
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy

theorem testedVertex_level_ancestorV4 {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    H.skeleton.level (H.testedVertex (i,j)) = pairMeet H.original (i,j) ∧
    onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal i) := by
  let G := H.original
  let p := commonFieldPath G.tree (G.labels i) (G.labels j)
  obtain ⟨hd,hi,_⟩ := Subdivision.commonFieldPath_geometryV7 G.tree (G.labels i) (G.labels j)
  have atVertex := Subdivision.commonFieldPath_atVertexV7 H i j
  have loc := (H.contraction.location p _ hd).2
  constructor
  · exact atVertex.symm.trans loc
  · obtain ⟨s,h⟩ := hi
    have hv := fieldNodeDepth_terminalNode G.tree (G.labels i)
    have hanc := SKUpper.contractionAncestry H.contraction p s (h.symm ▸ hv)
    rwa [h,H.contraction.terminals] at hanc

theorem testedVertex_relabelV4 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (i j : Fin k)
    (meet : pairMeet H.original (i,j) = pairMeet J.original (R.spin i,R.spin j)) :
    R.vertex (H.testedVertex (i,j)) = J.testedVertex (R.spin i,R.spin j) := by
  obtain ⟨h₁,a₁⟩ := testedVertex_level_ancestorV4 H i j
  obtain ⟨h₂,a₂⟩ := testedVertex_level_ancestorV4 J (R.spin i) (R.spin j)
  have lev := (R.level _).symm.trans (h₁.trans (meet.trans h₂.symm))
  have a := (R.ancestry_iff _ _).2 a₁
  rw [R.terminal] at a
  by_contra h
  obtain hlt | hlt := SKUpper.ancestry_comparable a a₂
  · exact (SKUpper.ancestry_level_lt hlt h).ne lev
  · exact (SKUpper.ancestry_level_lt hlt (Ne.symm h)).ne lev.symm

def carryHistoryMarkV4 {u v : ℕ} (e : Fin (u+1) ≃ Fin (v+1)) (m : HistoryMark u) :
    HistoryMark v := ⟨m.name,m.rank,e m.vertex⟩

theorem testedOrigin_relabelV4 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (marks : J.marks = H.marks.map (carryHistoryMarkV4 R.vertex)) (i j : Fin k)
    (meet : pairMeet H.original (i,j) = pairMeet J.original (R.spin i,R.spin j)) :
    J.testedOrigin (R.spin i,R.spin j) = H.testedOrigin (i,j) := by
  let old := fun m : HistoryMark H.vertices => decide (m.vertex = H.testedVertex (i,j))
  let new := fun m : HistoryMark J.vertices => decide (m.vertex = J.testedVertex (R.spin i,R.spin j))
  have pred : new ∘ carryHistoryMarkV4 R.vertex = old := by
    funext m
    simp only [Function.comp_apply,new,old,carryHistoryMarkV4,← testedVertex_relabelV4 R i j meet,
      Equiv.apply_eq_iff_eq]
  have find : J.marks.find? new = (H.marks.find? old).map (carryHistoryMarkV4 R.vertex) := by
    rw [marks,List.find?_map,pred]
  dsimp only [HistoryTree.testedOrigin]
  rw [find]
  cases H.marks.find? old <;> rfl

end SKUpper.Marked
