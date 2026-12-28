module
public import SKUpper.Assemblies.VI.ReservedSubdivisionPointInverseV13
public import SKUpper.Marked.NativePromotion

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
namespace Subdivision

variable {k l : ℕ} {J : HistoryTree k} {V : HistoryTree l} (K : KeepsHistory J V)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (x : Fin (V.vertices+1)) (atCut : K.point a = (x,V.skeleton.level x))

def paddedVertexV13 : Fin (J.vertices+2) → Fin (V.vertices+1) :=
  (pivot a.1).insertNth x K.vertex

include hi lo atCut in
theorem paddedVertex_addressV13 (j : Fin (J.vertices+2)) :
    K.point (dropPointV13 a.1 (j,(nativePromotion J a lo hi).after.skeleton.level j)) =
       (paddedVertexV13 K a x j,V.skeleton.level (paddedVertexV13 K a x j)) := by
  by_cases h : j = pivot a.1
  · subst j
    rw [show (nativePromotion J a lo hi).after.skeleton.level (pivot a.1) = a.2 from level_pivot J.skeleton a.1 a.2]
    rw [show dropPointV13 a.1 (pivot a.1,a.2) = a from
      Prod.ext (Fin.predAbove_castSucc_of_le a.1 a.1 le_rfl) rfl]
    simpa only [paddedVertexV13,Fin.insertNth_apply_same] using atCut
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  rw [show (nativePromotion J a lo hi).after.skeleton.level (keep a.1 j) = J.skeleton.level j from level_keep J.skeleton a.1 a.2 j]
  rw [show dropPointV13 a.1 (keep a.1 j,J.skeleton.level j) = (j,J.skeleton.level j) from
    Prod.ext (Fin.predAbove_succAbove a.1 j) rfl]
  simpa only [paddedVertexV13,Fin.insertNth_apply_succAbove] using K.keep_vertex j

include hi lo atCut in
theorem paddedVertex_injectiveV13 : Function.Injective (paddedVertexV13 K a x) := by
  intro i j eq
  have loc (v : Fin (J.vertices+2)) :
      legalAddress J.skeleton (dropPointV13 a.1 (v,(nativePromotion J a lo hi).after.skeleton.level v)) :=
    (dropPoint_legalV13 J.skeleton a.1 a.2 lo hi (b := (v,(nativePromotion J a lo hi).after.skeleton.level v)) (Or.inl rfl)).1
  have equal := K.point_injective _ _ (loc i) (loc j)
    ((paddedVertex_addressV13 K a lo hi x atCut i).trans
      (eq ▸ (paddedVertex_addressV13 K a lo hi x atCut j).symm))
  have lip (v : Fin (J.vertices+2)) :
      point a.1 a.2 (dropPointV13 a.1 (v,(nativePromotion J a lo hi).after.skeleton.level v)) = (v,(nativePromotion J a lo hi).after.skeleton.level v) :=
    (dropPoint_legalV13 J.skeleton a.1 a.2 lo hi (b := (v,(nativePromotion J a lo hi).after.skeleton.level v)) (Or.inl rfl)).2
  exact congrArg Prod.fst ((lip i).symm.trans ((congrArg (point a.1 a.2) equal).trans (lip j)))

def paddedKeysV13 : HistoryTree k :=
  { (nativePromotion J a lo hi).after with
    vertexKey := V.vertexKey ∘ paddedVertexV13 K a x
    vertexKeyInjective := V.vertexKeyInjective.comp (paddedVertex_injectiveV13 K a lo hi x atCut) }

def keepPaddedBaseV13 : KeepsHistory (paddedKeysV13 K a lo hi x atCut) V where
  spin := K.spin
  spin_injective := K.spin_injective
  vertex := paddedVertexV13 K a x
  vertex_key := fun _ => rfl
  point := K.point ∘ dropPointV13 a.1
  point_injective := by
    intro b c hb hc eq
    obtain ⟨lb,ib⟩ := dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hb
    obtain ⟨lc,ic⟩ := dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hc
    exact ib.symm.trans ((congrArg (point a.1 a.2) (K.point_injective _ _ lb lc eq)).trans ic)
  keep_vertex := paddedVertex_addressV13 K a lo hi x atCut
  same_time := fun _ hb => K.same_time _ (dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hb).1
  legality := fun _ hb => K.legality _ (dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hb).1
  ancestry := by
    intro b c hb hc
    exact (K.ancestry _ _ (dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hb).1
      (dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hc).1).trans
        (dropPoint_meetV13 J.skeleton a.1 a.2 lo hi hb hc)
  terminals := by
    intro b
    change paddedVertexV13 K a x (keep a.1 (J.skeleton.terminal b)) = _
    simpa only [paddedVertexV13,Fin.insertNth_apply_succAbove] using K.terminals b

end Subdivision
end SKUpper
