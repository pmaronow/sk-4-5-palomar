module
public import KScalarSpineContraction
public import Placement

@[expose] public section

open Set MeasureTheory Finset Paper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open SKSharp.Scalar SKSharp.Thermal

variable {X : Type}

def Spine.retimeClocks (σ : ClockLevel → ClockLevel) : Spine X → Spine X
  | .hole => .hole
  | .fork p L S R => .fork (σ p) (L.retimeClocks σ) (S.retimeClocks σ) (R.retimeClocks σ)

theorem Spine.retime_plug (σ : ClockLevel → ClockLevel) (S : Spine X) (T : CompactTree X) :
    (S.plug T).retimeClocks σ = (S.retimeClocks σ).plug (T.retimeClocks σ) := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.retimeClocks,CompactForest.retime_append,CompactForest.retimeClocks,
      Spine.retimeClocks,ih]

theorem CompactForest.retime_congr_of_window_empty {J : Set ClockLevel}
    (f g : ClockLevel → ClockLevel) (h : ∀ p∉J,f p=g p) (cs : CompactForest X)
    (hcs : cs.windowForks J=0) :
    cs.retimeClocks f=cs.retimeClocks g := by
  apply CompactForest.retime_congr_forkNodes
  intro p hp
  refine h p (fun hJ => ?_)
  have hf := (CompactForest.mem_windowForks J p cs).mpr ⟨hJ,hp⟩
  rw [hcs] at hf
  exact Multiset.notMem_zero _ hf

theorem Spine.retime_congr_of_avoidsWindow (S : Spine X) {J : Set ClockLevel}
    (f g : ClockLevel → ClockLevel) (h : ∀ p∉J,f p=g p) (hS : S.avoidsWindow J) :
    S.retimeClocks f=S.retimeClocks g := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.retimeClocks,h p hS.1,
      CompactForest.retime_congr_of_window_empty f g h L hS.2.1,ih hS.2.2.1,
      CompactForest.retime_congr_of_window_empty f g h R hS.2.2.2]

theorem retime_indexedForest (σ : ClockLevel → ClockLevel) {n : ℕ} (T : Fin n → CompactTree X) :
    (indexedForest T).retimeClocks σ=indexedForest (fun i => (T i).retimeClocks σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [indexedForest,CompactForest.retimeClocks,ih]

theorem size_indexedForest {n : ℕ} (T : Fin n → CompactTree X) :
    (indexedForest T).size=∑ i,(T i).size := by
  induction n with
  | zero => simp [indexedForest,CompactForest.size]
  | succ n ih => simp only [indexedForest,CompactForest.size,Fin.sum_univ_succ,ih]

theorem size_append_forest (L R : CompactForest X) :
    (L.append R).size=L.size+R.size := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,CompactForest.size]
  | cons T ts _ ih => simp only [CompactForest.append,CompactForest.size,ih,Nat.add_assoc]

theorem Spine.size_le_plug (S : Spine X) (T : CompactTree X) : T.size≤(S.plug T).size := by
  induction S with
  | hole => exact le_rfl
  | fork p L S R ih =>
    simp only [Spine.plug,CompactTree.size,size_append_forest,CompactForest.size]
    omega

theorem CompactTree.symbolicSlot_frame (T : CompactTree X) (σ : ClockLevel → ClockLevel) (u : ClockLevel)
    (hT : T.windowForks {u}=u ::ₘ 0) :
    ∃ (S : Spine X) (n : ℕ) (B : Fin n → CompactTree X),
      n≤T.size ∧ (∀ i,(B i).size ≤ T.size) ∧
      ∀ p : ClockLevel, T.retimeClocks (Function.update σ u p)=S.plug (indexedFork p B) := by
  obtain ⟨S,cs,hTree,hS,hC⟩ := T.windowFork_unique_spine {u} u hT
  obtain ⟨n,B,hB⟩ := cs.exists_indexedForest
  have hSize : (.fork u cs : CompactTree X).size ≤ T.size := hTree.symm ▸ S.size_le_plug (.fork u cs)
  refine ⟨S.retimeClocks σ,n,fun i => (B i).retimeClocks σ,?_,?_,?_⟩
  · have he : n≤cs.size := hB ▸ (indexedForest_length B).symm.le.trans (indexedForest B).length_le_size
    exact he.trans ((Nat.le_add_left ..).trans hSize)
  · intro i
    rw [CompactTree.retimeClocks_size]
    have he : (B i).size≤cs.size := by
      rw [←hB,size_indexedForest]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (B k).size) (Finset.mem_univ i)
    exact he.trans ((Nat.le_add_left ..).trans hSize)
  · intro p
    let g := Function.update σ u p
    have hg (r : ClockLevel) (hr : r∉({u}:Set ClockLevel)) : g r=σ r := by
      have hr' : r≠u := by simpa only [mem_singleton_iff] using hr
      exact Function.update_of_ne hr' p σ
    rw [hTree,Spine.retime_plug,S.retime_congr_of_avoidsWindow g σ hg hS]
    change (S.retimeClocks σ).plug (.fork (g u) (cs.retimeClocks g))=_
    rw [show g u=p from Function.update_self u p σ,
      CompactForest.retime_congr_of_window_empty g σ hg cs hC,←hB,retime_indexedForest]
    rfl

theorem ordered_indexedForest_child (q : ClockLevel) {n : ℕ} (B : Fin n → CompactTree X)
    (h : Deletion.OrderedForest q (indexedForest B)) (i : Fin n) : Deletion.Ordered q (B i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact ih _ h.2 j

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat SKSharp.Thermal

variable {X : Type}

theorem maskedScalarTree_symbolicSlot_lipschitz (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a : ClockLevel) (keep : X → Bool) (T : CompactTree X) (σ : ClockLevel → ClockLevel) (u : ClockLevel)
    (hT : T.windowForks {u}=u ::ₘ 0) (q p : ClockLevel)
    (hOrdq : Deletion.Ordered a (T.retimeClocks (Function.update σ u q)))
    (hOrdp : Deletion.Ordered a (T.retimeClocks (Function.update σ u p))) (x : ℝ) :
    ‖maskedScalarTree β μ a keep (T.retimeClocks (Function.update σ u p)) x-
      maskedScalarTree β μ a keep (T.retimeClocks (Function.update σ u q)) x‖≤
      scalarMovingSlopeCap β T.size T.size*‖(p:ℝ)-q‖ := by
  obtain ⟨S,n,B,hn,hM,hFrame⟩ := T.symbolicSlot_frame σ u hT
  rw [hFrame q] at hOrdq
  rw [hFrame p] at hOrdp
  rw [hFrame p,hFrame q]
  have hq := S.ordered_plug_split a (indexedFork q B) hOrdq
  have hp := S.ordered_plug_split a (indexedFork p B) hOrdp
  let c := max q p
  have hT (i : Fin n) (r : ClockLevel) (cs : CompactForest X) (he : B i=.fork r cs) : c≤r := by
    have h₁ := ordered_indexedForest_child q B hq.2.2 i
    have h₂ := ordered_indexedForest_child p B hp.2.2 i
    rw [he] at h₁ h₂
    exact max_le h₁.1 h₂.1
  exact (maskedSpineIndexedFork_clock_lipschitz β hβ μ a c S hq.1
    (hq.2.1.trans (le_max_left _ _)) keep B hT T.size hM x ⟨hq.2.1,le_max_left _ _⟩
      ⟨hp.2.1,le_max_right _ _⟩).trans (mul_le_mul_of_nonneg_right (scalarMovingSlopeCap_mono β hn le_rfl) (norm_nonneg _))

end
end SKSharp.Scalar
