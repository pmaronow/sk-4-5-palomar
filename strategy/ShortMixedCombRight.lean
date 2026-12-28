module
public import ShortMixedProjectedRight
public import PlacementCombFrame
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactTree SKSharp.Heat.Placement SKSharp.Scalar

variable {X : Type}

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

theorem exists_slots_outside (A : Finset ClockLevel) (l : List X) :
    ∃ k : List (X×ClockLevel), k.map Prod.fst=l ∧ (k.map Prod.snd).Nodup ∧
      ∀ z∈k,z.2∉A := by
  let _ : Infinite ClockLevel := infinite_coe_iff.2 (Icc_infinite (by norm_num : (0:ℝ)<1))
  induction l generalizing A with
  | nil => exact ⟨[],rfl,List.nodup_nil,by simp⟩
  | cons x l ih =>
    obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset A
    obtain ⟨k,hk,hn,hA⟩ := ih (insert r A)
    refine ⟨(x,r)::k,by rw [List.map_cons,hk],List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · intro h
      obtain ⟨z,hz,e⟩ := List.mem_map.mp h
      exact hA z hz (e.symm ▸ Finset.mem_insert_self _ _)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hr
      · exact fun h => hA z hz (Finset.mem_insert_of_mem h)

theorem comb_update_slot (x y : X) (B : Observations X) (u q : ClockLevel) (hu : u∉B.map Prod.fst) :
    (combTree x y u B).retimeClocks (Function.update id u q) = combTree x y q B := by
  induction B with
  | nil =>
    simp [comb_empty,scalarPairTree,CompactTree.retimeClocks,CompactForest.retimeClocks,CompactTree.twig]
  | cons z B ih =>
    obtain ⟨p,a,b⟩ := z
    simp only [List.map_cons,List.mem_cons,not_or] at hu
    have hp : p≠u := Ne.symm hu.1
    simp [comb_cons,CompactTree.retimeClocks,CompactForest.retimeClocks,CompactTree.twig,Function.update_of_ne hp,ih hu.2]

theorem exists_comb_rightFrame (x y : X) (B : Observations X) (names : List X) :
    ∃ K : RightFrame X names, (∀ q, K.treeAt q = combTree x y q B) ∧
      ∀ q : ClockLevel, q∉B.map Prod.fst → q≠1 →
        ∀ k∈insert 1 K.tree.forkNodes, k≠K.vertex → K.clocks k≠q := by
  have hS (z : ClockLevel) : z∈(B.map Prod.fst).toFinset ↔ z∈B.map Prod.fst := List.mem_toFinset
  let A := insert 0 (insert 1 (B.map Prod.fst).toFinset)
  let _ : Infinite ClockLevel := infinite_coe_iff.2 (Icc_infinite (by norm_num : (0:ℝ)<1))
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset A
  have h₀ : u≠0 := fun h => hu (h.symm ▸ Finset.mem_insert_self _ _)
  have h₁ : u≠1 := fun h => hu (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hB : u∉B.map Prod.fst := fun h => hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hS u).mpr h)))
  let T := combTree x y u B
  obtain ⟨k,hk,hn,hA⟩ := exists_slots_outside (insert 0 (insert 1 T.forkNodes)) names
  have hkU : Unused 0 T k := by
    refine ⟨hn,fun z hz => ⟨?_,?_⟩⟩
    · exact fun e => hA z hz (e.symm ▸ Finset.mem_insert_self _ _)
    · exact fun e => hA z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e))
  have hTop : 1∉k.map Prod.snd := by
    intro h
    obtain ⟨z,hz,e⟩ := List.mem_map.mp h
    exact hA z hz (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  refine ⟨⟨T,k,hk,0,u,hkU,(comb_forks u).mpr (Or.inr rfl),h₀.symm,h₁.symm,hTop,id,rfl,rfl⟩,?_,?_⟩
  · intro q
    exact comb_update_slot x y B u q hB
  · intro q hq hq₁ z hz hzu
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Ne.symm hq₁
    · rcases (comb_forks z).mp hz with h|h
      · exact fun e => hq (e ▸ h)
      · exact (hzu h).elim

theorem comb_trim_last_pair (x y : X) (B : Observations X) (q r : ClockLevel) (c d : X)
    (keep : X → Prop) (hX : keep x) (hY : keep y) (hC : ¬keep c) (hD : ¬keep d)
    (hKeep : ∀ z∈B,keep z.2.1 ∧ keep z.2.2) :
    (combTree x y r (B++[(q,c,d)])).trimKeep keep=some (combTree x y r B) := by
  induction B with
  | nil =>
    simp [comb_cons,comb_empty,scalarPairTree,CompactTree.trimKeep,CompactForest.trimKeep,CompactTree.twig,
      hX,hY,hC,hD]
  | cons z B ih =>
    obtain ⟨p,a,b⟩ := z
    have ha := hKeep (p,a,b) List.mem_cons_self
    have hb : ∀ z∈B, keep z.2.1 ∧ keep z.2.2 := fun z hz => hKeep z (List.mem_cons_of_mem _ hz)
    simp [List.cons_append,comb_cons,CompactTree.trimKeep,CompactForest.trimKeep,CompactTree.twig,ha.1,ha.2,ih hb]

end
end SKSharp.Heat.Sites
