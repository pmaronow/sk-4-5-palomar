module
public import PlacementWindow

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

variable {l : List (X × ClockLevel)} {R : Route X}

variable {x y : X} {b : Observations X} {σ τ : Times}

open SKSharp.Thermal

theorem comb_forks (q : ClockLevel) :
    q ∈ (combTree x y p b).forkNodes ↔ q ∈ b.map Prod.fst ∨ q = p := by
  have h := (combTree x y p b).mem_windowForks univ q
  rw [comb_clocks] at h
  simpa only [Multiset.mem_add,Multiset.mem_coe,Multiset.mem_cons,Multiset.notMem_zero,or_false,
    Set.mem_univ,true_and] using h.symm

theorem comb_at_top (ho : (combTree x y p b |>.retimeClocks σ).orderedForks)
    (q : ClockLevel) (hq : q ∈ (combTree x y p b).forkNodes) : σ q ≤ σ p := by
  induction b with
  | nil =>
    have := (comb_forks q).mp hq
    simp only [List.map_nil,List.not_mem_nil,false_or] at this
    exact (congrArg σ this).le
  | cons z b ih =>
    obtain ⟨r,c,d⟩ := z
    simp only [comb_cons,CompactTree.retimeClocks,CompactForest.retimeClocks,orderedForks,
      ordered_cons] at ho
    have ht := ho.2.2.1
    rw [comb_forks,List.map_cons,List.mem_cons,or_assoc,←comb_forks (b := b) (x := x) (y := y)] at hq
    rcases hq with rfl|h
    · exact (strict_node σ _ _ ht ((comb_forks p).mpr (Or.inr rfl))).le
    exact ih ht.2 h

theorem route_below
    (hu : Unused a T l) (hr : R∈routes a l T)
    (hn : ((↑(l.map Prod.fst) : Multiset X) + T.labels).Nodup)
    {P : Prop} (hp : p∈T.forkNodes) (hx : x∈T.labels) (hb : Below p x P T) :
    Below p x P R.tree := by
  refine hb.route hr (fun z hz => ⟨fun h => (hu.2 z hz).2 (h.symm ▸ hp),?_⟩)
  intro he
  have hm : z.1 ∈ (↑(l.map Prod.fst) : Multiset X) := Multiset.mem_coe.mpr (List.mem_map_of_mem hz)
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 hm (he ▸ hx)

structure Frame (V : CompactTree X) (p : ClockLevel) (T : CompactTree X) (x y : X)
    (S : Spine X) {n : ℕ} (B : Fin n → CompactTree X) : Prop where
  plug : V = S.plug (.fork p (indexedForest B))
  free : S.avoidsWindow {p}
  fixed : SideAvoids ↑T.forkNodes S
  late : ∀ q∈T.forkNodes, q ∉ forestForkNodes (indexedForest B)
  exterior : ∀ z∈T.labels, z≠x → z≠y → z∈S.labels
  names : V.labels.Nodup
  levels : (V.windowForks univ).Nodup

theorem comb_frame (hu : Unused a (combTree x y p b) l)
    (hr : R∈routes a l (combTree x y p b))
    (hn : ((↑(l.map Prod.fst) : Multiset X) + (combTree x y p b).labels).Nodup)
    (hd : ((combTree x y p b).windowForks univ).Nodup)
    (ho : StrictAt (σ a) (R.tree.retimeClocks σ)) :
    ∃ (S : Spine X) (n : ℕ) (B : Fin n → CompactTree X),
      Frame R.tree p (combTree x y p b) x y S B := by
  have hp : p ∈ (combTree x y p b).forkNodes := (comb_forks p).mpr (Or.inr rfl)
  have hx : x ∈ (combTree x y p b).labels := by simp [comb_labels]
  have h₀ := route_unique_clocks hu hr hd
  have h₁ : R.tree.labels.Nodup := (route_names hr).symm ▸ hn
  have h₂ := unique_slot h₀ ((route_has_slot hr p).mpr (Or.inr hp))
  obtain ⟨S,cs,he,hs,_⟩ := R.tree.windowFork_unique_spine {p} p h₂
  obtain ⟨n,B,hB⟩ := cs.exists_indexedForest
  subst cs
  refine ⟨S,n,B,he,hs,?_,?_,?_,h₁,h₀⟩
  · have h (q) (hq : q∈(combTree x y p b).forkNodes) :
        Below q x True (S.plug (.fork p (indexedForest B))) := by
      rw [←he]
      exact route_below hu hr hn hq hx (comb_current x y b p q)
    rw [he] at h₁
    exact sides_avoid _ S ((Below.in_fork S (h p hp)).mpr trivial) h₁ h
  · have h := ho.2
    rw [he] at h
    exact inside_avoids S _ h (comb_at_top ((order_route σ hr).mp ho).1.2)
  · intro z hz hzx hzy
    have hc : p∉b.map Prod.fst := by
      rw [comb_clocks,Multiset.nodup_add] at hd
      exact fun h => Multiset.disjoint_left.mp hd.2.2 (Multiset.mem_coe.mpr h) (Multiset.mem_cons_self ..)
    have h := route_below hu hr hn hp hz (comb_side x y b p z hzx hzy hc)
    have hm : z∈R.tree.labels := by rw [route_names hr]; exact Multiset.mem_add.mpr (Or.inr hz)
    rw [he] at h hm
    exact h.exterior S hm

end
end SKSharp.Heat.Placement
