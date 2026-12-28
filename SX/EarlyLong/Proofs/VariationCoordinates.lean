module
public import SX.EarlyLong.Statements.Variation

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL
open SKUpper
open SKSharp.Heat.Placement
open SKSharp.Heat.Sites
open scoped Classical

set_option maxHeartbeats 400000

private theorem pt_zero_mem (pv : Level) : (0 : Level) ∈ ({0, pv, 1} : Finset Level) := by
  simp

private theorem pt_pivot_mem (pv : Level) : pv ∈ ({0, pv, 1} : Finset Level) := by
  simp

private theorem pt_one_mem (pv : Level) : (1 : Level) ∈ ({0, pv, 1} : Finset Level) := by
  simp

private theorem pt_ne (σ : Times) (pv q q' w : Level) (hw : w ≠ pv) :
    patchTimes {0, pv, 1} σ (Function.update id pv q) w =
      patchTimes {0, pv, 1} σ (Function.update id pv q') w := by
  by_cases h : w ∈ ({0, pv, 1} : Finset Level)
  · rw [patchTimes_of_mem _ _ _ h, patchTimes_of_mem _ _ _ h,
      Function.update_of_ne hw, Function.update_of_ne hw]
  · rw [patchTimes_of_nmem _ _ _ h, patchTimes_of_nmem _ _ _ h]

private theorem pt_pivot (σ : Times) (pv q : Level) :
    patchTimes {0, pv, 1} σ (Function.update id pv q) pv = q := by
  rw [patchTimes_of_mem _ _ _ (pt_pivot_mem pv), Function.update_self]

private theorem pt_zero (σ : Times) (pv q : Level) (h : pv ≠ 0) :
    patchTimes {0, pv, 1} σ (Function.update id pv q) 0 = 0 :=
  (patchTimes_of_mem _ _ _ (pt_zero_mem pv)).trans (Function.update_of_ne (Ne.symm h) q id)

private theorem pt_one (σ : Times) (pv q : Level) (h : pv ≠ 1) :
    patchTimes {0, pv, 1} σ (Function.update id pv q) 1 = 1 :=
  (patchTimes_of_mem _ _ _ (pt_one_mem pv)).trans (Function.update_of_ne (Ne.symm h) q id)

private theorem asg_ne (r : VRoute) (σ : Times) {q q' w : Level} (hw : w ≠ r.pivot) :
    r.assignment σ q w = r.assignment σ q' w :=
  pt_ne σ r.pivot q q' w hw

private theorem asg_pivot (r : VRoute) (σ : Times) (q : Level) :
    r.assignment σ q r.pivot = q :=
  pt_pivot σ r.pivot q

private theorem asg_zero (r : VRoute) (σ : Times) (q : Level) (h : r.pivot ≠ 0) :
    r.assignment σ q 0 = 0 :=
  pt_zero σ r.pivot q h

private theorem asg_one (r : VRoute) (σ : Times) (q : Level) (h : r.pivot ≠ 1) :
    r.assignment σ q 1 = 1 :=
  pt_one σ r.pivot q h

private theorem pivot_mem_hist (r : VRoute) :
    r.pivot ∈ (historyTree vLeft vRight r.pivot []).forkNodes :=
  (comb_forks r.pivot).mpr (Or.inr rfl)

private theorem pivot_ne_zero (r : VRoute) : r.pivot ≠ 0 := by
  intro e
  apply r.template.root
  rw [← e]
  exact pivot_mem_hist r

private theorem pivot_ne_one (r : VRoute) : r.pivot ≠ 1 := by
  intro e
  apply r.template.top
  rw [← e]
  exact pivot_mem_hist r

private theorem labels_eq (r : VRoute) :
    r.path.tree.labels = (SKSharp.Heat.MarkedNames.active ({r.i, r.j} : Finset ℕ)).val :=
  CombPanel.route_labels r.template r.valid

private theorem mem_labels_mark (r : VRoute) {l : ℕ} (hl : l ∈ ({r.i, r.j} : Finset ℕ)) :
    markLeft l ∈ r.path.tree.labels ∧ markRight l ∈ r.path.tree.labels := by
  rw [labels_eq r]
  exact ⟨Finset.mem_val.mpr ((SKSharp.Heat.MarkedNames.active_mark _ _ false).mpr hl),
    Finset.mem_val.mpr ((SKSharp.Heat.MarkedNames.active_mark _ _ true).mpr hl)⟩

private theorem slot_free (r : VRoute) {l : ℕ} (hl : l ∈ ({r.i, r.j} : Finset ℕ)) :
    r.slot l ∈ r.path.freeSlots := by
  obtain ⟨hx, hy⟩ := mem_labels_mark r hl
  have hd : r.path.tree.labels.Nodup := by
    rw [labels_eq r]
    exact Finset.nodup _
  have hS : ¬ r.path.tree.shareLeaf (markLeft l) (markRight l) := (r.off l hl).1
  have hmem : r.path.tree.sharedLevel (markLeft l) (markRight l) ∈ r.path.tree.forkNodes :=
    SKSharp.Heat.CompactTree.sharedLevel_mem hd hx hy hS
  have hne : r.path.tree.sharedLevel (markLeft l) (markRight l) ≠ r.pivot := (r.off l hl).2
  rcases (route_has_slot r.valid _).mp hmem with h | h
  · exact h
  · rcases (comb_forks _).mp h with h' | h'
    · simp at h'
    · exact absurd h' hne

private theorem slot_ne (r : VRoute) {l : ℕ} (hl : l ∈ ({r.i, r.j} : Finset ℕ)) :
    r.slot l ≠ 0 ∧ r.slot l ≠ r.pivot ∧ r.slot l ≠ 1 := by
  have hf := slot_free r hl
  have hn := freeSlots_disjoint r.template.fresh r.valid hf
  refine ⟨fun e => hn ?_, fun e => hn ?_, fun e => CombPanel.route_top r.template r.valid ?_⟩
  · rw [e]
    exact Finset.mem_insert_self _ _
  · rw [e]
    exact Finset.mem_insert_of_mem (pivot_mem_hist r)
  · rw [← e]
    exact hf

private theorem reads_ok (r : VRoute) (σ : Times) (q : Level) {l : ℕ}
    (hl : l ∈ ({r.i, r.j} : Finset ℕ)) :
    (r.tree σ q).sharedLevel (markLeft l) (markRight l) = σ (r.slot l) ∧
      ¬ (r.tree σ q).shareLeaf (markLeft l) (markRight l) := by
  obtain ⟨h0, hp, h1⟩ := slot_ne r hl
  have hnI : r.slot l ∉ ({0, r.pivot, 1} : Finset Level) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0, hp, h1⟩
  constructor
  · show (r.path.tree.retimeClocks (r.assignment σ q)).sharedLevel (markLeft l) (markRight l)
      = σ (r.slot l)
    rw [SKSharp.Heat.CompactTree.retime_sharedLevel (r.assignment σ q)
      (asg_one r σ q (pivot_ne_one r))]
    exact patchTimes_of_nmem _ _ _ hnI
  · show ¬ (r.path.tree.retimeClocks (r.assignment σ q)).shareLeaf (markLeft l) (markRight l)
    rw [SKSharp.Heat.CompactTree.retime_shareLeaf]
    exact (r.off l hl).1

private theorem base_strict {X : Type} (c d : X) (p : Level) (ρ : Times) (a : Level) :
    StrictAt a ((combTree c d p []).retimeClocks ρ) ↔ a < ρ p := by
  have e : combTree c d p [] = SKSharp.Heat.CompactTree.fork p
      (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig c)
        (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig d)
          SKSharp.Heat.CompactForest.nil)) := rfl
  rw [e]
  simp [SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks,
    SKSharp.Heat.CompactTree.twig, strict_fork, SKSharp.Heat.CompactTree.orderedForest,
    SKSharp.Heat.CompactTree.orderedForks]

private theorem cell_iff (r : VRoute) (σ : Times) (q : Level) :
    StrictAt 0 (r.tree σ q) ↔ (0 < q ∧ r.path.allowed (r.assignment σ q)) := by
  have hO := order_route (r.assignment σ q) r.valid
  have hB := base_strict (X := VName) (Sum.inl vLeft) (Sum.inl vRight) r.pivot
    (r.assignment σ q) (r.assignment σ q 0)
  rw [asg_zero r σ q (pivot_ne_zero r)] at hO hB
  rw [asg_pivot r σ q] at hB
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hO.mp h
    exact ⟨hB.mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact hO.mpr ⟨hB.mpr h1, h2⟩

private theorem draws_birth_ne (r : VRoute) :
    ∀ d ∈ r.path.draws, ∀ (v a : Level) (b : Option Level),
      d = Draw.birth v a b → v ≠ r.pivot := by
  intro d hd v a b he e
  have hv : v ∈ r.path.freeSlots := by
    refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
    rw [he]
    simp [Draw.fresh]
  exact freeSlots_disjoint r.template.fresh r.valid hv
    (by rw [e]; exact Finset.mem_insert_of_mem (pivot_mem_hist r))

private theorem allowed_between {X : Type} (R : Route X) (pv : Level)
    (hv : ∀ d ∈ R.draws, ∀ (v a : Level) (b : Option Level),
      d = Draw.birth v a b → v ≠ pv)
    (ρx ρz ρy : Times)
    (hxz : ∀ w, ρx w ≤ ρz w) (hzy : ∀ w, ρz w ≤ ρy w)
    (hfix : ∀ w, w ≠ pv → ρx w = ρy w)
    (hx : R.allowed ρx) (hy : R.allowed ρy) : R.allowed ρz := by
  intro d hd
  have hx' := hx d hd
  have hy' := hy d hd
  cases d with
  | stay => trivial
  | join p k => trivial
  | birth v a b =>
    have hvp : v ≠ pv := hv _ hd v a b rfl
    have e1 : ρx v = ρy v := hfix v hvp
    have e2 : ρz v = ρy v := le_antisymm (hzy v) (by rw [← e1]; exact hxz v)
    have e3 : ρx v = ρz v := e1.trans e2.symm
    cases b with
    | none =>
      simp only [Draw.Allows, Draw.domain, Set.mem_Ioc] at hx' hy' ⊢
      exact ⟨by rw [e2]; exact lt_of_le_of_lt (hzy a) hy'.1, by rw [e2]; exact hy'.2⟩
    | some b =>
      simp only [Draw.Allows, Draw.domain, Set.mem_Ioo] at hx' hy' ⊢
      exact ⟨by rw [e2]; exact lt_of_le_of_lt (hzy a) hy'.1,
        by rw [← e3]; exact lt_of_lt_of_le hx'.2 (hxz b)⟩

private theorem cell_ordConnected (r : VRoute) (σ : Times) : (r.cell σ).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  obtain ⟨hxP, hxS⟩ := hx
  obtain ⟨hyP, hyS⟩ := hy
  obtain ⟨hxz, hzy⟩ := hz
  have hxI : (0:ℝ) < (x:ℝ) ∧ (x:ℝ) < 1 := hxP
  have hyI : (0:ℝ) < (y:ℝ) ∧ (y:ℝ) < 1 := hyP
  have hxc := (cell_iff r σ x).mp hxS
  have hyc := (cell_iff r σ y).mp hyS
  have hxz' : (x:ℝ) ≤ (z:ℝ) := hxz
  have hzy' : (z:ℝ) ≤ (y:ℝ) := hzy
  have hm1 : ∀ w, r.assignment σ x w ≤ r.assignment σ z w := by
    intro w
    by_cases hw : w = r.pivot
    · subst hw
      rw [asg_pivot r σ x, asg_pivot r σ z]
      exact hxz
    · exact le_of_eq (asg_ne r σ (q := x) (q' := z) hw)
  have hm2 : ∀ w, r.assignment σ z w ≤ r.assignment σ y w := by
    intro w
    by_cases hw : w = r.pivot
    · subst hw
      rw [asg_pivot r σ z, asg_pivot r σ y]
      exact hzy
    · exact le_of_eq (asg_ne r σ (q := z) (q' := y) hw)
  have hfix : ∀ w, w ≠ r.pivot → r.assignment σ x w = r.assignment σ y w :=
    fun w hw => asg_ne r σ (q := x) (q' := y) hw
  have hz0 : (0:Level) < z := lt_of_lt_of_le hxc.1 hxz
  have hza : r.path.allowed (r.assignment σ z) :=
    allowed_between r.path r.pivot (draws_birth_ne r) (r.assignment σ x)
      (r.assignment σ z) (r.assignment σ y) hm1 hm2 hfix hxc.2 hyc.2
  refine Set.mem_inter ?_ ?_
  · show (0:ℝ) < (z:ℝ) ∧ (z:ℝ) < 1
    exact ⟨lt_of_lt_of_le hxI.1 hxz', lt_of_le_of_lt hzy' hyI.2⟩
  · exact (cell_iff r σ z).mpr ⟨hz0, hza⟩

private theorem unique_ok (r : VRoute) :
    r.path.tree.windowForks {r.pivot} = r.pivot ::ₘ 0 := by
  have hT : Multiset.Nodup ((historyTree vLeft vRight r.pivot []).windowForks Set.univ) := by
    show Multiset.Nodup
      ((combTree (Sum.inl vLeft) (Sum.inl vRight) r.pivot []).windowForks Set.univ)
    rw [comb_clocks]
    simp
  have hU := route_unique_clocks r.template.fresh r.valid hT
  exact unique_slot hU ((route_has_slot r.valid r.pivot).mpr (Or.inr (pivot_mem_hist r)))

public theorem VariationCoordinates : SKSharp.EL.VariationCoordinatesStatement := by
  intro r
  exact
    { labels := labels_eq r
      unique := unique_ok r
      free := fun _ hl => slot_free r hl
      ordered := fun σ => cell_ordConnected r σ
      reads := fun σ q _ hl => reads_ok r σ q hl }

end SKSharp.EarlyLong.Proofs
