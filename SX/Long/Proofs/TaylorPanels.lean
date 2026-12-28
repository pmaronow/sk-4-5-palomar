module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set QuantitativePaper SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.CompactRow SKSharp.Heat.MarkedNames
open SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Cavity SKSharp.Long SKSharp.Long.Taylor
open SKSharp.UpperFlank

noncomputable section

private instance levelInfinite : Infinite SKUpper.Level :=
  (Set.Icc_infinite (show (0:ℝ) < 1 by norm_num)).to_subtype

private theorem exists_levels (S : Finset SKUpper.Level) (n : ℕ) :
    ∃ cs : List SKUpper.Level, cs.length = n ∧ cs.Nodup ∧ ∀ c ∈ cs, c ∉ S := by
  induction n with
  | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
  | succ n ih =>
    obtain ⟨cs, hlen, hnd, hout⟩ := ih
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S ∪ cs.toFinset)
    refine ⟨c :: cs, by simp [hlen], ?_, ?_⟩
    · exact List.nodup_cons.mpr
        ⟨fun hm => hc (Finset.mem_union_right _ (List.mem_toFinset.mpr hm)), hnd⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fun h => hc (Finset.mem_union_left _ h)
      · exact hout x hx'

private def tagList (I : Finset ℕ) : List (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName 1)) :=
  SKSharp.Cavity.tags SKSharp.Heat.MarkedNames.marks I

private theorem tagList_length (I : Finset ℕ) (hI : I.card = 3) : (tagList I).length = 6 := by
  unfold tagList
  rw [SKSharp.Heat.CompactRow.tags_card, hI]

private theorem jointPast_map_fst (u : Fin 1 → SKUpper.Level) :
    (SKSharp.jointPast u).map Prod.fst = [u 0] := by
  simp [SKSharp.jointPast]

private theorem jointNames_labels (p : SKUpper.Level) (u : Fin 1 → SKUpper.Level) :
    (SKSharp.Heat.Placement.combTree (Sum.inl ((none, false) : SKSharp.JointName 1))
        (Sum.inl ((none, true) : SKSharp.JointName 1)) p (SKSharp.jointPast u)).labels =
      (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName 1)).val := by
  rw [SKSharp.Heat.Placement.comb_labels]
  have he : (Finset.univ : Finset (SKSharp.JointName 1)).val =
      (none, false) ::ₘ (none, true) ::ₘ (some 0, false) ::ₘ (some 0, true) ::ₘ 0 := by
    decide
  simp only [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active,
    Finset.map_empty, Finset.union_empty, Finset.map_val, he]
  rw [add_comm]
  simp [SKSharp.jointPast]
  decide

public theorem TaylorPanels : SKSharp.Long.Taylor.PanelsStatement := by
  unfold SKSharp.Long.Taylor.PanelsStatement
  intro d hd t hcut
  unfold SKSharp.Long.Taylor.Panels
  intro z hz I hI
  have hAt1 : z.1 ∈ Ioo (0:SKUpper.Level) 1 := hz.2.1.1
  have hAt2 : z.2 ∈ Ioo (0:SKUpper.Level) 1 := hz.2.2.1.1
  have hz1pos : (0:SKUpper.Level) < z.1 := hAt1.1
  have hz1lt : z.1 < (1:SKUpper.Level) := hAt1.2
  have hz2pos : (0:SKUpper.Level) < z.2 := hAt2.1
  have hz2lt : z.2 < (1:SKUpper.Level) := hAt2.2
  have hzlt : z.2 < z.1 := hz.1
  have hne01 : (0:SKUpper.Level) ≠ 1 := ne_of_lt (hz2pos.trans hz2lt)
  have hz1ne : z.1 ≠ z.2 := hzlt.ne'
  have hH0 : (0:ℝ) < d.H := hd.signs.2.2.2.1
  have hord : (oldTree d z).orderedForks := by
    have hS : SKSharp.Heat.Placement.StrictAt (0:SKUpper.Level) (oldTree d z) := by
      unfold oldTree SKSharp.jointTree
      rw [SKSharp.Heat.Placement.comb_order]
      rw [jointPast_map_fst]
      simp [args, List.pairwise_cons, hz2pos, hz1pos, hzlt]
    exact hS.2
  have hsize : (oldTree d z).size = 6 := by
    unfold oldTree SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_size]
    simp [SKSharp.jointPast, args]
  have hL0 : (tagList I).length = 6 := tagList_length I hI
  obtain ⟨cs, hcsLen, hcsNodup, hcsOut⟩ :=
    exists_levels (insert (0:SKUpper.Level) (insert 1 (oldTree d z).forkNodes)) 6
  have hcS : ∀ c ∈ cs, c ≠ 0 ∧ c ≠ 1 ∧ c ∉ (oldTree d z).forkNodes := by
    intro c hc
    have h := hcsOut c hc
    simp only [Finset.mem_insert, not_or] at h
    exact h
  have hmemc : ∀ x ∈ (tagList I).zip cs, x.2 ∈ cs :=
    fun x hx => (List.of_mem_zip hx).2
  have hfst : ((tagList I).zip cs).map Prod.fst = tagList I := by
    exact List.map_fst_zip (by omega)
  have hsnd : ((tagList I).zip cs).map Prod.snd = cs := by
    exact List.map_snd_zip (by omega)
  have hlenS : ((tagList I).zip cs).length = 6 := by
    simp [List.length_zip, hL0, hcsLen]
  have hunused : SKSharp.Heat.Placement.Unused 0 (oldTree d z) ((tagList I).zip cs) := by
    unfold SKSharp.Heat.Placement.Unused
    refine ⟨?_, ?_⟩
    · rw [hsnd]
      exact hcsNodup
    · intro x hx
      exact ⟨(hcS x.2 (hmemc x hx)).1, (hcS x.2 (hmemc x hx)).2.2⟩
  have hcomb : SKSharp.Heat.Sites.CombPanel a b z.1 0
      (SKSharp.jointPast (args d.D d.H z).1.1) ((tagList I).zip cs) I := by
    refine
      { names := ?_
        unique := ?_
        root := ?_
        root_top := hne01
        top := ?_
        fresh := hunused
        tags_eq := hfst
        slots_top := fun x hx => (hcS x.2 (hmemc x hx)).2.1 }
    · exact jointNames_labels z.1 (args d.D d.H z).1.1
    · rw [jointPast_map_fst]
      simp [args, hz1ne]
    · intro h
      rcases (SKSharp.Heat.Placement.comb_forks _).mp h with h' | h'
      · rw [jointPast_map_fst] at h'
        have e : (0:SKUpper.Level) = z.2 := by simpa [args] using h'
        exact hz2pos.ne e
      · exact hz1pos.ne h'
    · intro h
      rcases (SKSharp.Heat.Placement.comb_forks _).mp h with h' | h'
      · rw [jointPast_map_fst] at h'
        have e : (1:SKUpper.Level) = z.2 := by simpa [args] using h'
        exact hz2lt.ne e.symm
      · exact hz1lt.ne h'.symm
  have hfin : IsFiniteMeasure (Law d) := by
    unfold Law SKUpper.freeMeasure
    infer_instance
  let w : SKSharp.Heat.CompactWeights := CompactWeights.ofFree d.D.s (Law d)
  have hfinW : IsFiniteMeasure w.free := hfin
  have hw := CompactWeights.ofFree_bounded d.D.s (Law d)
  have hL := CompactWeights.ofFree_left_measurable d.D.s (Law d)
  have hR := CompactWeights.ofFree_right_measurable d.D.s (Law d)
  have hseed : ∀ w, |SKSharp.Long.Taylor.seed d z w| ≤ 2 * d.H := (hcut z hz).2.1
  have hC2 : (0:ℝ) ≤ 2 * d.H := by positivity
  obtain ⟨C, hC, hb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ V,
      ‖SKSharp.Heat.Sites.endpointCubicTest d.D d.ht.1 d.Q id (SKSharp.Long.Taylor.seed d z)
        (SKSharp.Heat.Sites.pair a b) I V‖ ≤ C :=
    ⟨|SKSharp.Heat.Sites.cumulantBound I * (2 * d.H * 2 ^ I.card)|, abs_nonneg _, fun V =>
      (SKSharp.Heat.Sites.endpointCubicTest_bound d.D d.ht.1 d.Q id zero_le_two hC2
        (fun x hx => hx) (SKSharp.Long.Taylor.seed d z) hseed (SKSharp.Heat.Sites.pair a b)
        (fun w => (SKSharp.Heat.Sites.pair_abs a b w).le) I V).trans (le_abs_self _)⟩
  have hf := SKSharp.Heat.Sites.endpointCubicTest_measurable d.D d.ht.1 d.Q id measurable_id
    (fun (_ : Unit) => SKSharp.Long.Taylor.seed d z) (fun _ => measurable_const)
    (SKSharp.Heat.Sites.pair a b)
    (fun w => (SKSharp.Heat.Sites.pair_abs a b w).le) I
  have hlen_bound : (routes 0 ((tagList I).zip cs) (oldTree d z)).length ≤ 36 ^ 6 := by
    have h := SKSharp.Heat.Placement.route_count 0 ((tagList I).zip cs) (oldTree d z)
    rw [hsize, hlenS] at h
    exact h.trans (by norm_num)
  have hrun := SKSharp.Heat.Placement.run_panels (w := w) hw hL hR
    (f := SKSharp.Heat.Sites.endpointCubicTest d.D d.ht.1 d.Q id (SKSharp.Long.Taylor.seed d z)
      (SKSharp.Heat.Sites.pair a b) I) hf hC hb hunused id
  have hretime : (oldTree d z).retimeClocks id = oldTree d z := by
    rfl
  rw [hretime, hfst] at hrun
  have hlit := SKSharp.Heat.Sites.endpointCubicTest_run d.D d.ht.1 d.Q
    (SKSharp.Long.Taylor.seed d z)
    (SKSharp.Heat.Sites.pair a b) I (oldTree d z) hord
  refine ⟨(tagList I).zip cs, ⟨hcomb, hlenS⟩, hlen_bound, ?_, ?_⟩
  · exact hlit.symm.trans hrun
  · intro r hr
    exact SKSharp.Heat.Placement.Route.regular_panel hw hL hR
      (f := SKSharp.Heat.Sites.endpointCubicTest d.D d.ht.1 d.Q id (SKSharp.Long.Taylor.seed d z)
        (SKSharp.Heat.Sites.pair a b) I) hf hC hb hr

end

end SKSharp.Long.Proofs
