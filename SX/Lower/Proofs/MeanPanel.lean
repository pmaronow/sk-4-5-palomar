module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

noncomputable section

private abbrev MpName := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName 0)

private def mpPivot : SKUpper.Level := ⟨1/2, by norm_num⟩

private def mpLevels : List SKUpper.Level :=
  [⟨1/4, by norm_num⟩, ⟨1/8, by norm_num⟩, ⟨3/4, by norm_num⟩, ⟨3/8, by norm_num⟩]

private def mpSlots (i j : ℕ) : List (MpName × SKUpper.Level) :=
  List.zip (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName 0))
    ({i, j} : Finset ℕ)) mpLevels

private theorem mpTags_length (i j : ℕ) (hij : i ≠ j) :
    (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName 0))
      ({i, j} : Finset ℕ)).length = 4 := by
  have hp : ∀ k : ℕ, (SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName 0) k).length = 2 :=
    fun k => rfl
  rw [SKSharp.Cavity.tags_len hp, Finset.card_pair hij]

private theorem mpSlots_length (i j : ℕ) (hij : i ≠ j) : (mpSlots i j).length = 4 := by
  unfold mpSlots
  rw [List.length_zip, mpTags_length i j hij]
  rfl

private theorem mpSlots_fst (i j : ℕ) (hij : i ≠ j) :
    (mpSlots i j).map Prod.fst =
      SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName 0))
        ({i, j} : Finset ℕ) := by
  unfold mpSlots
  exact List.map_fst_zip (by rw [mpTags_length i j hij]; rfl)

private theorem mpSlots_snd (i j : ℕ) (hij : i ≠ j) :
    (mpSlots i j).map Prod.snd = mpLevels := by
  unfold mpSlots
  exact List.map_snd_zip (by rw [mpTags_length i j hij]; rfl)

private theorem mpLevels_nodup : mpLevels.Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  simp only [mpLevels, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
  norm_num

private theorem mpLevels_val {x : SKUpper.Level} (hx : x ∈ mpLevels) :
    (x : ℝ) = 1/4 ∨ (x : ℝ) = 1/8 ∨ (x : ℝ) = 3/4 ∨ (x : ℝ) = 3/8 := by
  simp only [mpLevels, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

private theorem zero_val : ((0 : SKUpper.Level) : ℝ) = 0 := rfl

private theorem one_val : ((1 : SKUpper.Level) : ℝ) = 1 := rfl

private theorem pivot_val : (mpPivot : ℝ) = 1/2 := rfl

private theorem pivot_ne_zero : mpPivot ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  rw [pivot_val, zero_val] at this
  norm_num at this

private theorem pivot_ne_one : mpPivot ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  rw [pivot_val, one_val] at this
  norm_num at this

private theorem mpLevels_ne {x : SKUpper.Level} (hx : x ∈ mpLevels) :
    x ≠ 0 ∧ x ≠ 1 ∧ x ≠ mpPivot := by
  have hv := mpLevels_val hx
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, zero_val] at hv; norm_num at hv
  · rw [h, one_val] at hv; norm_num at hv
  · rw [h, pivot_val] at hv; norm_num at hv

private theorem mpTree : SKSharp.Heat.Sites.historyTree (O := SKSharp.JointName 0)
    ((none, false) : SKSharp.JointName 0) ((none, true) : SKSharp.JointName 0) mpPivot [] =
    SKSharp.Scalar.scalarPairTree (Sum.inl ((none, false) : SKSharp.JointName 0))
      (Sum.inl ((none, true) : SKSharp.JointName 0)) mpPivot := rfl

private theorem mpNames : (SKSharp.Heat.Sites.historyTree (O := SKSharp.JointName 0)
    ((none, false) : SKSharp.JointName 0) ((none, true) : SKSharp.JointName 0) mpPivot []).labels =
    (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName 0)).val := by
  rw [mpTree, SKSharp.Scalar.scalarPairTree_labels]
  simp only [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active, Finset.map_empty,
    Finset.union_empty, Finset.map_val]
  have he : (Finset.univ : Finset (SKSharp.JointName 0)).val =
      (none, false) ::ₘ (none, true) ::ₘ 0 := by decide
  rw [he]
  simp

private theorem mpForks : (SKSharp.Heat.Sites.historyTree (O := SKSharp.JointName 0)
    ((none, false) : SKSharp.JointName 0) ((none, true) : SKSharp.JointName 0) mpPivot []).forkNodes =
    {mpPivot} := by
  rw [mpTree]
  simp [SKSharp.Scalar.scalarPairTree, SKSharp.Heat.CompactTree.forkNodes,
    SKSharp.Heat.CompactTree.forestForkNodes, SKSharp.Heat.CompactTree.twig]

private theorem mpSize : (SKSharp.Heat.Sites.historyTree (O := SKSharp.JointName 0)
    ((none, false) : SKSharp.JointName 0) ((none, true) : SKSharp.JointName 0) mpPivot []).size
    = 3 := rfl

private def mpPanel (i j : ℕ) (hij : i ≠ j) : SKSharp.Low.MeanPanel i j where
  p := mpPivot
  slots := mpSlots i j
  comb :=
    { names := mpNames
      unique := by simp
      root := by
        rw [mpForks, Finset.mem_singleton]
        exact fun h => pivot_ne_zero h.symm
      root_top := by
        intro h
        have := congrArg Subtype.val h
        rw [zero_val, one_val] at this
        norm_num at this
      top := by
        rw [mpForks, Finset.mem_singleton]
        exact fun h => pivot_ne_one h.symm
      fresh := by
        unfold SKSharp.Heat.Placement.Unused
        refine ⟨?_, fun z hz => ?_⟩
        · rw [mpSlots_snd i j hij]
          exact mpLevels_nodup
        · have hz' : z.2 ∈ mpLevels := by
            rw [← mpSlots_snd i j hij]
            exact List.mem_map_of_mem hz
          rw [mpForks, Finset.mem_singleton]
          obtain ⟨h0, _, hp⟩ := mpLevels_ne hz'
          exact ⟨h0, hp⟩
      tags_eq := mpSlots_fst i j hij
      slots_top := by
        intro z hz hz1
        have hz' : z.2 ∈ mpLevels := by
          rw [← mpSlots_snd i j hij]
          exact List.mem_map_of_mem hz
        exact (mpLevels_ne hz').2.1 hz1 }
  arity := mpSlots_length i j hij

public theorem MeanPanel : SKSharp.Low.MeanPanelStatement := by
  refine ⟨18, fun i j hij => ⟨mpPanel i j hij, ?_⟩⟩
  have hlen : (SKSharp.Low.MeanPanel.list (mpPanel i j hij)).length ≤
      (SKSharp.Heat.Placement.routes 0 (mpSlots i j)
        (SKSharp.Low.MeanPanel.base (mpPanel i j hij))).length :=
    List.length_filter_le _ _
  have hr := SKSharp.Heat.Placement.route_count 0 (mpSlots i j)
    (SKSharp.Low.MeanPanel.base (mpPanel i j hij))
  have hsz : (SKSharp.Low.MeanPanel.base (mpPanel i j hij)).size = 3 := mpSize
  rw [hsz, mpSlots_length i j hij] at hr
  exact hlen.trans (hr.trans (by norm_num : (2 * (3 + 2 * 4)) ^ 4 ≤ 2 ^ 18))

end

end SKSharp.Lower.Proofs
