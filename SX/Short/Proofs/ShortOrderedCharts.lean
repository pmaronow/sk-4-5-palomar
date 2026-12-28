module
public import SX.Short.Statements.OrderedPanels

namespace SKSharp.Short.Proofs

noncomputable section

open SKUpper SKSharp SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites

private def stampLevel (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Level := ⟨r, h0, h1⟩

private def clockStamp (k : ℕ) : Level :=
  stampLevel (1 / ((k : ℝ) + 5)) (by positivity) (by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_le_one (by positivity)]
    linarith)

private def qStamp : Level := stampLevel (1 / 4) (by norm_num) (by norm_num)
private def pStamp : Level := stampLevel (1 / 2) (by norm_num) (by norm_num)

private theorem clockStamp_val (k : ℕ) :
    ((clockStamp k : Level) : ℝ) = 1 / ((k : ℝ) + 5) := rfl

private theorem qStamp_val : ((qStamp : Level) : ℝ) = 1 / 4 := rfl

private theorem pStamp_val : ((pStamp : Level) : ℝ) = 1 / 2 := rfl

private theorem level_zero_val : ((0 : Level) : ℝ) = 0 := rfl

private theorem level_one_val : ((1 : Level) : ℝ) = 1 := rfl

private theorem clockStamp_bounds (k : ℕ) :
    0 < ((clockStamp k : Level) : ℝ) ∧ ((clockStamp k : Level) : ℝ) ≤ 1 / 5 := by
  rw [clockStamp_val]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem clockStamp_inj {k m : ℕ} (h : clockStamp k = clockStamp m) : k = m := by
  have hv := congrArg Subtype.val h
  rw [clockStamp_val, clockStamp_val, one_div, one_div, inv_inj] at hv
  have h2 : (k : ℝ) = m := by linarith
  exact_mod_cast h2

private theorem qStamp_pos : (0 : Level) < qStamp := by
  rw [← Subtype.coe_lt_coe]
  norm_num [qStamp_val, level_zero_val]

private theorem qStamp_lt_pStamp : qStamp < pStamp := by
  rw [← Subtype.coe_lt_coe]
  norm_num [qStamp_val, pStamp_val]

private theorem pStamp_lt_one : pStamp < 1 := by
  rw [← Subtype.coe_lt_coe]
  norm_num [pStamp_val, level_one_val]

private def slotsFor (a : ℕ) : List (Name (JointName 1) × Level) :=
  (Finset.range a).toList.flatMap fun i =>
    [(mark i false, clockStamp (2 * i)), (mark i true, clockStamp (2 * i + 1))]

private theorem slotsFor_bounds {a : ℕ} {z : Name (JointName 1) × Level} (hz : z ∈ slotsFor a) :
    0 < ((z.2 : Level) : ℝ) ∧ ((z.2 : Level) : ℝ) ≤ 1 / 5 := by
  unfold slotsFor at hz
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact clockStamp_bounds _
  · exact clockStamp_bounds _

private theorem index_nodup (L : List ℕ) (hL : L.Nodup) :
    (L.flatMap fun i => [2 * i, 2 * i + 1]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, hL.imp fun {i j} hij => ?_⟩
  intro x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  omega

private theorem slotsFor_nodup (a : ℕ) : ((slotsFor a).map Prod.snd).Nodup := by
  have hmap : (slotsFor a).map Prod.snd =
      ((Finset.range a).toList.flatMap fun i => [2 * i, 2 * i + 1]).map clockStamp := by
    simp [slotsFor, List.map_flatMap]
  rw [hmap]
  exact (index_nodup _ (Finset.nodup_toList _)).map fun {_ _} h => clockStamp_inj h

private theorem slot_ne_stamps {a : ℕ} {z : Name (JointName 1) × Level} (hz : z ∈ slotsFor a) :
    z.2 ≠ qStamp ∧ z.2 ≠ pStamp ∧ z.2 ≠ 0 ∧ z.2 ≠ 1 := by
  have hb := slotsFor_bounds hz
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h2 := hb.2
    rw [h, qStamp_val] at h2
    norm_num at h2
  · have h2 := hb.2
    rw [h, pStamp_val] at h2
    norm_num at h2
  · have h1 := hb.1
    rw [h, level_zero_val] at h1
    exact lt_irrefl _ h1
  · have h2 := hb.2
    rw [h, level_one_val] at h2
    norm_num at h2

private theorem hist_forks (q p t : Level) :
    t ∈ (combTree (Sum.inl ((none, false) : JointName 1)) (Sum.inl ((none, true) : JointName 1))
      p (jointPast ![q])).forkNodes ↔ t = q ∨ t = p := by
  rw [comb_forks]
  simp [jointPast]

private theorem hist_unique (q p : Level) (hqp : q < p) :
    (p :: (jointPast ![q]).map Prod.fst).Nodup := by
  have hm : (jointPast ![q]).map Prod.fst = [q] := by simp [jointPast]
  rw [hm]
  exact List.nodup_cons.mpr ⟨by simpa using hqp.ne', by simp⟩

private theorem hist_names (q p : Level) :
    (combTree (Sum.inl ((none, false) : JointName 1)) (Sum.inl ((none, true) : JointName 1))
      p (jointPast ![q])).labels = (emptyNames (JointName 1)).val := by
  rw [comb_labels]
  have hnd : ([Sum.inl (some 0, false), Sum.inl (some 0, true),
      Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))).Nodup := by
    decide
  have hmem : ∀ x : Name (JointName 1),
      x ∈ ([Sum.inl (some 0, false), Sum.inl (some 0, true),
        Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) ↔
      x ∈ emptyNames (JointName 1) := by
    rintro (⟨o, b⟩ | ⟨i, b⟩)
    · refine ⟨fun _ => active_original _ _, fun _ => ?_⟩
      rcases o with _ | ⟨i, hi⟩
      · cases b <;> simp
      · obtain rfl : i = 0 := by omega
        cases b <;> simp
    · have h1 : (Sum.inr (i, b) : Name (JointName 1)) ∉
          ([Sum.inl (some 0, false), Sum.inl (some 0, true),
            Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) := by
        simp
      have h2 : (Sum.inr (i, b) : Name (JointName 1)) ∉ emptyNames (JointName 1) := by
        intro h
        have := (active_mark (O := JointName 1) ∅ i b).mp h
        simp at this
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hfin : (([Sum.inl (some 0, false), Sum.inl (some 0, true),
      Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) :
        Multiset (Name (JointName 1))).toFinset = emptyNames (JointName 1) := by
    ext x
    rw [Multiset.mem_toFinset, Multiset.mem_coe]
    exact hmem x
  have hnodupM : (([Sum.inl (some 0, false), Sum.inl (some 0, true),
      Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) :
        Multiset (Name (JointName 1))).Nodup := Multiset.coe_nodup.mpr hnd
  calc _ = (([Sum.inl (some 0, false), Sum.inl (some 0, true),
        Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) :
          Multiset (Name (JointName 1))) := by rfl
    _ = (([Sum.inl (some 0, false), Sum.inl (some 0, true),
        Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) :
          Multiset (Name (JointName 1))).dedup := (Multiset.dedup_eq_self.mpr hnodupM).symm
    _ = (([Sum.inl (some 0, false), Sum.inl (some 0, true),
        Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName 1))) :
          Multiset (Name (JointName 1))).toFinset.val := (Multiset.toFinset_val _).symm
    _ = (emptyNames (JointName 1)).val := by rw [hfin]

private theorem slots_tags (a : ℕ) :
    (slotsFor a).map Prod.fst = SKSharp.Cavity.tags marks (Finset.range a) := by
  simp only [slotsFor, SKSharp.Cavity.tags, List.map_flatMap, List.map_cons, List.map_nil]
  rfl

public theorem ShortOrderedCharts : SKSharp.ShortOrderedChartsStatement := by
  unfold SKSharp.ShortOrderedChartsStatement
  intro a _
  refine ⟨⟨qStamp, pStamp, slotsFor a, qStamp_pos, qStamp_lt_pStamp, pStamp_lt_one, ?_⟩⟩
  have hq1 : qStamp < 1 := lt_trans qStamp_lt_pStamp pStamp_lt_one
  exact
    { names := hist_names qStamp pStamp
      unique := hist_unique qStamp pStamp qStamp_lt_pStamp
      root := fun h => by
        rw [hist_forks] at h
        rcases h with h | h
        · have h0 := qStamp_pos
          rw [← h] at h0
          exact lt_irrefl _ h0
        · have h0 := lt_trans qStamp_pos qStamp_lt_pStamp
          rw [← h] at h0
          exact lt_irrefl _ h0
      root_top := ne_of_lt (lt_trans qStamp_pos hq1)
      top := fun h => by
        rw [hist_forks] at h
        rcases h with h | h
        · have h0 := hq1
          rw [← h] at h0
          exact lt_irrefl _ h0
        · have h0 := pStamp_lt_one
          rw [← h] at h0
          exact lt_irrefl _ h0
      fresh := ⟨slotsFor_nodup a, fun z hz => ⟨(slot_ne_stamps hz).2.2.1, fun h => by
        rw [hist_forks] at h
        rcases h with h | h
        · exact (slot_ne_stamps hz).1 h
        · exact (slot_ne_stamps hz).2.1 h⟩⟩
      tags_eq := slots_tags a
      slots_top := fun z hz => (slot_ne_stamps hz).2.2.2 }

end

end SKSharp.Short.Proofs
