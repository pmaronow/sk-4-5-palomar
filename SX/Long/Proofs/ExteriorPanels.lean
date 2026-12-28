module
public import SX.Long.Statements.Exterior

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig

noncomputable section

private abbrev lv (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Level := ⟨r, ⟨h0, h1⟩⟩

private theorem lv_val (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ((lv r h0 h1 : Level) : ℝ) = r := rfl

private theorem zero_val : ((0 : Level) : ℝ) = 0 := rfl

private theorem one_val : ((1 : Level) : ℝ) = 1 := rfl

private theorem level_eq {p q : Level} : p = q ↔ (p : ℝ) = (q : ℝ) :=
  ⟨fun e => congrArg (fun z : Level => (z : ℝ)) e, fun e => Subtype.ext e⟩

private abbrev oldL : Level := lv (1/7) (by norm_num) (by norm_num)
private abbrev pivL : Level := lv (2/7) (by norm_num) (by norm_num)
private abbrev s3 : Level := lv (3/7) (by norm_num) (by norm_num)
private abbrev s4 : Level := lv (4/7) (by norm_num) (by norm_num)
private abbrev s5 : Level := lv (5/7) (by norm_num) (by norm_num)
private abbrev s6 : Level := lv (6/7) (by norm_num) (by norm_num)

private abbrev slotsOf (x y : ℕ) :
    List (SKSharp.Heat.MarkedNames.Name SKSharp.LongTwig.O × Level) :=
  [(mark x false, s3), (mark x true, s4), (mark y false, s5), (mark y true, s6)]

private theorem slot_val {x y : ℕ} {z : SKSharp.Heat.MarkedNames.Name SKSharp.LongTwig.O × Level}
    (hz : z ∈ slotsOf x y) : z.2 = s3 ∨ z.2 = s4 ∨ z.2 = s5 ∨ z.2 = s6 := by
  simp [slotsOf] at hz
  rcases hz with h | h | h | h <;> simp [h]

private theorem fork_iff (r : Level) :
    r ∈ (historyTree (SKSharp.LongTwig.current false) (SKSharp.LongTwig.current true) pivL
      (SKSharp.Long.Exterior.history oldL)).forkNodes ↔ r = oldL ∨ r = pivL := by
  rw [comb_forks]
  simp [SKSharp.Long.Exterior.history]

private theorem names_ok :
    (historyTree (SKSharp.LongTwig.current false) (SKSharp.LongTwig.current true) pivL
      (SKSharp.Long.Exterior.history oldL)).labels =
      (SKSharp.Heat.Sites.emptyNames SKSharp.LongTwig.O).val := by
  rw [comb_labels]
  have he : (Finset.univ : Finset SKSharp.LongTwig.O).val =
      (some 0, false) ::ₘ (some 0, true) ::ₘ (none, false) ::ₘ (none, true) ::ₘ 0 := by
    decide
  simp only [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active, Finset.map_empty,
    Finset.union_empty, Finset.map_val, he, SKSharp.Long.Exterior.history,
    SKSharp.LongTwig.side, SKSharp.LongTwig.current]
  rfl

private theorem unique_ok : (pivL :: (SKSharp.Long.Exterior.history oldL).map Prod.fst).Nodup := by
  norm_num [SKSharp.Long.Exterior.history, List.nodup_cons, level_eq, lv_val, oldL, pivL]

private theorem root_ok : (0 : Level) ∉
    (historyTree (SKSharp.LongTwig.current false) (SKSharp.LongTwig.current true) pivL
      (SKSharp.Long.Exterior.history oldL)).forkNodes := by
  rw [fork_iff]
  norm_num [level_eq, zero_val, lv_val, oldL, pivL]

private theorem root_top_ok : (0 : Level) ≠ 1 := by
  norm_num [level_eq, zero_val, one_val]

private theorem top_ok : (1 : Level) ∉
    (historyTree (SKSharp.LongTwig.current false) (SKSharp.LongTwig.current true) pivL
      (SKSharp.Long.Exterior.history oldL)).forkNodes := by
  rw [fork_iff]
  norm_num [level_eq, one_val, lv_val, oldL, pivL]

private theorem fresh_ok (x y : ℕ) : Unused (0 : Level)
    (historyTree (SKSharp.LongTwig.current false) (SKSharp.LongTwig.current true) pivL
      (SKSharp.Long.Exterior.history oldL)) (slotsOf x y) := by
  refine ⟨?_, ?_⟩
  · norm_num [slotsOf, List.nodup_cons, level_eq, lv_val, s3, s4, s5, s6]
  · intro z hz
    have hv := slot_val hz
    rcases hv with h | h | h | h <;> rw [h] <;>
      exact ⟨by norm_num [level_eq, zero_val, lv_val, s3, s4, s5, s6],
        by rw [fork_iff]; norm_num [level_eq, lv_val, oldL, pivL, s3, s4, s5, s6]⟩

private theorem slots_top_ok (x y : ℕ) : ∀ z ∈ slotsOf x y, z.2 ≠ 1 := by
  intro z hz
  rcases slot_val hz with h | h | h | h <;> rw [h] <;>
    norm_num [level_eq, one_val, lv_val, s3, s4, s5, s6]

private theorem comb_ok (x y : ℕ)
    (hord : tags (marks (O := SKSharp.LongTwig.O)) ({x, y} : Finset ℕ) = marks x ++ marks y) :
    CombPanel (SKSharp.LongTwig.current false) (SKSharp.LongTwig.current true) pivL 0
      (SKSharp.Long.Exterior.history oldL) (slotsOf x y) ({x, y} : Finset ℕ) where
  names := names_ok
  unique := unique_ok
  root := root_ok
  root_top := root_top_ok
  top := top_ok
  fresh := fresh_ok x y
  tags_eq := by rw [hord]; rfl
  slots_top := slots_top_ok x y

private def mkPanel (x y : ℕ) (hne : x ≠ y)
    (hord : tags (marks (O := SKSharp.LongTwig.O)) ({x, y} : Finset ℕ) = marks x ++ marks y) :
    SKSharp.Long.Exterior.Panel where
  i := x
  j := y
  ne := hne
  old := oldL
  pivot := pivL
  slots := slotsOf x y
  comb := comb_ok x y hord
  order := hord

private theorem exists_panel (I : SKSharp.Long.Exterior.Selected) :
    ∃ f : SKSharp.Long.Exterior.Panel, I.val = {f.i, f.j} := by
  have hc : I.val.card = 2 := (Finset.mem_powersetCard.mp I.property).2
  have hlen : I.val.toList.length = 2 := by rw [Finset.length_toList, hc]
  obtain ⟨x, y, hL⟩ := List.length_eq_two.mp hlen
  have hnd := Finset.nodup_toList I.val
  rw [hL] at hnd
  have hne : x ≠ y := by simpa using hnd
  have hmem : ∀ z, z ∈ I.val ↔ z = x ∨ z = y := by
    intro z
    rw [← Finset.mem_toList, hL]
    simp
  have hIeq : I.val = ({x, y} : Finset ℕ) := by
    ext z
    rw [hmem z]
    simp
  have hord : tags (marks (O := SKSharp.LongTwig.O)) ({x, y} : Finset ℕ) =
      marks x ++ marks y := by
    rw [← hIeq]
    simp [tags, hL]
  exact ⟨mkPanel x y hne hord, hIeq⟩

public theorem ExteriorPanels : SKSharp.Long.Exterior.PanelsStatement := by
  have key : ∀ I : SKSharp.Long.Exterior.Selected,
      ∃ f : SKSharp.Long.Exterior.Panel, I.val = {f.i, f.j} :=
    exists_panel
  choose book hbook using key
  exact ⟨book, hbook⟩

end

end SKSharp.Long.Proofs
