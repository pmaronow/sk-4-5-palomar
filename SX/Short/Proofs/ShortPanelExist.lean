module
public import SX.Short.Statements.Panel

namespace SKSharp.Short.Proofs

open scoped Classical

private abbrev LV := Set.Elem SKUpper.Level
private abbrev JN (k : ℕ) := SKSharp.JointName k
private abbrev NM (k : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName k)

private abbrev HT (k : ℕ) (p : LV) (bs : SKSharp.Heat.Placement.Observations (NM k)) :=
  SKSharp.Heat.Sites.historyTree ((none, false) : JN k) ((none, true) : JN k) p bs

private noncomputable def sk01Lev (n : ℕ) : LV :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩

private lemma sk01_lt_val {m n : ℕ} (h : m < n) :
    1 - 1 / ((m : ℝ) + 2) < 1 - 1 / ((n : ℝ) + 2) := by
  have hmn : (m : ℝ) < n := by exact_mod_cast h
  have : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

private lemma sk01_lt {m n : ℕ} (h : m < n) : sk01Lev m < sk01Lev n :=
  Subtype.coe_lt_coe.mp (sk01_lt_val h)

private lemma sk01_ne {m n : ℕ} (h : m ≠ n) : sk01Lev m ≠ sk01Lev n := by
  rcases Nat.lt_or_gt_of_ne h with hl | hl
  · exact (sk01_lt hl).ne
  · exact (sk01_lt hl).ne'

private lemma sk01_inj {m n : ℕ} (e : sk01Lev m = sk01Lev n) : m = n := by
  by_contra hne
  exact sk01_ne hne e

private lemma sk01_pos (n : ℕ) : (0 : LV) < sk01Lev n := by
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  exact Subtype.coe_lt_coe.mp (show (0:ℝ) < 1 - 1 / ((n : ℝ) + 2) by linarith)

private lemma sk01_lt_one (n : ℕ) : sk01Lev n < (1 : LV) := by
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  exact Subtype.coe_lt_coe.mp (show 1 - 1 / ((n : ℝ) + 2) < (1:ℝ) by linarith)

private lemma sk01_ne_zero (n : ℕ) : sk01Lev n ≠ 0 := (sk01_pos n).ne'

private lemma sk01_ne_one (n : ℕ) : sk01Lev n ≠ 1 := (sk01_lt_one n).ne

private lemma sk01_zero_ne_one : (0 : LV) ≠ 1 := (lt_trans (sk01_pos 0) (sk01_lt_one 0)).ne

private noncomputable abbrev sk01V (h : ℕ) : Fin h → LV := fun i => sk01Lev i.val
private noncomputable abbrev sk01Slot (h j : ℕ) : LV := sk01Lev (h + 1 + j)
private noncomputable abbrev sk01Slots (h a : ℕ) : List LV :=
  (List.range (2 * a)).map (sk01Slot h)
private noncomputable abbrev sk01Tags (h a : ℕ) : List (NM h × LV) :=
  (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := JN h)) (Finset.range a)).zip
    (sk01Slots h a)

private lemma sk01_tags_length (h a : ℕ) :
    (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := JN h)) (Finset.range a)).length
      = 2 * a := by
  unfold SKSharp.Cavity.tags
  rw [List.length_flatMap]
  simp [SKSharp.Heat.MarkedNames.marks, Finset.length_toList, Finset.card_range]
  omega

private lemma sk01_slots_length (h a : ℕ) : (sk01Slots h a).length = 2 * a := by
  simp [sk01Slots]

private lemma sk01_slot_inj (h : ℕ) : Function.Injective (sk01Slot h) := by
  intro i j hij
  by_contra hne
  exact sk01_ne (by omega) hij

private lemma sk01_nodup_slots (h a : ℕ) : (sk01Slots h a).Nodup :=
  List.Nodup.map (sk01_slot_inj h) List.nodup_range

private lemma sk01_snd (h a : ℕ) : (sk01Tags h a).map Prod.snd = sk01Slots h a :=
  List.map_snd_zip (by simp [sk01_tags_length])

private lemma sk01_fst (h a : ℕ) :
    (sk01Tags h a).map Prod.fst
      = SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := JN h)) (Finset.range a) :=
  List.map_fst_zip (by simp [sk01_tags_length])

private lemma sk01_map_fst {k : ℕ} (v : Fin k → LV) :
    (SKSharp.jointPast v).map Prod.fst = List.ofFn v := by
  simp [SKSharp.jointPast, List.map_ofFn, Function.comp_def]

private lemma sk01_mem_forks {k : ℕ} (v : Fin k → LV) (p c : LV) :
    c ∈ (HT k p (SKSharp.jointPast v)).forkNodes ↔ c = p ∨ ∃ i, v i = c := by
  rw [SKSharp.Heat.Placement.comb_forks, sk01_map_fst, List.mem_ofFn]
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inr ⟨i, hi⟩
    · exact Or.inl h
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inr h
    · exact Or.inl ⟨i, hi⟩

private lemma sk01_labels {k : ℕ} (v : Fin k → LV) (p : LV) :
    (HT k p (SKSharp.jointPast v)).labels = (SKSharp.Heat.Sites.emptyNames (JN k)).val := by
  show (SKSharp.Heat.Placement.combTree (Sum.inl ((none, false) : JN k))
    (Sum.inl ((none, true) : JN k)) p (SKSharp.jointPast v)).labels = _
  rw [SKSharp.Heat.Placement.comb_labels]
  have hmemL : ∀ a : NM k, a ∈ (SKSharp.jointPast v).flatMap (fun z => [z.2.1, z.2.2]) ++
      [Sum.inl ((none, false) : JN k), Sum.inl ((none, true) : JN k)] ↔
        ∃ c : JN k, a = Sum.inl c := by
    intro a
    constructor
    · intro ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.mp ha
        unfold SKSharp.jointPast at hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw'
        rcases hw' with rfl | rfl
        · exact ⟨(some i, false), rfl⟩
        · exact ⟨(some i, true), rfl⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨(none, false), rfl⟩
        · exact ⟨(none, true), rfl⟩
    · rintro ⟨⟨o, b⟩, rfl⟩
      cases o with
      | none =>
        apply List.mem_append_right
        cases b <;> simp
      | some i =>
        apply List.mem_append_left
        have hw : ((v i, Sum.inl ((some i, false) : JN k), Sum.inl ((some i, true) : JN k))
            : LV × NM k × NM k) ∈ SKSharp.jointPast v := by
          unfold SKSharp.jointPast
          exact List.mem_ofFn.mpr ⟨i, rfl⟩
        refine List.mem_flatMap.mpr ⟨_, hw, ?_⟩
        cases b <;> simp
  have hmemE : ∀ a : NM k, a ∈ SKSharp.Heat.Sites.emptyNames (JN k) ↔
      ∃ c : JN k, a = Sum.inl c := by
    intro a
    cases a with
    | inl c => simp [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active]
    | inr c => simp [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active]
  have hfm : ((SKSharp.jointPast v).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun w hw => ?_, ?_⟩
    · unfold SKSharp.jointPast at hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      simp
    · unfold SKSharp.jointPast
      rw [List.pairwise_ofFn]
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      simp only [Function.onFun, List.disjoint_left]
      intro a ha hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h
      all_goals (try simp at h)
      all_goals exact hne h
  have hLnd : (List.flatMap (fun z : SKSharp.Heat.ClockLevel × NM k × NM k => [z.2.1, z.2.2])
      (SKSharp.jointPast v) ++
      [Sum.inl ((none, false) : JN k), Sum.inl ((none, true) : JN k)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hfm, by simp, fun a ha b hb => ?_⟩
    obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.mp ha
    unfold SKSharp.jointPast at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw' hb
    rcases hw' with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have e : ((List.flatMap (fun z : SKSharp.Heat.ClockLevel × NM k × NM k => [z.2.1, z.2.2])
      (SKSharp.jointPast v) : List (NM k)) : Multiset (NM k)) +
      (Sum.inl ((none, false) : JN k) ::ₘ Sum.inl ((none, true) : JN k) ::ₘ 0) =
      ((List.flatMap (fun z : SKSharp.Heat.ClockLevel × NM k × NM k => [z.2.1, z.2.2])
        (SKSharp.jointPast v) ++
        [Sum.inl ((none, false) : JN k), Sum.inl ((none, true) : JN k)] : List (NM k)) :
          Multiset (NM k)) := by
    rfl
  rw [e]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hLnd)
    (SKSharp.Heat.Sites.emptyNames (JN k)).nodup).mpr ?_
  intro a
  rw [Multiset.mem_coe, Finset.mem_val, hmemE a]
  exact hmemL a

private lemma sk01_unique (h : ℕ) :
    (sk01Lev h :: (SKSharp.jointPast (sk01V h)).map Prod.fst).Nodup := by
  rw [sk01_map_fst, List.nodup_cons]
  refine ⟨fun hm => ?_, List.nodup_ofFn.mpr ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    have hi' : i.val < h := i.isLt
    exact sk01_ne (by omega) hi
  · intro i j hij
    exact Fin.ext (sk01_inj hij)

private lemma sk01_zero_not_fork (h : ℕ) :
    (0 : LV) ∉ (HT h (sk01Lev h) (SKSharp.jointPast (sk01V h))).forkNodes := by
  intro hmem
  rcases (sk01_mem_forks (sk01V h) (sk01Lev h) 0).mp hmem with e | ⟨i, hi⟩
  · exact sk01_ne_zero h e.symm
  · exact sk01_ne_zero i.val hi

private lemma sk01_one_not_fork (h : ℕ) :
    (1 : LV) ∉ (HT h (sk01Lev h) (SKSharp.jointPast (sk01V h))).forkNodes := by
  intro hmem
  rcases (sk01_mem_forks (sk01V h) (sk01Lev h) 1).mp hmem with e | ⟨i, hi⟩
  · exact sk01_ne_one h e.symm
  · exact sk01_ne_one i.val hi

private lemma sk01_fresh (h a : ℕ) :
    SKSharp.Heat.Placement.Unused (0 : SKSharp.Heat.ClockLevel)
      (HT h (sk01Lev h) (SKSharp.jointPast (sk01V h))) (sk01Tags h a) := by
  refine ⟨by rw [sk01_snd]; exact sk01_nodup_slots h a, fun z hz => ?_⟩
  have hz' : z.2 ∈ sk01Slots h a := by
    rw [← sk01_snd]
    exact List.mem_map_of_mem hz
  obtain ⟨j, -, hj⟩ := List.mem_map.mp hz'
  rw [← hj]
  refine ⟨sk01_ne_zero _, fun hmem => ?_⟩
  rcases (sk01_mem_forks (sk01V h) (sk01Lev h) (sk01Slot h j)).mp hmem with e | ⟨i, hi⟩
  · exact sk01_ne (by omega) e
  · have hi' : i.val < h := i.isLt
    exact sk01_ne (by omega) hi

private lemma sk01_slots_top (h a : ℕ) : ∀ z ∈ sk01Tags h a, z.2 ≠ (1 : LV) := by
  intro z hz
  have hz' : z.2 ∈ sk01Slots h a := by
    rw [← sk01_snd]
    exact List.mem_map_of_mem hz
  obtain ⟨j, -, hj⟩ := List.mem_map.mp hz'
  rw [← hj]
  exact sk01_ne_one _

private lemma sk01_valid (h a : ℕ) :
    SKSharp.Heat.Sites.CombPanel ((none, false) : JN h) ((none, true) : JN h) (sk01Lev h) 0
      (SKSharp.jointPast (sk01V h)) (sk01Tags h a) (Finset.range a) :=
  SKSharp.Heat.Sites.CombPanel.mk (sk01_labels (sk01V h) (sk01Lev h))
    (sk01_unique h) (sk01_zero_not_fork h) sk01_zero_ne_one (sk01_one_not_fork h)
    (sk01_fresh h a) (sk01_fst h a) (sk01_slots_top h a)

private lemma sk01_ordered (h : ℕ) : (List.ofFn (sk01V h) ++ [sk01Lev h]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_ofFn.mpr fun i j hij => sk01_lt (show i.val < j.val from hij),
    List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  rw [List.mem_singleton.mp hy]
  exact sk01_lt (show i.val < h from i.isLt)

private lemma sk01_interior (h : ℕ) :
    ∀ q ∈ List.ofFn (sk01V h) ++ [sk01Lev h], q ∈ Set.Ioo (0 : LV) 1 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact Set.mem_Ioo.mpr ⟨sk01_pos _, sk01_lt_one _⟩
  · rw [List.mem_singleton.mp hq]
    exact Set.mem_Ioo.mpr ⟨sk01_pos _, sk01_lt_one _⟩

private noncomputable def sk01Panel (h a : ℕ) : SKSharp.ShortPanel h a :=
  ⟨sk01V h, sk01Lev h, sk01Tags h a, sk01_ordered h, sk01_interior h, sk01_valid h a⟩

public theorem ShortPanelExist : SKSharp.ShortPanelExistStatement := by
  unfold SKSharp.ShortPanelExistStatement
  intro h a _
  exact ⟨sk01Panel h a⟩

end SKSharp.Short.Proofs
