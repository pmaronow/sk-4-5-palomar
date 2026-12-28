module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open scoped Classical
open MeasureTheory Set Filter

private abbrev LV := Set.Elem SKUpper.Level
private abbrev JN (k : ℕ) := SKSharp.JointName k
private abbrev NM (k : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName k)
private abbrev TT := SKSharp.Heat.Placement.Times

private abbrev HT (k : ℕ) (p : LV) (bs : SKSharp.Heat.Placement.Observations (NM k)) :=
  SKSharp.Heat.Sites.historyTree ((none, false) : JN k) ((none, true) : JN k) p bs

private noncomputable def lev (n : ℕ) : LV :=
  ⟨1 / ((n : ℝ) + 2), by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine Set.mem_Icc.mpr ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]
    linarith⟩

private lemma lev_inj {m n : ℕ} (h : lev m = lev n) : m = n := by
  have h' : 1 / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg Subtype.val h
  rw [one_div, one_div, inv_inj] at h'
  exact_mod_cast (by linarith : (m : ℝ) = n)

private lemma lev_ne_zero (n : ℕ) : lev n ≠ 0 := by
  intro h
  have h' : 1 / ((n : ℝ) + 2) = 0 := congrArg Subtype.val h
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma lev_ne_one (n : ℕ) : lev n ≠ 1 := by
  intro h
  have h' : 1 / ((n : ℝ) + 2) = 1 := congrArg Subtype.val h
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

private lemma zero_ne_one' : (0 : LV) ≠ 1 := by
  intro h
  have h' : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at h'

private noncomputable def pLev : LV := lev 0
private noncomputable def sLev (k : ℕ) (i : Fin k) : LV := lev (i.val + 1)
private noncomputable def slotLev (k : ℕ) (j : Fin 6) : LV := lev (k + 1 + j.val)

private noncomputable abbrev slotsOf (k : ℕ) (A : SKSharp.Cavity.Labels) :=
  (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := JN k)) A).zip (List.ofFn (slotLev k))

private lemma pLev_ne_zero : pLev ≠ 0 := lev_ne_zero 0

private lemma zero_ne_pLev : (0 : LV) ≠ pLev := fun h => lev_ne_zero 0 h.symm

private lemma sLev_inj (k : ℕ) : Function.Injective (sLev k) := by
  intro i j h
  have := lev_inj h
  exact Fin.ext (by omega)

private lemma sLev_ne_p (k : ℕ) (i : Fin k) : sLev k i ≠ pLev := by
  intro h
  have := lev_inj h
  omega

private lemma sLev_ne_zero (k : ℕ) (i : Fin k) : sLev k i ≠ 0 := lev_ne_zero _

private lemma sLev_ne_one (k : ℕ) (i : Fin k) : sLev k i ≠ 1 := lev_ne_one _

private lemma slotLev_inj (k : ℕ) : Function.Injective (slotLev k) := by
  intro i j h
  have := lev_inj h
  exact Fin.ext (by omega)

private lemma slotLev_ne_p (k : ℕ) (j : Fin 6) : slotLev k j ≠ pLev := by
  intro h
  have := lev_inj h
  omega

private lemma slotLev_ne_s (k : ℕ) (j : Fin 6) (i : Fin k) : slotLev k j ≠ sLev k i := by
  intro h
  have := lev_inj h
  have := i.isLt
  omega

private lemma slotLev_ne_zero (k : ℕ) (j : Fin 6) : slotLev k j ≠ 0 := lev_ne_zero _

private lemma slotLev_ne_one (k : ℕ) (j : Fin 6) : slotLev k j ≠ 1 := lev_ne_one _

private noncomputable def oldBase {Z : Type} {k : ℕ} (u : Z → Fin k → LV) (q : Z → LV) (z : Z) : TT :=
  fun r => if r = pLev then q z else if h : ∃ i : Fin k, sLev k i = r then u z h.choose else 0

private lemma oldBase_s {Z : Type} {k : ℕ} (u : Z → Fin k → LV) (q : Z → LV) (z : Z) (i : Fin k) :
    oldBase u q z (sLev k i) = u z i := by
  have h : ∃ j : Fin k, sLev k j = sLev k i := ⟨i, rfl⟩
  show (if sLev k i = pLev then q z else if h : ∃ j : Fin k, sLev k j = sLev k i then u z h.choose else 0) = u z i
  rw [ite_eq_right (sLev_ne_p k i), dite_eq_left h]
  rw [sLev_inj k h.choose_spec]

private lemma oldBase_p {Z : Type} {k : ℕ} (u : Z → Fin k → LV) (q : Z → LV) (z : Z) :
    oldBase u q z pLev = q z := by
  show (if pLev = pLev then q z else if h : ∃ j : Fin k, sLev k j = pLev then u z h.choose else 0) = q z
  rw [ite_eq_left rfl]

private lemma oldBase_zero {Z : Type} {k : ℕ} (u : Z → Fin k → LV) (q : Z → LV) (z : Z) :
    oldBase u q z 0 = 0 := by
  have hn : ¬ ∃ i : Fin k, sLev k i = 0 := by
    rintro ⟨i, hi⟩
    exact sLev_ne_zero k i hi
  show (if (0 : LV) = pLev then q z else if h : ∃ j : Fin k, sLev k j = 0 then u z h.choose else 0) = 0
  rw [ite_eq_right zero_ne_pLev, dite_eq_right hn]

private lemma oldBase_measurable {Z : Type} [MeasurableSpace Z] {k : ℕ} {u : Z → Fin k → LV}
    {q : Z → LV} (hu : Measurable u) (hq : Measurable q) : Measurable (oldBase u q) := by
  refine measurable_pi_iff.mpr fun r => ?_
  by_cases hr : r = pLev
  · have e : (fun z => oldBase u q z r) = q := by
      funext z
      show (if r = pLev then q z else _) = q z
      rw [ite_eq_left hr]
    rw [e]
    exact hq
  · by_cases h : ∃ i : Fin k, sLev k i = r
    · have e : (fun z => oldBase u q z r) = fun z => u z h.choose := by
        funext z
        show (if r = pLev then q z else if h' : ∃ i : Fin k, sLev k i = r then u z h'.choose else _) =
          u z h.choose
        rw [ite_eq_right hr, dite_eq_left h]
      rw [e]
      exact (measurable_pi_apply _).comp hu
    · have e : (fun z => oldBase u q z r) = fun _ => 0 := by
        funext z
        show (if r = pLev then q z else if h' : ∃ i : Fin k, sLev k i = r then u z h'.choose else _) = 0
        rw [ite_eq_right hr, dite_eq_right h]
      rw [e]
      exact measurable_const

private noncomputable def stampXi {Z : Type} {k : ℕ} (N : Set Z) (u : Z → Fin k → LV) (q : Z → LV)
    (x : Z) : TT :=
  if x ∈ N then (fun _ => 0) else oldBase u q x

private lemma stampXi_of_mem {Z : Type} {k : ℕ} {N : Set Z} {u : Z → Fin k → LV} {q : Z → LV}
    {x : Z} (hx : x ∈ N) : stampXi N u q x = fun _ => 0 := ite_eq_left hx

private lemma stampXi_of_nmem {Z : Type} {k : ℕ} {N : Set Z} {u : Z → Fin k → LV} {q : Z → LV}
    {x : Z} (hx : x ∉ N) : stampXi N u q x = oldBase u q x := ite_eq_right hx

private lemma stampXi_measurable {Z : Type} [MeasurableSpace Z] {k : ℕ} {N : Set Z}
    (hN : MeasurableSet N) {u : Z → Fin k → LV} {q : Z → LV} (hu : Measurable u) (hq : Measurable q) :
    Measurable (stampXi N u q) :=
  Measurable.ite hN measurable_const (oldBase_measurable hu hq)

private lemma retime_comb {X : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel) (x y : X)
    (p : SKSharp.Heat.ClockLevel) (b : SKSharp.Heat.Placement.Observations X) :
    SKSharp.Heat.CompactTree.retimeClocks g (SKSharp.Heat.Placement.combTree x y p b) =
      SKSharp.Heat.Placement.combTree x y (g p) (b.map fun z => (g z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil =>
    simp [SKSharp.Heat.Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [SKSharp.Heat.Placement.comb_cons, List.map_cons, SKSharp.Heat.Placement.comb_cons]
    simp only [SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks,
      SKSharp.Heat.CompactTree.retimeTwig, ih]

private lemma strict_retime {X : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (x y : X) (p : SKSharp.Heat.ClockLevel) (b : SKSharp.Heat.Placement.Observations X) :
    SKSharp.Heat.Placement.StrictAt 0 (SKSharp.Heat.CompactTree.retimeClocks g
        (SKSharp.Heat.Placement.combTree x y p b)) ↔
      List.Pairwise (· < ·) (0 :: (b.map (fun z => g z.1) ++ [g p])) := by
  rw [retime_comb, SKSharp.Heat.Placement.comb_order]
  simp [List.map_map, Function.comp_def]

private lemma zero_not_strict {X : Type} (x y : X) (p : SKSharp.Heat.ClockLevel)
    (b : SKSharp.Heat.Placement.Observations X) :
    ¬ SKSharp.Heat.Placement.StrictAt 0 (SKSharp.Heat.CompactTree.retimeClocks (fun _ => 0)
        (SKSharp.Heat.Placement.combTree x y p b)) := by
  intro h
  rw [strict_retime] at h
  exact lt_irrefl _ ((List.pairwise_cons.mp h).1 0 (by simp))

private lemma map_fst_jointPast (k : ℕ) :
    (SKSharp.jointPast (sLev k)).map Prod.fst = List.ofFn (sLev k) := by
  simp [SKSharp.jointPast, List.map_ofFn, Function.comp_def]

private lemma mem_forks_HT {k : ℕ} (p c : LV) :
    c ∈ (HT k p (SKSharp.jointPast (sLev k))).forkNodes ↔ c = p ∨ ∃ i, sLev k i = c := by
  rw [SKSharp.Heat.Placement.comb_forks, map_fst_jointPast, List.mem_ofFn]
  constructor
  · rintro (⟨i, hi⟩ | h)
    · exact Or.inr ⟨i, hi⟩
    · exact Or.inl h
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inr h
    · exact Or.inl ⟨i, hi⟩

private lemma mem_insert_HT {k : ℕ} (c : LV) :
    c ∈ insert (0 : LV) (HT k pLev (SKSharp.jointPast (sLev k))).forkNodes ↔
      c = 0 ∨ c = pLev ∨ ∃ i, sLev k i = c := by
  rw [Finset.mem_insert, mem_forks_HT]

private lemma tags_len {k : ℕ} (A : SKSharp.Cavity.Labels) (hA : A.card = 3) :
    (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := JN k)) A).length = 6 := by
  simp [SKSharp.Cavity.tags, SKSharp.Heat.MarkedNames.marks, List.length_flatMap, hA]

private lemma labels_HT (k : ℕ) (p : LV) :
    (HT k p (SKSharp.jointPast (sLev k))).labels = (SKSharp.Heat.Sites.emptyNames (JN k)).val := by
  show (SKSharp.Heat.Placement.combTree (Sum.inl ((none, false) : JN k)) (Sum.inl ((none, true) : JN k))
    p (SKSharp.jointPast (sLev k))).labels = _
  rw [SKSharp.Heat.Placement.comb_labels]

  have hmemL : ∀ a : NM k, a ∈ (SKSharp.jointPast (sLev k)).flatMap (fun z => [z.2.1, z.2.2]) ++
      [Sum.inl ((none, false) : JN k), Sum.inl ((none, true) : JN k)] ↔ ∃ c : JN k, a = Sum.inl c := by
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
        have hw : ((sLev k i, Sum.inl ((some i, false) : JN k), Sum.inl ((some i, true) : JN k))
            : LV × NM k × NM k) ∈ SKSharp.jointPast (sLev k) := by
          unfold SKSharp.jointPast
          exact List.mem_ofFn.mpr ⟨i, rfl⟩
        refine List.mem_flatMap.mpr ⟨_, hw, ?_⟩
        cases b <;> simp
  have hmemE : ∀ a : NM k, a ∈ SKSharp.Heat.Sites.emptyNames (JN k) ↔ ∃ c : JN k, a = Sum.inl c := by
    intro a
    cases a with
    | inl c => simp [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active]
    | inr c => simp [SKSharp.Heat.Sites.emptyNames, SKSharp.Heat.MarkedNames.active]

  have hfm : ((SKSharp.jointPast (sLev k)).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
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
      rcases ha with rfl | rfl <;> rcases hb with h | h <;> (try simp at h) <;> exact hne h
  have hLnd : (List.flatMap (fun z : SKSharp.Heat.ClockLevel × NM k × NM k => [z.2.1, z.2.2])
      (SKSharp.jointPast (sLev k)) ++
      [Sum.inl ((none, false) : JN k), Sum.inl ((none, true) : JN k)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hfm, by simp, fun a ha b hb => ?_⟩
    obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.mp ha
    unfold SKSharp.jointPast at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw' hb
    rcases hw' with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  have e : ((List.flatMap (fun z : SKSharp.Heat.ClockLevel × NM k × NM k => [z.2.1, z.2.2])
      (SKSharp.jointPast (sLev k)) : List (NM k)) : Multiset (NM k)) +
      (Sum.inl ((none, false) : JN k) ::ₘ Sum.inl ((none, true) : JN k) ::ₘ 0) =
      ((List.flatMap (fun z : SKSharp.Heat.ClockLevel × NM k × NM k => [z.2.1, z.2.2])
        (SKSharp.jointPast (sLev k)) ++
        [Sum.inl ((none, false) : JN k), Sum.inl ((none, true) : JN k)] : List (NM k)) : Multiset (NM k)) := by
    rfl
  rw [e]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hLnd)
    (SKSharp.Heat.Sites.emptyNames (JN k)).nodup).mpr ?_
  intro a
  rw [Multiset.mem_coe, Finset.mem_val, hmemE a]
  exact hmemL a

private lemma good_null_set {Z : Type} [MeasurableSpace Z] (μ : Measure Z) {P : Z → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∃ N : Set Z, MeasurableSet N ∧ μ N = 0 ∧ ∀ x, x ∉ N → P x := by
  refine ⟨toMeasurable μ {x | ¬ P x}, measurableSet_toMeasurable _ _, ?_, fun x hx => ?_⟩
  · rw [measure_toMeasurable]
    exact ae_iff.mp h
  · by_contra hn
    exact hx (subset_toMeasurable μ _ hn)

private lemma jd_unpack {D : SKUpper.Trial} {k : ℕ} {x : SKSharp.JointTimes k}
    (h : x ∈ SKSharp.jointDomain D k (· < ·)) :
    (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ c ∈ List.ofFn x.1 ++ [x.2], (0 : LV) < c := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, fun c hc => (h2 c hc).1.1⟩

private lemma old_lt {k : ℕ} (u : Fin k → LV) (c : LV) (h : (List.ofFn u ++ [c]).Pairwise (· < ·))
    (i : Fin k) : u i < c :=
  (List.pairwise_append.mp h).2.2 (u i) (List.mem_ofFn.mpr ⟨i, rfl⟩) c (by simp)

private lemma shiftAt_good {k : ℕ} (Ξ : TT) (u : Fin k → LV) (q t lo hi : LV)
    (hΞ0 : Ξ 0 = 0) (hΞp : Ξ pLev = q) (hΞs : ∀ i, Ξ (sLev k i) = u i)
    (hqc : (List.ofFn u ++ [q]).Pairwise (· < ·)) (htc : (List.ofFn u ++ [t]).Pairwise (· < ·))
    (hpq : ∀ c ∈ List.ofFn u ++ [q], (0 : LV) < c) (ht0 : (0 : LV) < t)
    (hqt : q ≤ t) (hq : q ∈ Icc lo hi) (ht : t ∈ Icc lo hi) (hu : ∀ i, u i ∈ Icc lo hi) :
    SKSharp.Heat.Placement.ShiftAt 0 pLev (HT k pLev (SKSharp.jointPast (sLev k))) Ξ t lo hi := by
  have huq : ∀ i, u i < q := old_lt u q hqc
  have hut : ∀ i, u i < t := old_lt u t htc
  have hq0 : (0 : LV) < q := hpq q (by simp)
  have hmap : (SKSharp.jointPast (sLev k)).map (fun z => Ξ z.1) = List.ofFn u := by
    simp [SKSharp.jointPast, List.map_ofFn, Function.comp_def, hΞs]
  have hnq0 : ¬ q < 0 := not_lt.mpr hq0.le
  have hnt0 : ¬ t < 0 := not_lt.mpr ht0.le
  have hnqu : ∀ i, ¬ q < u i := fun i => not_lt.mpr (huq i).le
  have hntu : ∀ i, ¬ t < u i := fun i => not_lt.mpr (hut i).le
  refine ⟨hΞ0, ?_, ?_, ?_, ?_, ?_⟩
  · refine (strict_retime Ξ _ _ _ _).mpr ?_
    rw [hmap, hΞp]
    exact List.pairwise_cons.mpr ⟨fun c hc => hpq c hc, hqc⟩
  · intro c hc d hd
    have hτ0 : Function.update Ξ pLev t 0 = 0 := by
      rw [Function.update_of_ne zero_ne_pLev, hΞ0]
    have hτp : Function.update Ξ pLev t pLev = t := Function.update_self ..
    have hτs : ∀ i, Function.update Ξ pLev t (sLev k i) = u i := fun i => by
      rw [Function.update_of_ne (sLev_ne_p k i), hΞs]
    rcases (mem_insert_HT c).mp hc with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases (mem_insert_HT d).mp hd with rfl | rfl | ⟨j, rfl⟩ <;>
      simp [hΞ0, hΞp, hΞs, hτ0, hτs, hq0, ht0, hnq0, hnt0, hnqu, hntu, huq, hut]
  · rw [hΞp]
    exact hqt
  · intro c hc
    rcases (mem_forks_HT pLev c).mp hc with rfl | ⟨i, rfl⟩
    · rw [hΞp]
      exact hq
    · rw [hΞs]
      exact hu i
  · exact ht

private lemma good_ae_nmem {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (N : Set Z)
    (hN0 : μ N = 0) : ∀ᵐ x ∂μ, x ∉ N := by
  refine ae_iff.mpr ?_
  have e : {x | ¬ (x ∉ N)} = N := by
    ext x
    simp
  rw [e]
  exact hN0

private lemma zero_not_fork (k : ℕ) : (0 : LV) ∉ (HT k pLev (SKSharp.jointPast (sLev k))).forkNodes := by
  intro h
  rcases (mem_forks_HT pLev 0).mp h with h' | ⟨i, hi⟩
  · exact zero_ne_pLev h'
  · exact sLev_ne_zero k i hi

private lemma one_not_fork (k : ℕ) : (1 : LV) ∉ (HT k pLev (SKSharp.jointPast (sLev k))).forkNodes := by
  intro h
  rcases (mem_forks_HT pLev 1).mp h with h' | ⟨i, hi⟩
  · exact lev_ne_one 0 h'.symm
  · exact sLev_ne_one k i hi

private lemma retimed_jointPast {k : ℕ} (g : TT) (v : Fin k → LV) (hg : ∀ i, g (sLev k i) = v i) :
    (SKSharp.jointPast (sLev k)).map (fun z => (g z.1, z.2.1, z.2.2)) = SKSharp.jointPast v := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [hg]

private lemma stamp_exists {P : SKSharp.Low.Parameters} {X : SKSharp.Low.Sample P} {Z : Type}
    [MeasurableSpace Z] {μ : Measure Z} {f : Z → ℝ} {j D : ℕ}
    (Y : SKSharp.Low.CubicScan X μ f j D) (A : SKSharp.Cavity.Labels) (hA : A.card = 3) :
    Nonempty (SKSharp.Low.CubicStamp Y A) := by
  obtain ⟨N, hNm, hN0, hNP⟩ := good_null_set μ Y.valid
  have hNae : ∀ᵐ x ∂μ, x ∉ N := good_ae_nmem μ N hN0
  have hlen : (SKSharp.jointPast (sLev Y.k)).length = Y.k := by
    simp [SKSharp.jointPast]
  have hsnd : (slotsOf Y.k A).map Prod.snd = List.ofFn (slotLev Y.k) :=
    List.map_snd_zip (by rw [List.length_ofFn, tags_len (k := Y.k) A hA])
  have hfst : (slotsOf Y.k A).map Prod.fst =
      SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := JN Y.k)) A :=
    List.map_fst_zip (by rw [List.length_ofFn, tags_len (k := Y.k) A hA])
  have hslen : (slotsOf Y.k A).length = 6 := by
    rw [slotsOf, List.length_zip, tags_len (k := Y.k) A hA, List.length_ofFn]
    rfl
  have hfresh : SKSharp.Heat.Placement.Unused (0 : SKSharp.Heat.ClockLevel)
      (HT Y.k pLev (SKSharp.jointPast (sLev Y.k))) (slotsOf Y.k A) := by
    refine ⟨?_, fun z hz => ?_⟩
    · rw [hsnd]
      exact List.nodup_ofFn.mpr (slotLev_inj Y.k)
    · have hz' : z.2 ∈ List.ofFn (slotLev Y.k) := by
        rw [← hsnd]
        exact List.mem_map_of_mem hz
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hz'
      constructor
      · rw [← hj]
        exact slotLev_ne_zero _ _
      · intro hmem
        rcases (mem_forks_HT (k := Y.k) pLev z.2).mp hmem with h | ⟨i, hi⟩
        · rw [← hj] at h
          exact slotLev_ne_p _ _ h
        · rw [← hj] at hi
          exact slotLev_ne_s _ _ i hi.symm
  have hslot_top : ∀ z ∈ slotsOf Y.k A, z.2 ≠ 1 := by
    intro z hz
    have hz' : z.2 ∈ List.ofFn (slotLev Y.k) := by
      rw [← hsnd]
      exact List.mem_map_of_mem hz
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hz'
    rw [← hj]
    exact slotLev_ne_one _ _
  have hpanel : SKSharp.Heat.Sites.CombPanel (none, false) (none, true) pLev 0
      (SKSharp.jointPast (sLev Y.k)) (slotsOf Y.k A) A :=
    SKSharp.Heat.Sites.CombPanel.mk (labels_HT Y.k pLev)
      (by
        rw [map_fst_jointPast]
        refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_ofFn.mpr (sLev_inj Y.k)⟩
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        exact sLev_ne_p Y.k i hi)
      (zero_not_fork Y.k) zero_ne_one' (one_not_fork Y.k) hfresh hfst hslot_top
  have hmotion : SKSharp.Heat.Placement.ShiftMotion (0 : SKSharp.Heat.ClockLevel) pLev
      (HT Y.k pLev (SKSharp.jointPast (sLev Y.k))) μ (stampXi N Y.u Y.q) Y.t Y.lo Y.hi Y.e :=
    SKSharp.Heat.Placement.ShiftMotion.mk (zero_not_fork Y.k) zero_ne_one'
      ((mem_forks_HT (k := Y.k) pLev pLev).mpr (Or.inl rfl)) (one_not_fork Y.k)
      (stampXi_measurable hNm Y.mu Y.mq) Y.mt Y.ml Y.mh
      (by
        filter_upwards [hNae] with z hz
        rw [stampXi_of_nmem hz]
        obtain ⟨hqt, htI, hqI, huI, -, hdom⟩ := hNP z hz
        have hq' := jd_unpack (hdom (Y.q z) (Set.mem_insert _ _)).1
        have ht' := jd_unpack (hdom (Y.t z) (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
        exact shiftAt_good (oldBase Y.u Y.q z) (Y.u z) (Y.q z) (Y.t z) (Y.lo z) (Y.hi z)
          (oldBase_zero _ _ z) (oldBase_p _ _ z) (oldBase_s _ _ z)
          hq'.1 ht'.1 hq'.2 (ht'.2 (Y.t z) (by simp)) hqt hqI htI huI)
      Y.occupy
  have hmove : ∀ x, SKSharp.Heat.Placement.ShiftAt (0 : SKSharp.Heat.ClockLevel) pLev
      (HT Y.k pLev (SKSharp.jointPast (sLev Y.k))) (stampXi N Y.u Y.q x) (Y.t x) (Y.lo x) (Y.hi x) →
      X.cubicStep (stampXi N Y.u Y.q x pLev) (Y.t x) (SKSharp.Sides.price j D * Y.e) := by
    intro x h
    by_cases hx : x ∈ N
    · rw [stampXi_of_mem hx] at h
      exact absurd h.original_order (zero_not_strict _ _ _ _)
    · rw [stampXi_of_nmem hx, oldBase_p]
      exact (hNP x hx).2.2.2.2.1
  refine ⟨⟨pLev, SKSharp.jointPast (sLev Y.k), hlen, slotsOf Y.k A, hpanel, hslen,
    stampXi N Y.u Y.q, hmotion, hmove, ?_⟩⟩
  filter_upwards [hNae] with x hx
  dsimp only
  rw [stampXi_of_nmem hx]
  set σ := SKSharp.Heat.Placement.rootPanelAt 0 (HT Y.k pLev (SKSharp.jointPast (sLev Y.k)))
    (oldBase Y.u Y.q x) id with hσdef
  have hσf : ∀ c ∈ (HT Y.k pLev (SKSharp.jointPast (sLev Y.k))).forkNodes,
      σ c = oldBase Y.u Y.q x c :=
    fun c hc => SKSharp.Heat.Placement.panelAt_of_mem _ _ _ hc
  have hσp : σ pLev = Y.q x := by
    rw [hσf pLev ((mem_forks_HT (k := Y.k) pLev pLev).mpr (Or.inl rfl)), oldBase_p]
  have hσs : ∀ i, σ (sLev Y.k i) = Y.u x i := by
    intro i
    rw [hσf _ ((mem_forks_HT (k := Y.k) pLev (sLev Y.k i)).mpr (Or.inr ⟨i, rfl⟩)), oldBase_s]
  have hσ2 : ∀ i, Function.update σ pLev (Y.t x) (sLev Y.k i) = Y.u x i := by
    intro i
    rw [Function.update_of_ne (sLev_ne_p Y.k i), hσs i]
  constructor
  · rw [retime_comb, hσp, retimed_jointPast σ (Y.u x) hσs]
    rfl
  · rw [retime_comb, Function.update_self, retimed_jointPast _ (Y.u x) hσ2]
    rfl

public theorem CubicStamp : SKSharp.Low.CubicStampStatement := by
  intro P X Z _ μ f j D Y A hA
  exact stamp_exists Y A hA

end SKSharp.Lower.Proofs
