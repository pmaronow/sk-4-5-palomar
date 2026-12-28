module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

noncomputable section

private def slotVal (M k : ℕ) : ℝ := ((k : ℝ) + 1) / ((M : ℝ) + 6)

private lemma slotVal_pos (M k : ℕ) : 0 < slotVal M k := by
  unfold slotVal; positivity

private lemma slotVal_lt (M k : ℕ) (hk : k ≤ M + 4) : slotVal M k < 1 := by
  unfold slotVal
  rw [div_lt_one (by positivity)]
  have : (k : ℝ) ≤ (M : ℝ) + 4 := by exact_mod_cast hk
  linarith

private def slot (M k : ℕ) : Level := SKSharp.Path.level (slotVal M k)

private lemma slot_coe (M k : ℕ) (hk : k ≤ M + 4) :
    ((slot M k : Level) : ℝ) = slotVal M k :=
  congrArg Subtype.val
    (Set.projIcc_of_mem zero_le_one ⟨(slotVal_pos M k).le, (slotVal_lt M k hk).le⟩)

private lemma slot_inj (M j k : ℕ) (hj : j ≤ M + 4) (hk : k ≤ M + 4)
    (h : slot M j = slot M k) : j = k := by
  have h1 : ((slot M j : Level) : ℝ) = ((slot M k : Level) : ℝ) := by rw [h]
  rw [slot_coe M j hj, slot_coe M k hk] at h1
  unfold slotVal at h1
  rw [div_left_inj' (by positivity)] at h1
  have h2 : (j : ℝ) = (k : ℝ) := by linarith
  exact_mod_cast h2

private lemma slot_ne_zero (M k : ℕ) (hk : k ≤ M + 4) : slot M k ≠ 0 := by
  intro h
  have h1 := slot_coe M k hk
  rw [h] at h1
  have h0 : ((0 : Level) : ℝ) = 0 := rfl
  rw [h0] at h1
  linarith [slotVal_pos M k]

private lemma slot_ne_one (M k : ℕ) (hk : k ≤ M + 4) : slot M k ≠ 1 := by
  intro h
  have h1 := slot_coe M k hk
  rw [h] at h1
  have h0 : ((1 : Level) : ℝ) = 1 := rfl
  rw [h0] at h1
  linarith [slotVal_lt M k hk]

private abbrev Mof (s : History.Word) : ℕ := (SKSharp.Low.row s).length

private def oldT (s : History.Word) (a : Fin (Mof s)) : Level := slot (Mof s) a.val

private def piv (s : History.Word) : Level := slot (Mof s) (Mof s)

private lemma oldT_inj (s : History.Word) {a b : Fin (Mof s)} (h : oldT s a = oldT s b) :
    a = b :=
  Fin.ext (slot_inj (Mof s) a.val b.val (by have := a.isLt; omega)
    (by have := b.isLt; omega) h)

private lemma oldT_ne_piv (s : History.Word) (a : Fin (Mof s)) : oldT s a ≠ piv s := by
  intro h
  have h1 := slot_inj (Mof s) a.val (Mof s) (by have := a.isLt; omega) (by omega) h
  have := a.isLt
  omega

private def levL (s : History.Word) : List Level :=
  [slot (Mof s) (Mof s + 1), slot (Mof s) (Mof s + 2),
    slot (Mof s) (Mof s + 3), slot (Mof s) (Mof s + 4)]

private lemma levL_length (s : History.Word) : (levL s).length = 4 := rfl

private lemma levL_mem (s : History.Word) (v : Level) (hv : v ∈ levL s) :
    ∃ k, Mof s < k ∧ k ≤ Mof s + 4 ∧ v = slot (Mof s) k := by
  simp only [levL, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨Mof s + 1, by omega, by omega, rfl⟩
  · exact ⟨Mof s + 2, by omega, by omega, rfl⟩
  · exact ⟨Mof s + 3, by omega, by omega, rfl⟩
  · exact ⟨Mof s + 4, by omega, by omega, rfl⟩

private lemma levL_nodup (s : History.Word) : (levL s).Nodup := by
  have h : ∀ j k, j ≤ Mof s + 4 → k ≤ Mof s + 4 → j ≠ k →
      slot (Mof s) j ≠ slot (Mof s) k :=
    fun j k hj hk hjk h => hjk (slot_inj (Mof s) j k hj hk h)
  have h12 := h (Mof s + 1) (Mof s + 2) (by omega) (by omega) (by omega)
  have h13 := h (Mof s + 1) (Mof s + 3) (by omega) (by omega) (by omega)
  have h14 := h (Mof s + 1) (Mof s + 4) (by omega) (by omega) (by omega)
  have h23 := h (Mof s + 2) (Mof s + 3) (by omega) (by omega) (by omega)
  have h24 := h (Mof s + 2) (Mof s + 4) (by omega) (by omega) (by omega)
  have h34 := h (Mof s + 3) (Mof s + 4) (by omega) (by omega) (by omega)
  simp [levL, h12, h13, h14, h23, h24, h34]

private lemma tags_len (s : History.Word) (i j : ℕ) (hij : i ≠ j) :
    (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks
      (O := SKSharp.JointName (Mof s))) ({i, j} : Finset ℕ)).length = 4 := by
  simp [SKSharp.Cavity.tags, SKSharp.Heat.MarkedNames.marks, List.length_flatMap,
    Finset.length_toList, Finset.card_pair hij]

private def namesL (s : History.Word) (i j : ℕ) : List (SKSharp.Low.OffName s × Level) :=
  (SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks
    (O := SKSharp.JointName (Mof s))) ({i, j} : Finset ℕ)).zip (levL s)

private lemma namesL_fst (s : History.Word) (i j : ℕ) (hij : i ≠ j) :
    (namesL s i j).map Prod.fst = SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks
      (O := SKSharp.JointName (Mof s))) ({i, j} : Finset ℕ) :=
  List.map_fst_zip (by rw [tags_len s i j hij, levL_length])

private lemma namesL_snd (s : History.Word) (i j : ℕ) (hij : i ≠ j) :
    (namesL s i j).map Prod.snd = levL s :=
  List.map_snd_zip (by rw [tags_len s i j hij, levL_length])

private lemma namesL_length (s : History.Word) (i j : ℕ) (hij : i ≠ j) :
    (namesL s i j).length = 4 := by
  simp [namesL, List.length_zip, tags_len s i j hij, levL_length]

private lemma jointPast_fst {j : ℕ} (u : Fin j → Level) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private abbrev Nm (s : History.Word) := Sum (SKSharp.JointName (Mof s)) (ℕ × Bool)
private abbrev Pr (s : History.Word) := Level × Nm s × Nm s

private lemma mem_jointPast {j : ℕ} (u : Fin j → Level)
    (z : Level × Sum (SKSharp.JointName j) (ℕ × Bool) × Sum (SKSharp.JointName j) (ℕ × Bool)) :
    z ∈ SKSharp.jointPast u ↔
      ∃ i, z = (u i, Sum.inl (some i, false), Sum.inl (some i, true)) := by
  unfold SKSharp.jointPast
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩

private lemma fork_mem (s : History.Word) (v : Level) :
    v ∈ (SKSharp.jointTree (oldT s, piv s)).forkNodes ↔ (∃ a, oldT s a = v) ∨ v = piv s := by
  show v ∈ (SKSharp.Heat.Placement.combTree (Sum.inl (SKSharp.Low.offL s))
    (Sum.inl (SKSharp.Low.offR s)) (piv s) (SKSharp.jointPast (oldT s))).forkNodes ↔ _
  rw [SKSharp.Heat.Placement.comb_forks, jointPast_fst, List.mem_ofFn]

private lemma pairs_nodup (s : History.Word) (u : Fin (Mof s) → Level) :
    ((SKSharp.jointPast u).flatMap (fun z : Pr s => [z.2.1, z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (mem_jointPast u z).mp hz
    simp
  · rw [SKSharp.jointPast, List.pairwise_ofFn]
    intro i j hij x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp at h <;>
      exact absurd h (ne_of_lt hij)

private lemma labelList_nodup (s : History.Word) (u : Fin (Mof s) → Level) :
    ((SKSharp.jointPast u).flatMap (fun z : Pr s => [z.2.1, z.2.2]) ++
      [Sum.inl (SKSharp.Low.offL s), Sum.inl (SKSharp.Low.offR s)]).Nodup := by
  refine List.nodup_append.mpr ⟨pairs_nodup s u, ?_, ?_⟩
  · simp [SKSharp.Low.offL, SKSharp.Low.offR]
  · intro a ha b hb
    obtain ⟨z, hz, hz'⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, rfl⟩ := (mem_jointPast u z).mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz' hb
    rcases hz' with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [SKSharp.Low.offL, SKSharp.Low.offR]

private lemma labelList_mem (s : History.Word) (u : Fin (Mof s) → Level)
    (a : Nm s) :
    a ∈ ((SKSharp.jointPast u).flatMap (fun z : Pr s => [z.2.1, z.2.2]) ++
      [Sum.inl (SKSharp.Low.offL s), Sum.inl (SKSharp.Low.offR s)]) ↔
      ∃ y, a = Sum.inl y := by
  constructor
  · intro h
    rcases a with y | ⟨i, b⟩
    · exact ⟨y, rfl⟩
    · exfalso
      rcases List.mem_append.mp h with h | h
      · obtain ⟨z, hz, hz'⟩ := List.mem_flatMap.mp h
        obtain ⟨k, rfl⟩ := (mem_jointPast u z).mp hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with hz' | hz' <;> cases hz'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> cases h
  · rintro ⟨y, rfl⟩
    rcases y with ⟨o, b⟩
    rcases o with _ | k
    · cases b
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · have hz : (u k, Sum.inl (some k, false), Sum.inl (some k, true)) ∈
          SKSharp.jointPast u := (mem_jointPast u _).mpr ⟨k, rfl⟩
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, ?_⟩)
      cases b
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private lemma mem_emptyNames (M : ℕ) (a : Sum (SKSharp.JointName M) (ℕ × Bool)) :
    a ∈ SKSharp.Heat.Sites.emptyNames (SKSharp.JointName M) ↔ ∃ y, a = Sum.inl y := by
  rcases a with y | ⟨i, b⟩
  · exact ⟨fun _ => ⟨y, rfl⟩,
      fun _ => SKSharp.Heat.MarkedNames.active_original _ _⟩
  · constructor
    · intro h
      exact absurd ((SKSharp.Heat.MarkedNames.active_mark _ i b).mp h) (Finset.notMem_empty i)
    · rintro ⟨y, h⟩
      cases h

private lemma labels_ok (s : History.Word) (p : Level) (u : Fin (Mof s) → Level) :
    (SKSharp.Heat.Placement.combTree (Sum.inl (SKSharp.Low.offL s))
      (Sum.inl (SKSharp.Low.offR s)) p (SKSharp.jointPast u)).labels =
      (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName (Mof s))).val := by
  rw [SKSharp.Heat.Placement.comb_labels]
  have hpair2 : (Sum.inl (SKSharp.Low.offL s) ::ₘ Sum.inl (SKSharp.Low.offR s) ::ₘ 0 :
      Multiset (Nm s)) =
      (([Sum.inl (SKSharp.Low.offL s), Sum.inl (SKSharp.Low.offR s)] : List (Nm s)) :
        Multiset (Nm s)) := rfl
  have hcoe : (↑((SKSharp.jointPast u).flatMap (fun z : Pr s => [z.2.1, z.2.2]) : List (Nm s)) :
        Multiset (Nm s)) + (Sum.inl (SKSharp.Low.offL s) ::ₘ Sum.inl (SKSharp.Low.offR s) ::ₘ 0) =
      (↑((SKSharp.jointPast u).flatMap (fun z : Pr s => [z.2.1, z.2.2]) ++
        [Sum.inl (SKSharp.Low.offL s), Sum.inl (SKSharp.Low.offR s)] : List (Nm s)) :
          Multiset (Nm s)) := by
    rw [hpair2, ← Multiset.coe_add]
  rw [hcoe]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (labelList_nodup s u))
    (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName (Mof s))).nodup).mpr ?_
  intro a
  rw [Multiset.mem_coe, Finset.mem_val, labelList_mem s u a, mem_emptyNames]

private lemma comb_panel (s : History.Word) (i j : ℕ) (hij : i ≠ j) :
    SKSharp.Heat.Sites.CombPanel (SKSharp.Low.offL s) (SKSharp.Low.offR s) (piv s) (0 : Level)
      (SKSharp.jointPast (oldT s)) (namesL s i j) ({i, j} : Finset ℕ) := by
  have hF : ∀ v, v ∈ (SKSharp.Heat.Placement.combTree (Sum.inl (SKSharp.Low.offL s))
      (Sum.inl (SKSharp.Low.offR s)) (piv s) (SKSharp.jointPast (oldT s))).forkNodes ↔
      (∃ a, oldT s a = v) ∨ v = piv s :=
    fun v => fork_mem s v
  refine ⟨labels_ok s (piv s) (oldT s), ?_, ?_, zero_ne_one, ?_, ?_, namesL_fst s i j hij, ?_⟩
  ·
    show (piv s :: (SKSharp.jointPast (oldT s)).map Prod.fst).Nodup
    rw [jointPast_fst]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_ofFn.mpr (fun a b h => oldT_inj s h)⟩
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp h
    exact oldT_ne_piv s a ha
  ·
    intro h
    rcases (hF 0).mp h with ⟨a, ha⟩ | h0
    · exact slot_ne_zero (Mof s) a.val (by have := a.isLt; omega) ha
    · exact slot_ne_zero (Mof s) (Mof s) (by omega) h0.symm
  ·
    intro h
    rcases (hF 1).mp h with ⟨a, ha⟩ | h1
    · exact slot_ne_one (Mof s) a.val (by have := a.isLt; omega) ha
    · exact slot_ne_one (Mof s) (Mof s) (by omega) h1.symm
  ·
    refine ⟨by rw [namesL_snd s i j hij]; exact levL_nodup s, fun z hz => ?_⟩
    have hz2 : z.2 ∈ levL s := by
      have := List.mem_map_of_mem (f := Prod.snd) hz
      rwa [namesL_snd s i j hij] at this
    obtain ⟨k, hk1, hk2, hk⟩ := levL_mem s z.2 hz2
    refine ⟨?_, fun hf => ?_⟩
    · rw [hk]; exact slot_ne_zero (Mof s) k hk2
    · rcases (hF z.2).mp hf with ⟨a, ha⟩ | h0
      · rw [hk] at ha
        have h1 := slot_inj (Mof s) a.val k (by have := a.isLt; omega) hk2 ha
        have := a.isLt
        omega
      · rw [hk] at h0
        have h1 := slot_inj (Mof s) k (Mof s) hk2 (by omega) h0
        omega
  ·
    intro z hz
    have hz2 : z.2 ∈ levL s := by
      have := List.mem_map_of_mem (f := Prod.snd) hz
      rwa [namesL_snd s i j hij] at this
    obtain ⟨k, _, hk2, hk⟩ := levL_mem s z.2 hz2
    rw [hk]
    exact slot_ne_one (Mof s) k hk2

private lemma level_coe (v : Level) : SKSharp.Path.level (v : ℝ) = v :=
  Set.projIcc_val zero_le_one v

section WithSample

variable {P : SKSharp.Low.Parameters}

private def sumAt (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) (u : Level) : ℝ :=
  (∑ a : Fin (Mof s), if oldT s a = u then ((X.past (SKSharp.Low.row s) x a : Level) : ℝ)
      else 0) +
    (if piv s = u then ((X.mark (SKSharp.Low.row s) false x : Level) : ℝ) else 0)

private def phi (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    SKSharp.Heat.Placement.Times :=
  fun u => SKSharp.Path.level (sumAt X s x u)

private def gamP (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    SKSharp.Heat.Placement.Times :=
  SKSharp.Heat.Placement.rootPanelAt 0 (SKSharp.jointTree (oldT s, piv s)) (phi X s x)
    (fun _ => 0)

private lemma sumAt_oldT (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ)
    (a : Fin (Mof s)) :
    sumAt X s x (oldT s a) = ((X.past (SKSharp.Low.row s) x a : Level) : ℝ) := by
  unfold sumAt
  rw [Finset.sum_eq_single a
    (fun b _ hb => by simp only [ite_eq_right_iff]; exact fun h => absurd (oldT_inj s h) hb)
    (fun h => absurd (Finset.mem_univ a) h)]
  have hne : piv s ≠ oldT s a := fun h => oldT_ne_piv s a h.symm
  simp [hne]

private lemma sumAt_piv (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    sumAt X s x (piv s) = ((X.mark (SKSharp.Low.row s) false x : Level) : ℝ) := by
  unfold sumAt
  have hz : (∑ b : Fin (Mof s), if oldT s b = piv s then ((X.past (SKSharp.Low.row s) x b : Level) : ℝ)
      else 0) = 0 :=
    Finset.sum_eq_zero (fun b _ => by simp [oldT_ne_piv s b])
  rw [hz, zero_add]
  simp

private lemma gamP_oldT (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ)
    (a : Fin (Mof s)) :
    gamP X s x (oldT s a) = X.past (SKSharp.Low.row s) x a := by
  have hmem : oldT s a ∈ (SKSharp.jointTree (oldT s, piv s)).forkNodes :=
    (fork_mem s _).mpr (Or.inl ⟨a, rfl⟩)
  unfold gamP SKSharp.Heat.Placement.rootPanelAt
  rw [SKSharp.Heat.Placement.panelAt_of_mem _ _ _ hmem]
  show SKSharp.Path.level (sumAt X s x (oldT s a)) = _
  rw [sumAt_oldT X s x a, level_coe]

private lemma gamP_piv (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    gamP X s x (piv s) = X.mark (SKSharp.Low.row s) false x := by
  have hmem : piv s ∈ (SKSharp.jointTree (oldT s, piv s)).forkNodes :=
    (fork_mem s _).mpr (Or.inr rfl)
  unfold gamP SKSharp.Heat.Placement.rootPanelAt
  rw [SKSharp.Heat.Placement.panelAt_of_mem _ _ _ hmem]
  show SKSharp.Path.level (sumAt X s x (piv s)) = _
  rw [sumAt_piv X s x, level_coe]

private lemma panelAt_idem (s : History.Word) (τ W : SKSharp.Heat.Placement.Times) :
    SKSharp.Heat.Placement.panelAt (SKSharp.jointTree (oldT s, piv s))
      (SKSharp.Heat.Placement.panelAt (SKSharp.jointTree (oldT s, piv s)) τ W) W =
      SKSharp.Heat.Placement.panelAt (SKSharp.jointTree (oldT s, piv s)) τ W := by
  funext u
  by_cases hu : u ∈ (SKSharp.jointTree (oldT s, piv s)).forkNodes
  · simp only [SKSharp.Heat.Placement.panelAt_of_mem _ _ _ hu]
  · simp only [SKSharp.Heat.Placement.panelAt_of_nmem _ _ _ hu]

private lemma gamP_root (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    gamP X s x = SKSharp.Heat.Placement.rootPanelAt 0 (SKSharp.jointTree (oldT s, piv s))
      (gamP X s x) (fun _ => 0) := by
  unfold SKSharp.Heat.Placement.rootPanelAt
  exact (panelAt_idem s (phi X s x) _).symm

private lemma gamP_zero (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    gamP X s x 0 = 0 := by
  have h0 : (0 : Level) ∉ (SKSharp.jointTree (oldT s, piv s)).forkNodes := by
    rw [fork_mem]
    rintro (⟨a, ha⟩ | h)
    · exact slot_ne_zero (Mof s) a.val (by have := a.isLt; omega) ha
    · exact slot_ne_zero (Mof s) (Mof s) (by omega) h.symm
  unfold gamP SKSharp.Heat.Placement.rootPanelAt
  rw [SKSharp.Heat.Placement.panelAt_of_nmem _ _ _ h0,
    Function.update_of_ne (zero_ne_one : (0 : Level) ≠ 1), Function.update_self]

private lemma gamP_one (X : SKSharp.Low.Sample P) (s : History.Word) (x : ℝ) :
    gamP X s x 1 = 1 := by
  have h1 : (1 : Level) ∉ (SKSharp.jointTree (oldT s, piv s)).forkNodes := by
    rw [fork_mem]
    rintro (⟨a, ha⟩ | h)
    · exact slot_ne_one (Mof s) a.val (by have := a.isLt; omega) ha
    · exact slot_ne_one (Mof s) (Mof s) (by omega) h.symm
  unfold gamP SKSharp.Heat.Placement.rootPanelAt
  exact SKSharp.Heat.Placement.panelAt_at_top _ _ _ h1

private lemma meas_ite_const (c : Prop) [Decidable c] {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x => if c then f x else 0) := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact hf
  · simp only [hc, ite_false]; exact measurable_const

private lemma meas_level (c : ℝ) :
    Measurable (fun x : ℝ => ((SKSharp.Path.level (x + c) : Level) : ℝ)) :=
  measurable_subtype_coe.comp ((Continuous.measurable continuous_projIcc).comp
    (measurable_id.add_const c))

private lemma phi_meas (X : SKSharp.Low.Sample P) (s : History.Word) :
    Measurable (phi X s) := by
  refine measurable_pi_iff.mpr (fun u => ?_)
  have hsum : Measurable (fun x => sumAt X s x u) := by
    unfold sumAt
    exact Measurable.add
      (Finset.measurable_sum _ (fun a _ =>
        meas_ite_const _ (meas_level (X.offsets (SKSharp.Low.row s) a))))
      (meas_ite_const _ (meas_level (X.offset (SKSharp.Low.row s) false)))
  exact (Continuous.measurable continuous_projIcc).comp hsum

private lemma gamP_meas (X : SKSharp.Low.Sample P) (s : History.Word) :
    Measurable (gamP X s) := by
  have h := SKSharp.Heat.Placement.panelAt_measurable (SKSharp.jointTree (oldT s, piv s))
    (phi X s) (phi_meas X s)
  have hc : Measurable (fun x : ℝ =>
      (x, Function.update (fun _ : Level => (0 : Level)) 0 0)) :=
    measurable_id.prodMk measurable_const
  have h2 := h.comp hc
  exact h2

private lemma retime_comb {K : Type} (x y : K) (σ : SKSharp.Heat.Placement.Times) (p : Level)
    (b : SKSharp.Heat.Placement.Observations K) :
    (SKSharp.Heat.Placement.combTree x y p b).retimeClocks σ =
      SKSharp.Heat.Placement.combTree x y (σ p) (b.map fun z => (σ z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil =>
    simp [SKSharp.Heat.Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [List.map_cons, SKSharp.Heat.Placement.comb_cons,
      SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks, ih]
    rfl

private lemma jointPast_map {j : ℕ} (f : Level → Level) (u : Fin j → Level) :
    ((SKSharp.jointPast u).map fun z => f z.1) = List.ofFn (fun a => f (u a)) := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private lemma assigned_ok (X : SKSharp.Low.Sample P) (hC : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) (hx : x ∈ X.region) (e : Bool) :
    SKSharp.Heat.Sites.Assigned (SKSharp.Low.offL s) (SKSharp.Low.offR s) (piv s) (0 : Level)
      (SKSharp.jointPast (oldT s))
      (Function.update (gamP X s x) (piv s) (X.offEnd s e x)) := by
  have hd : SKSharp.Low.depth (SKSharp.Low.row s) ≤ X.d := by
    simp [SKSharp.Low.depth, SKSharp.Low.row]
    omega
  have hmem := hC.strict (SKSharp.Low.row s) hd e x hx
  simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at hmem
  obtain ⟨hpair, hbox⟩ := hmem
  have hσp : Function.update (gamP X s x) (piv s) (X.offEnd s e x) (piv s) =
      X.offEnd s e x := by
    simp
  have hσo : ∀ a : Fin (Mof s), Function.update (gamP X s x) (piv s) (X.offEnd s e x)
      (oldT s a) = X.past (SKSharp.Low.row s) x a := by
    intro a
    rw [Function.update_of_ne (oldT_ne_piv s a), gamP_oldT X s x a]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp0 : piv s ≠ 0 := slot_ne_zero (Mof s) (Mof s) (by omega)
    rw [Function.update_of_ne (Ne.symm hp0)]
    exact gamP_zero X s x
  · have hp1 : piv s ≠ 1 := slot_ne_one (Mof s) (Mof s) (by omega)
    rw [Function.update_of_ne (Ne.symm hp1)]
    exact gamP_one X s x
  · rw [hσp]
    exact (hbox _ (List.mem_append_right _ (List.mem_singleton_self _))).1.2
  · show SKSharp.Heat.Placement.StrictAt 0
      ((SKSharp.Heat.Placement.combTree (Sum.inl (SKSharp.Low.offL s))
        (Sum.inl (SKSharp.Low.offR s)) (piv s) (SKSharp.jointPast (oldT s))).retimeClocks
        (Function.update (gamP X s x) (piv s) (X.offEnd s e x)))
    rw [retime_comb, SKSharp.Heat.Placement.comb_order]
    simp only [List.map_map, Function.comp_def]
    rw [jointPast_map]
    simp only [hσo, hσp]
    exact List.pairwise_cons.mpr ⟨fun b hb => (hbox b hb).1.1, hpair⟩

private def mkPanel (X : SKSharp.Low.Sample P) (hC : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (i j : ℕ) (hij : i ≠ j) : SKSharp.Low.OffPanel X s i j where
  p := piv s
  q := 0
  oldTime := oldT s
  names := namesL s i j
  γ := gamP X s
  comb := comb_panel s i j hij
  meas := gamP_meas X s
  root := fun x => gamP_root X s x
  past := fun x _ a => gamP_oldT X s x a
  now := fun x _ => gamP_piv X s x
  assigned := fun x hx e => assigned_ok X hC s hs x hx e

private lemma pow_two_aux (m : ℕ) : 6 * m + 22 ≤ 2 ^ (m + 5) := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (n + 1 + 5) = 2 * 2 ^ (n + 5) := by ring
    rw [h]
    omega

private lemma nat_bound (d : ℕ) :
    (2 * (3 * (d + 1) + 3 + 2 * 4)) ^ 4 ≤ 2 ^ (24 * (d + 1) ^ 2) := by
  have h1 : 2 * (3 * (d + 1) + 3 + 2 * 4) ≤ 2 ^ (d + 1 + 5) := by
    have := pow_two_aux (d + 1)
    omega
  calc (2 * (3 * (d + 1) + 3 + 2 * 4)) ^ 4 ≤ (2 ^ (d + 1 + 5)) ^ 4 :=
        Nat.pow_le_pow_left h1 4
    _ = 2 ^ (4 * (d + 1 + 5)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (24 * (d + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma list_bound (X : SKSharp.Low.Sample P) (hC : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (i j : ℕ) (hij : i ≠ j) :
    ((mkPanel X hC s hs i j hij).list.length : ℝ) ≤ SKSharp.Sides.price s.length 24 := by
  have hlen : (mkPanel X hC s hs i j hij).list.length ≤
      (SKSharp.Heat.Placement.routes (0 : Level) (namesL s i j)
        (SKSharp.jointTree (oldT s, piv s))).length :=
    List.length_filter_le _ _
  have hroute := SKSharp.Heat.Placement.route_count (0 : Level) (namesL s i j)
    (SKSharp.jointTree (oldT s, piv s))
  have hT : (SKSharp.jointTree (oldT s, piv s)).size = 3 * Mof s + 3 := by
    show (SKSharp.Heat.Placement.combTree _ _ _ _).size = _
    rw [SKSharp.Heat.Placement.comb_size]
    simp [SKSharp.jointPast]
  have hM : Mof s = s.length + 1 := by
    simp [Mof, SKSharp.Low.row]
  rw [namesL_length s i j hij, hT, hM] at hroute
  have hnat : (mkPanel X hC s hs i j hij).list.length ≤ 2 ^ (24 * (s.length + 1) ^ 2) :=
    hlen.trans (hroute.trans (nat_bound s.length))
  rw [SKSharp.Sides.price]
  exact_mod_cast hnat

end WithSample

end

public theorem OffPanel : SKSharp.Low.OffPanelStatement := by
  intro P g
  exact ⟨24, fun X _ hC s hs i j hij => ⟨mkPanel X hC s hs i j hij, list_bound X hC s hs i j hij⟩⟩

end SKSharp.Lower.Proofs
