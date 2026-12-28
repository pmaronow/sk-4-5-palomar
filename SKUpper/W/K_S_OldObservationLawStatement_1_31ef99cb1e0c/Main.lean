module
public import SKUpper.Statements.III.SubdivideObservedPath
import FourPapersCommon.CanonicalBrownianFuture
import FourPapersCommon.FiniteProductIndependence
import FRSB.FiniteJointLaw

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped NNReal ENNReal Topology BigOperators

namespace SKUpper

private theorem ascend_add {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1))
    (a b : ℕ) : ascend T i (a + b) = ascend T (ascend T i a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T.parent ih

private theorem ascend_root {v k : ℕ} (T : MarkedSkeleton v k) (n : ℕ) :
    ascend T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend, ih, T.rootParent]

private theorem ascend_val_le {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1))
    (n : ℕ) : (ascend T i n).val ≤ i.val - n := by
  induction n with
  | zero => simp [ascend]
  | succ n ih =>
    rw [ascend]
    by_cases h : ascend T i n = 0
    · rw [h, T.rootParent]
      exact Nat.zero_le _
    · have ht := (T.parentEarlier _ h).1
      change (T.parent (ascend T i n)).val < (ascend T i n).val at ht
      omega

private theorem onAncestry_iff_exists {v k : ℕ} {T : MarkedSkeleton v k}
    {a i : Fin (v+1)} : onAncestry T a i ↔ ∃ n, ascend T i n = a := by
  constructor
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    by_cases h : n ≤ v
    · exact ⟨n, h, hn⟩
    · have hi := i.isLt
      have hz : ascend T i v = 0 := by
        apply Fin.ext
        have hb := ascend_val_le T i v
        change (ascend T i v).val = 0
        omega
      refine ⟨v, le_rfl, ?_⟩
      rwa [← Nat.add_sub_of_le (show v ≤ n by omega), ascend_add, hz, ascend_root, ← hz] at hn

private theorem ancestry_refl {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    onAncestry T i i :=
  ⟨0, Nat.zero_le _, rfl⟩

private theorem ancestry_parent_iff {v k : ℕ} (T : MarkedSkeleton v k)
    (a i : Fin (v+1)) : onAncestry T a i ↔ a = i ∨ onAncestry T a (T.parent i) := by
  simp only [onAncestry_iff_exists]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn.symm
    | succ n =>
      rw [show n + 1 = 1 + n by omega, ascend_add] at hn
      exact Or.inr ⟨n, hn⟩
  · rintro (rfl | ⟨n, hn⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1 + n, by rwa [ascend_add]⟩

private theorem level_le_of_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {a i : Fin (v+1)}
    (h : onAncestry T a i) : T.level a ≤ T.level i := by
  obtain ⟨n, rfl⟩ := onAncestry_iff_exists.mp h
  clear h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [ascend]
    by_cases hz : ascend T i n = 0
    · simpa only [hz, T.rootParent] using ih
    · exact (T.parentEarlier _ hz).2.le.trans ih

private theorem level_lt_of_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {a i : Fin (v+1)}
    (h : onAncestry T a i) (hne : a ≠ i) : T.level a < T.level i := by
  have hi : i ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := onAncestry_iff_exists.mp h
    rw [ascend_root] at hn
    exact hne hn.symm
  have hp := ((ancestry_parent_iff T a i).mp h).resolve_left hne
  exact (level_le_of_ancestry hp).trans_lt (T.parentEarlier _ hi).2

private theorem legal_level_le {v k : ℕ} {T : MarkedSkeleton v k} {b : TreeAddress v}
    (h : legalAddress T b) : b.2 ≤ T.level b.1 :=
  h.elim le_of_eq (fun hb => hb.2.le)

private theorem prefix_depth {n d : ℕ} {T : FiniteTerminalGenealogy n}
    {p r : List FieldStep} (hp : p <+: r) (hr : fieldNodeDepth T r = some d) :
    ∃ e, fieldNodeDepth T p = some e ∧ d ≤ e := by
  obtain ⟨s, rfl⟩ := hp
  induction T generalizing p s with
  | leaf =>
    cases p with
    | nil => exact ⟨0, rfl, by cases s <;> simp [fieldNodeDepth] at hr; omega⟩
    | cons a p => cases a <;> simp [fieldNodeDepth] at hr
  | @advance n T ih =>
    cases p with
    | nil =>
      refine ⟨n+1, rfl, ?_⟩
      cases s with
      | nil => simp [fieldNodeDepth] at hr; omega
      | cons a s =>
        cases a <;> simp [fieldNodeDepth] at hr
        obtain ⟨e, he, hd⟩ := ih (p := []) (s := s) hr
        simp [fieldNodeDepth] at he
        omega
    | cons a p =>
      cases a <;> simp [fieldNodeDepth] at hr ⊢
      exact ih (p := p) s hr
  | @fork n S T ihS ihT =>
    cases p with
    | nil =>
      refine ⟨n, rfl, ?_⟩
      cases s with
      | nil => simp [fieldNodeDepth] at hr; omega
      | cons a s =>
        cases a <;> simp [fieldNodeDepth] at hr
        · obtain ⟨e, he, hd⟩ := ihS (p := []) (s := s) hr
          simp [fieldNodeDepth] at he
          omega
        · obtain ⟨e, he, hd⟩ := ihT (p := []) (s := s) hr
          simp [fieldNodeDepth] at he
          omega
    | cons a p =>
      cases a <;> simp [fieldNodeDepth] at hr ⊢
      · exact ihS (p := p) s hr
      · exact ihT (p := p) s hr

private theorem terminal_depth {n : ℕ} (T : FiniteTerminalGenealogy n) (a : SpinAddress T) :
    fieldNodeDepth T (terminalNode T a) = some 0 := by
  induction T with
  | leaf => rfl
  | advance T ih => simpa only [terminalNode, fieldNodeDepth] using ih a
  | fork S T ihS ihT =>
    cases a with
    | inl a => simpa only [terminalNode, Sum.elim_inl, fieldNodeDepth] using ihS a
    | inr a => simpa only [terminalNode, Sum.elim_inr, fieldNodeDepth] using ihT a

private theorem ancestry_trans {v k : ℕ} {T : MarkedSkeleton v k} {a b c : Fin (v+1)}
    (hab : onAncestry T a b) (hbc : onAncestry T b c) : onAncestry T a c := by
  obtain ⟨i, hi⟩ := onAncestry_iff_exists.mp hab
  obtain ⟨j, hj⟩ := onAncestry_iff_exists.mp hbc
  exact onAncestry_iff_exists.mpr ⟨j + i, by rw [ascend_add, hj, hi]⟩

private theorem longestCommonNode {n : ℕ} (T : FiniteTerminalGenealogy n) (a b : SpinAddress T) :
    ∃ p, p <+: terminalNode T a ∧ p <+: terminalNode T b ∧
      fieldNodeDepth T p = some (observationCommonLevel T a b) ∧
      ∀ u, u <+: terminalNode T a → u <+: terminalNode T b → u <+: p := by
  induction T with
  | leaf =>
    exact ⟨[], List.nil_prefix, List.nil_prefix, rfl, fun _ hu _ => hu⟩
  | advance T ih =>
    obtain ⟨p, ha, hb, hd, hmax⟩ := ih a b
    refine ⟨.advance :: p, ?_, ?_, ?_, ?_⟩
    · simpa only [terminalNode, List.cons_prefix_cons, true_and] using ha
    · simpa only [terminalNode, List.cons_prefix_cons, true_and] using hb
    · simpa only [fieldNodeDepth, observationCommonLevel, Sum.elim_inl, Sum.elim_inr] using hd
    · intro u hua hub
      cases u with
      | nil => exact List.nil_prefix
      | cons e u =>
        simp only [terminalNode, List.cons_prefix_cons] at hua hub ⊢
        exact ⟨hua.1, hmax u hua.2 hub.2⟩
  | fork S T ihS ihT =>
    cases a <;> cases b <;> simp only [terminalNode, Sum.elim_inl, Sum.elim_inr]
    · rename_i a b
      obtain ⟨p, ha, hb, hd, hmax⟩ := ihS a b
      refine ⟨.left :: p, ?_, ?_, ?_, ?_⟩
      · simpa only [List.cons_prefix_cons, true_and] using ha
      · simpa only [List.cons_prefix_cons, true_and] using hb
      · simpa only [fieldNodeDepth, observationCommonLevel, Sum.elim_inl, Sum.elim_inr] using hd
      · intro u hua hub
        cases u with
        | nil => exact List.nil_prefix
        | cons e u =>
          simp only [List.cons_prefix_cons] at hua hub ⊢
          exact ⟨hua.1, hmax u hua.2 hub.2⟩
    · refine ⟨[], List.nil_prefix, List.nil_prefix, rfl, ?_⟩
      intro u hua hub
      cases u with
      | nil => exact List.nil_prefix
      | cons e u =>
        simp only [List.cons_prefix_cons] at hua hub
        cases hua.1.symm.trans hub.1
    · refine ⟨[], List.nil_prefix, List.nil_prefix, rfl, ?_⟩
      intro u hua hub
      cases u with
      | nil => exact List.nil_prefix
      | cons e u =>
        simp only [List.cons_prefix_cons] at hua hub
        cases hua.1.symm.trans hub.1
    · rename_i a b
      obtain ⟨p, ha, hb, hd, hmax⟩ := ihT a b
      refine ⟨.right :: p, ?_, ?_, ?_, ?_⟩
      · simpa only [List.cons_prefix_cons, true_and] using ha
      · simpa only [List.cons_prefix_cons, true_and] using hb
      · simpa only [fieldNodeDepth, observationCommonLevel, Sum.elim_inl, Sum.elim_inr] using hd
      · intro u hua hub
        cases u with
        | nil => exact List.nil_prefix
        | cons e u =>
          simp only [List.cons_prefix_cons] at hua hub ⊢
          exact ⟨hua.1, hmax u hua.2 hub.2⟩

private theorem contraction_prefix_ancestry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) {p r : List FieldStep} {d : ℕ}
    (hp : p <+: r) (hr : fieldNodeDepth G.tree r = some d) :
    onAncestry T (C.point p).1 (C.point r).1 := by
  obtain ⟨s, rfl⟩ := hp
  induction s using List.reverseRecOn generalizing d with
  | nil => simpa only [List.append_nil] using ancestry_refl T (C.point p).1
  | append_singleton s a ih =>
    rw [← List.append_assoc] at hr ⊢
    obtain ⟨e, he, _⟩ := prefix_depth (List.prefix_append (p ++ s) [a]) hr
    apply ancestry_trans (ih he)
    have h := C.edge (p ++ s) a e d he hr
    split at h
    · rw [h]
      exact ancestry_refl T _
    · rcases h.2 with heq | ⟨_, _, hparent⟩
      · rw [heq]
        exact ancestry_refl T _
      · apply (ancestry_parent_iff T _ _).mpr
        rw [hparent]
        exact Or.inr (ancestry_refl T _)

private theorem contraction_covers_ancestor {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) {p : List FieldStep} {d : ℕ} {i : Fin (v+1)}
    (hp : fieldNodeDepth G.tree p = some d)
    (hi : onAncestry T i (C.point p).1) (hne : i ≠ (C.point p).1) :
    ∃ u, u <+: p ∧ C.point u = (i, T.level i) := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    rw [C.root] at hi hne
    obtain ⟨n, hn⟩ := onAncestry_iff_exists.mp hi
    rw [ascend_root] at hn
    exact (hne hn.symm).elim
  | append_singleton p a ih =>
    have hpre := List.prefix_append p [a]
    obtain ⟨e, he, _⟩ := prefix_depth hpre hp
    have liftWitness (h₁ : onAncestry T i (C.point p).1) (h₂ : i ≠ (C.point p).1) :
        ∃ u, u <+: p ++ [a] ∧ C.point u = (i, T.level i) := by
      obtain ⟨u, hu, hc⟩ := ih he h₁ h₂
      exact ⟨u, hu.trans hpre, hc⟩
    have h := C.edge p a e d he hp
    split at h
    · rw [h] at hi hne
      exact liftWitness hi hne
    · rcases h.2 with heq | ⟨ht, _, hparent⟩
      · rw [← heq] at hi hne
        exact liftWitness hi hne
      · have ha := ((ancestry_parent_iff T _ _).mp hi).resolve_left hne
        rw [hparent] at ha
        by_cases hie : i = (C.point p).1
        · exact ⟨p, hpre, Prod.ext hie.symm (ht.trans (congrArg T.level hie.symm))⟩
        · exact liftWitness ha hie

private theorem contraction_terminal_vertex {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) {a : Fin (v+1)} {i : Fin k} (h : onAncestry T a (T.terminal i)) :
    ∃ p, p <+: terminalNode G.tree (G.labels i) ∧ C.point p = (a, T.level a) := by
  by_cases he : a = T.terminal i
  · subst a
    refine ⟨_, ⟨[], List.append_nil _⟩, ?_⟩
    rw [C.terminals, T.ends]
  · apply contraction_covers_ancestor C (terminal_depth _ _)
    · rwa [C.terminals]
    · rwa [C.terminals]

private theorem contraction_meets {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i j : Fin k) :
    meetLevel G.level (G.labels i) (G.labels j) =
      addressMeet T (T.terminal i, 1) (T.terminal j, 1) := by
  let q := meetLevel G.level (G.labels i) (G.labels j)
  obtain ⟨p, hpi, hpj, hpd, hpmax⟩ := longestCommonNode G.tree (G.labels i) (G.labels j)
  have hupper (a : Fin (v+1)) (hi : onAncestry T a (T.terminal i))
      (hj : onAncestry T a (T.terminal j)) : T.level a ≤ q := by
    obtain ⟨u, hui, hu⟩ := contraction_terminal_vertex C hi
    obtain ⟨w, hwj, hw⟩ := contraction_terminal_vertex C hj
    obtain ⟨d, hd, _⟩ := prefix_depth hui (terminal_depth G.tree (G.labels i))
    obtain ⟨e, he, _⟩ := prefix_depth hwj (terminal_depth G.tree (G.labels j))
    obtain ⟨b, s, t, n, hus, hwt, hb, hbd, _⟩ :=
      C.zeroOnly u w d e hd he (hu.trans hw.symm)
    have hbi := (show b <+: u from ⟨s, hus.symm⟩).trans hui
    have hbj := (show b <+: w from ⟨t, hwt.symm⟩).trans hwj
    obtain ⟨n', hn', hle⟩ := prefix_depth (hpmax b hbi hbj) hpd
    have hn : n' = n := Option.some.inj (hn'.symm.trans hb)
    have hlevel := (C.location u d hd).2
    rw [hu, ← hbd, ← hn] at hlevel
    exact hlevel.trans_le (G.schedule.1 hle)
  have hai : onAncestry T (C.point p).1 (T.terminal i) := by
    have h := contraction_prefix_ancestry C hpi (terminal_depth G.tree (G.labels i))
    rwa [C.terminals] at h
  have haj : onAncestry T (C.point p).1 (T.terminal j) := by
    have h := contraction_prefix_ancestry C hpj (terminal_depth G.tree (G.labels j))
    rwa [C.terminals] at h
  change q = _
  by_cases h : T.terminal i = T.terminal j
  · simp only [addressMeet, h, ite_true, min_self]
    apply le_antisymm
    · exact q.property.2
    · simpa only [T.ends] using hupper (T.terminal j)
        (h ▸ ancestry_refl T (T.terminal i)) (ancestry_refl T _)
  · have hij : ¬ onAncestry T (T.terminal i) (T.terminal j) := by
      intro hij
      have hlt := level_lt_of_ancestry hij h
      rw [T.ends, T.ends] at hlt
      exact (lt_irrefl _ hlt)
    have hji : ¬ onAncestry T (T.terminal j) (T.terminal i) := by
      intro hji
      have hlt := level_lt_of_ancestry hji (Ne.symm h)
      rw [T.ends, T.ends] at hlt
      exact (lt_irrefl _ hlt)
    simp only [addressMeet, h, hij, hji, ite_false]
    let levels : Set ℝ := {r | ∃ a, onAncestry T a (T.terminal i) ∧
      onAncestry T a (T.terminal j) ∧ r = (T.level a : ℝ)}
    have hmem : (T.level (C.point p).1 : ℝ) ∈ levels := ⟨_, hai, haj, rfl⟩
    have hbound : ∀ r ∈ levels, r ≤ (q : ℝ) := by
      rintro r ⟨a, hi, hj, rfl⟩
      exact hupper a hi hj
    have hle := legal_level_le (C.location p _ hpd).1
    rw [(C.location p _ hpd).2] at hle
    change (q : ℝ) ≤ (T.level (C.point p).1 : ℝ) at hle
    have hbd : BddAbove levels := ⟨(q : ℝ), hbound⟩
    have hs : sSup levels = (q : ℝ) :=
      le_antisymm (csSup_le ⟨_, hmem⟩ hbound)
        (hle.trans (le_csSup hbd hmem))
    change q = projIcc 0 1 _ (sSup levels)
    rw [hs]
    exact (projIcc_of_mem _ q.property).symm

private theorem measurable_edgeField {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {Ω : Type*} [MeasurableSpace Ω] {a q : Ω → Level} {x : Ω → Fin m → ℝ}
    {w : Ω → VectorBrownianSample m} (ha : Measurable a) (hq : Measurable q)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => edgeField R (a z) (x z) (w z) (q z)) := by
  apply Measurable.of_eval
  intro i
  obtain ⟨C, hC⟩ := (hR.2.2.2 i).2.2
  have ht := ((hC.continuous.measurable.comp hq).sub (hC.continuous.measurable.comp ha)).real_toNNReal
  have hW := measurable_uncurry_of_continuous_of_measurable
    Paper.continuous_canonicalBrownian Paper.measurable_canonicalBrownian
  exact ((measurable_pi_apply i).comp hx).add (hW.comp (ht.prodMk ((measurable_pi_apply i).comp hw)))

private def gridLevel (a : Level) (k j : ℕ) : Level :=
  projIcc 0 1 (by norm_num) (1 - (1 - (a : ℝ)) * (j : ℝ) / (k : ℝ))

private theorem continuous_gridLevel (k j : ℕ) : Continuous (fun a => gridLevel a k j) := by
  unfold gridLevel
  fun_prop

private theorem gridLevel_antitone (a : Level) (k : ℕ) : Antitone (gridLevel a k) := by
  intro j l hjl
  apply monotone_projIcc
  have hc : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
  have hn : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc) (Nat.cast_nonneg k)) _

private theorem gridLevel_zero (a : Level) (k : ℕ) : gridLevel a k 0 = 1 := by
  unfold gridLevel
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
  rw [projIcc_of_mem _ (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
  rfl

private abbrev RowInput (m : ℕ) := Couplings m × Level × (Fin m → ℝ)

private theorem continuous_rowEnergy {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Continuous (fun p : Couplings m × (Fin m → ℝ) => rowEnergy R p.1 p.2 σ) := by
  unfold rowEnergy
  fun_prop

private theorem measurable_gridPotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (k j : ℕ) : Measurable (fun p : RowInput m => gridPotential R p.1 p.2.1 k j p.2.2) := by
  induction j with
  | zero =>
    simp only [gridPotential]
    exact Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
      Real.measurable_exp.comp ((continuous_rowEnergy R σ).measurable.comp
        (measurable_fst.prodMk measurable_snd.snd)))
  | succ j ih =>
    let left (p : RowInput m) := gridLevel p.2.1 k (j+1)
    let right (p : RowInput m) := gridLevel p.2.1 k j
    let mass (p : RowInput m) := Paper.parisiCDF R.μ (left p)
    let next (p : RowInput m × VectorBrownianSample m) :=
      gridPotential R p.1.1 p.1.2.1 k j (edgeField R (left p.1) p.1.2.2 p.2 (right p.1))
    have hl : Measurable left := (continuous_gridLevel k (j+1)).measurable.comp measurable_snd.fst
    have hr : Measurable right := (continuous_gridLevel k j).measurable.comp measurable_snd.fst
    have hm : Measurable mass := (Paper.parisiCDF_monotone R.μ).measurable.comp
      (measurable_subtype_coe.comp hl)
    have hn : Measurable next := ih.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk
        (measurable_edgeField R hR (hl.comp measurable_fst) (hr.comp measurable_fst)
          measurable_fst.snd.snd measurable_snd)))
    have hexp := Real.measurable_exp.comp ((hm.comp measurable_fst).mul hn)
    exact Measurable.ite (hm (measurableSet_singleton 0))
      hn.stronglyMeasurable.integral_prod_right'.measurable
      ((Real.measurable_log.comp hexp.stronglyMeasurable.integral_prod_right'.measurable).div hm)

private theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    Measurable (fun p : RowInput m => rowPotential R p.1 p.2.1 p.2.2) := by
  exact (StronglyMeasurable.limUnder (l := atTop) (fun k =>
    (measurable_gridPotential R hR (2^k) (2^k)).stronglyMeasurable)).measurable

private abbrev rowPartition {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :=
  ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)

private theorem rowPartition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    0 < rowPartition R g x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

private theorem gaussianEdgeEnergy {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b : Level} (hab : a ≤ b) (x : Fin m → ℝ) (σ : Configuration m) (u : ℝ) :
    Integrable (fun w => Real.exp (u * rowEnergy R g (edgeField R a x w b) σ))
        (vectorBrownianMeasure m) ∧
      (∫ w, Real.exp (u * rowEnergy R g (edgeField R a x w b) σ) ∂vectorBrownianMeasure m) =
        Real.exp (u * rowEnergy R g x σ +
          ∑ i, (R.clock i b - R.clock i a) * u ^ 2 / 2) := by
  let t (i : Fin m) := (R.clock i b - R.clock i a).toNNReal
  let h (i : Fin m) (w : Paper.BrownianSample) :=
    Real.exp ((u * Paper.spinSign (σ i)) * Paper.canonicalBrownian (t i) w)
  have hh (i : Fin m) :
      HasLaw (Paper.canonicalBrownian (t i)) (gaussianReal 0 (t i)) Paper.canonicalBrownianMeasure :=
    Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _
  have hint (i : Fin m) : Integrable (h i) Paper.canonicalBrownianMeasure := by
    have hme : Measurable (fun z : ℝ => Real.exp ((u * Paper.spinSign (σ i)) * z)) := by fun_prop
    exact (integrable_map_measure hme.aestronglyMeasurable
      (Paper.measurable_canonicalBrownian (t i)).aemeasurable).mp
      (by rw [(hh i).map_eq]; exact integrable_exp_mul_gaussianReal _)
  have he (w : VectorBrownianSample m) :
      Real.exp (u * rowEnergy R g (edgeField R a x w b) σ) =
      Real.exp (u * rowEnergy R g x σ) * ∏ i, h i (w i) := by
    rw [← Real.exp_sum]
    rw [← Real.exp_add]
    congr 1
    have hr : rowEnergy R g (edgeField R a x w b) σ =
        rowEnergy R g x σ + ∑ i, Paper.canonicalBrownian (t i) (w i) * Paper.spinSign (σ i) := by
      simp only [rowEnergy, edgeField, add_mul, Finset.sum_add_distrib, t]
      abel
    rw [hr, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  constructor
  · exact (Integrable.fintype_prod hint).const_mul _
  · rw [integral_const_mul, vectorBrownianMeasure, integral_fintype_prod_eq_prod]
    have hi (i : Fin m) :
        (∫ w, h i w ∂Paper.canonicalBrownianMeasure) =
          Real.exp ((R.clock i b - R.clock i a) * u ^ 2 / 2) := by
      change mgf (Paper.canonicalBrownian (t i)) Paper.canonicalBrownianMeasure
        (u * Paper.spinSign (σ i)) = _
      rw [mgf_gaussianReal (hh i), zero_mul, zero_add, mul_pow, Paper.spinSign_sq,
        mul_one, Real.coe_toNNReal _ (sub_nonneg.mpr ((hR.2.2.2 i).2.1 hab))]
    simp_rw [hi, ← Real.exp_sum, ← Real.exp_add]

private def edgeVarianceHalf {m : ℕ} (R : CascadeRow m) (a b : Level) : ℝ :=
  ∑ i, (R.clock i b - R.clock i a) / 2

private theorem edgeVarianceHalf_add {m : ℕ} (R : CascadeRow m) (a b c : Level) :
    edgeVarianceHalf R a b + edgeVarianceHalf R b c = edgeVarianceHalf R a c := by
  simp only [edgeVarianceHalf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem gridPotential_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    (∀ σ : Configuration m, rowEnergy R g x σ ≤ gridPotential R g a k j x) ∧
      gridPotential R g a k j x ≤ Real.log (rowPartition R g x) +
        edgeVarianceHalf R (gridLevel a k j) 1 := by
  induction j generalizing x with
  | zero =>
    refine ⟨fun σ => ?_, ?_⟩
    · change rowEnergy R g x σ ≤ Real.log (rowPartition R g x)
      rw [← Real.log_exp (rowEnergy R g x σ)]
      exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum
        (fun j _ => (Real.exp_pos (rowEnergy R g x j)).le) (Finset.mem_univ σ))
    · rw [gridLevel_zero]
      simp [gridPotential, edgeVarianceHalf]
  | succ j ih =>
    let l := gridLevel a k (j+1)
    let r := gridLevel a k j
    let α := Paper.parisiCDF R.μ l
    let Y (w : VectorBrownianSample m) := edgeField R l x w r
    let f (w : VectorBrownianSample m) := gridPotential R g a k j (Y w)
    let P := vectorBrownianMeasure m
    have hlr : l ≤ r := gridLevel_antitone a k (Nat.le_succ j)
    have hα : 0 < α := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 l.property.1)
    have hα1 : α ≤ 1 := Paper.parisiCDF_le_one R.μ _
    have hme : Measurable f :=
      (measurable_gridPotential R hR k j).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_edgeField R hR measurable_const measurable_const measurable_const measurable_id)))
    have hdom (w : VectorBrownianSample m) : Real.exp (f w) ≤
        Real.exp (edgeVarianceHalf R r 1) * rowPartition R g (Y w) := by
      have h := Real.exp_le_exp.mpr (ih (Y w)).2
      rwa [Real.exp_add, Real.exp_log (rowPartition_pos R g _), mul_comm] at h
    have hz : Integrable (fun w => rowPartition R g (Y w)) P :=
      integrable_finsetSum _ fun σ _ => by
        simpa only [one_mul] using (gaussianEdgeEnergy R hR g hlr x σ 1).1
    have hdomInt := hz.const_mul (Real.exp (edgeVarianceHalf R r 1))
    have hInt : Integrable (fun w => Real.exp (f w)) P :=
      hdomInt.mono' (Real.measurable_exp.comp hme).aestronglyMeasurable
        (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hdom w)
    have hsInt : Integrable (fun w => Real.exp (α * f w)) P := by
      apply ((integrable_const (1 : ℝ)).add hInt).mono'
        (Real.measurable_exp.comp (hme.const_mul α)).aestronglyMeasurable
      refine Eventually.of_forall fun w => ?_
      change ‖Real.exp (α * f w)‖ ≤ 1 + Real.exp (f w)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      by_cases h : 0 ≤ f w
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_left zero_le_one)
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le (le_of_lt (not_le.mp h)))).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hform : gridPotential R g a k (j+1) x = Real.log (∫ w, Real.exp (α * f w) ∂P) / α := by
      change (if α = 0 then _ else _) = _
      exact ite_eq_right hα.ne'
    have hmass : 0 < ∫ w, Real.exp (α * f w) ∂P :=
      integral_exp_pos_of_integrable P _ hsInt
    refine ⟨?_, ?_⟩
    · intro σ
      have hg := gaussianEdgeEnergy R hR g hlr x σ α
      have he : Real.exp (α * rowEnergy R g x σ) ≤ ∫ w, Real.exp (α * f w) ∂P := by
        refine (le_trans ?_ (integral_mono hg.1 hsInt fun w =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((ih (Y w)).1 σ) hα.le)))
        rw [hg.2]
        apply Real.exp_le_exp.mpr
        apply le_add_of_nonneg_right
        exact Finset.sum_nonneg fun i _ =>
          div_nonneg (mul_nonneg (sub_nonneg.mpr ((hR.2.2.2 i).2.1 hlr)) (sq_nonneg _)) (by norm_num)
      rw [hform, le_div_iff₀ hα, mul_comm]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
    · have hn : 0 < ∫ w, Real.exp (f w) ∂P :=
        integral_exp_pos_of_integrable P _ hInt
      have hj := (Real.concaveOn_rpow hα.le hα1).le_map_integral
        (Real.continuous_rpow_const hα.le).continuousOn isClosed_Ici
        (Eventually.of_forall fun w => (Real.exp_pos (f w)).le) hInt
        (show Integrable ((fun z : ℝ => z ^ α) ∘ fun w => Real.exp (f w)) P by
          simpa only [Function.comp_def, ← Real.exp_mul, mul_comm] using hsInt)
      have hlog := Real.log_le_log hmass
        (show (∫ w, Real.exp (α * f w) ∂P) ≤ (∫ w, Real.exp (f w) ∂P) ^ α by
          simpa only [← Real.exp_mul, mul_comm] using hj)
      rw [Real.log_rpow hn] at hlog
      have hcompare : Real.log (∫ w, Real.exp (α * f w) ∂P) / α ≤
          Real.log (∫ w, Real.exp (f w) ∂P) := by
        rwa [div_le_iff₀ hα, mul_comm]
      rw [hform]
      apply hcompare.trans
      have hZ : (∫ w, rowPartition R g (Y w) ∂P) =
          rowPartition R g x * Real.exp (edgeVarianceHalf R l r) := by
        rw [integral_finsetSum _ (fun σ _ => by
          simpa only [one_mul] using (gaussianEdgeEnergy R hR g hlr x σ 1).1)]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        simpa only [one_mul, one_pow, mul_one, Real.exp_add, edgeVarianceHalf] using
          (gaussianEdgeEnergy R hR g hlr x σ 1).2
      have hB : (∫ w, Real.exp (edgeVarianceHalf R r 1) * rowPartition R g (Y w) ∂P) =
          Real.exp (Real.log (rowPartition R g x) + edgeVarianceHalf R l 1) := by
        rw [integral_const_mul, hZ, ← edgeVarianceHalf_add R l r 1]
        simp only [Real.exp_add, Real.exp_log (rowPartition_pos R g x)]
        ring
      have hfirst := integral_mono hInt hdomInt hdom
      rw [hB] at hfirst
      simpa only [Real.log_exp] using Real.log_le_log hn hfirst

private theorem rowPotential_bounds {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) (σ : Configuration m) :
    min (Classical.choice (inferInstance : Nonempty ℝ)) (rowEnergy R g x σ) ≤ rowPotential R g a x ∧
      rowPotential R g a x ≤ max (Classical.choice (inferInstance : Nonempty ℝ))
        (Real.log (rowPartition R g x) + edgeVarianceHalf R 0 1) := by
  let f (j : ℕ) := gridPotential R g a (2^j) (2^j) x
  by_cases h : ∃ z, Tendsto f atTop (𝓝 z)
  · have ht : Tendsto f atTop (𝓝 (rowPotential R g a x)) := tendsto_nhds_limUnder h
    refine ⟨ge_of_tendsto ht (.of_forall fun j => ?_), le_of_tendsto ht (.of_forall fun j => ?_)⟩
    · exact (min_le_right _ _).trans ((gridPotential_bounds R hR g a _ _ x).1 σ)
    · have hv : edgeVarianceHalf R (gridLevel a (2^j) (2^j)) 1 ≤ edgeVarianceHalf R 0 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact sub_le_sub_left ((hR.2.2.2 i).2.1 (gridLevel a (2^j) (2^j)).property.1) _
      exact ((gridPotential_bounds R hR g a _ _ x).2.trans (add_le_add (le_refl _) hv)).trans (le_max_right _ _)
  · have hz : rowPotential R g a x = Classical.choice (inferInstance : Nonempty ℝ) :=
      limUnder_of_not_tendsto h
    rw [hz]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

private abbrev VectorLevelPath (m : ℕ) := Fin m → C(Level, ℝ)

private def clipLevel (a b r : Level) : Level := max a (min b r)

private theorem clipLevel_continuous (a b : Level) : Continuous (clipLevel a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private def rowClockElapsed {m : ℕ} (R : CascadeRow m) (i : Fin m) (a r : Level) : ℝ≥0 :=
  (R.clock i r - R.clock i a).toNNReal

private theorem rowClockElapsed_continuous {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (i : Fin m) (a : Level) : Continuous (rowClockElapsed R i a) := by
  obtain ⟨C, hC⟩ := (hR.2.2.2 i).2.2
  exact continuous_real_toNNReal.comp (hC.continuous.sub continuous_const)

private theorem rowClockElapsed_mono {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (i : Fin m) (a : Level) : Monotone (rowClockElapsed R i a) :=
  fun _ _ h => Real.toNNReal_mono (sub_le_sub_right ((hR.2.2.2 i).2.1 h) _)

private theorem rowClockElapsed_zero {m : ℕ} (R : CascadeRow m) (i : Fin m) (a : Level) :
    rowClockElapsed R i a a = 0 := by
  simp [rowClockElapsed]

private theorem rowClockElapsed_add {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (i : Fin m) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) :
    rowClockElapsed R i a b + rowClockElapsed R i b c = rowClockElapsed R i a c := by
  apply NNReal.coe_injective
  simp only [rowClockElapsed, NNReal.coe_add,
    Real.coe_toNNReal _ (sub_nonneg.mpr ((hR.2.2.2 i).2.1 hab)),
    Real.coe_toNNReal _ (sub_nonneg.mpr ((hR.2.2.2 i).2.1 hbc)),
    Real.coe_toNNReal _ (sub_nonneg.mpr ((hR.2.2.2 i).2.1 (hab.trans hbc)))]
  ring

private def scalarLevelPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (i : Fin m) (x : ℝ) (w : Paper.BrownianSample) : C(Level, ℝ) :=
  ⟨fun r => x + Paper.canonicalBrownian (rowClockElapsed R i a (clipLevel a b r)) w,
    continuous_const.add ((Paper.continuous_canonicalBrownian w).comp
      ((rowClockElapsed_continuous R hR i a).comp (clipLevel_continuous a b)))⟩

private def levelPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a b : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : VectorLevelPath m :=
  fun i => scalarLevelPath R hR a b i (x i) (w i)

private theorem measurable_levelPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a b : Level)
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Fin m → ℝ} {w : Ω → VectorBrownianSample m}
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => levelPath R hR a b (x z) (w z)) := by
  apply Measurable.of_eval
  intro i
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact (measurable_pi_apply i).comp
    (measurable_edgeField R hR (a := fun _ => a) (q := fun _ => clipLevel a b r)
      measurable_const measurable_const hx hw)

private def shiftedLevelPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (b c : Level) (i : Fin m) (t : ℝ≥0) (w : Paper.BrownianSample) : C(Level, ℝ) :=
  ⟨fun r => Paper.canonicalBrownian (t + rowClockElapsed R i b (clipLevel b c r)) w -
    Paper.canonicalBrownian t w, ((Paper.continuous_canonicalBrownian w).comp
      (continuous_const.add ((rowClockElapsed_continuous R hR i b).comp (clipLevel_continuous b c)))).sub
        continuous_const⟩

private theorem measurable_shiftedLevelPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (b c : Level) (i : Fin m) (t : ℝ≥0) : Measurable (shiftedLevelPath R hR b c i t) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact (Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)

private theorem shiftedLevelPath_law {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (b c : Level) (i : Fin m) (t : ℝ≥0) :
    Paper.canonicalBrownianMeasure.map (shiftedLevelPath R hR b c i t) =
      Paper.canonicalBrownianMeasure.map (scalarLevelPath R hR b c i 0) := by
  let read (f : ℝ≥0 → ℝ) (r : Level) := f (rowClockElapsed R i b (clipLevel b c r))
  have hread : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have hshift : Measurable (fun w : Paper.BrownianSample => fun u : ℝ≥0 =>
      Paper.canonicalBrownian (t+u) w - Paper.canonicalBrownian t w) :=
    Measurable.of_eval fun _ => (Paper.measurable_canonicalBrownian _).sub (Paper.measurable_canonicalBrownian _)
  have hsc : Measurable (scalarLevelPath R hR b c i 0) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro r
    exact measurable_const.add (Paper.measurable_canonicalBrownian _)
  apply continuousRealPathMeasure_ext
  rw [Measure.map_map measurable_continuousRealPath_coe (measurable_shiftedLevelPath R hR b c i t),
    Measure.map_map measurable_continuousRealPath_coe hsc]
  have he := congrArg (fun (P : Measure (ℝ≥0 → ℝ)) => P.map read) (canonicalFutureBrownian_fullLaw t)
  rw [Measure.map_map hread hshift,
    Measure.map_map hread (Measurable.of_eval Paper.measurable_canonicalBrownian)] at he
  simpa only [Function.comp_def, scalarLevelPath, shiftedLevelPath, ContinuousMap.coe_mk, read, zero_add] using he

private theorem scalarLevelPath_indep {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a ≤ b) (i : Fin m) (x : ℝ) :
    IndepFun (scalarLevelPath R hR a b i x)
      (shiftedLevelPath R hR b c i (rowClockElapsed R i a b)) Paper.canonicalBrownianMeasure := by
  let t := rowClockElapsed R i a b
  have hle (r : Level) : rowClockElapsed R i a (clipLevel a b r) ≤ t :=
    rowClockElapsed_mono R hR i a (max_le hab (min_le_left _ _))
  let readPast (p : Iic t → ℝ) (r : Level) := x + p ⟨rowClockElapsed R i a (clipLevel a b r), hle r⟩
  let readFuture (p : ℝ≥0 → ℝ) (r : Level) := p (rowClockElapsed R i b (clipLevel b c r))
  have hPast : Measurable readPast :=
    Measurable.of_eval fun _ => measurable_const.add (measurable_pi_apply _)
  have hFuture : Measurable readFuture := Measurable.of_eval fun _ => measurable_pi_apply _
  have hi := ((Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.indepFun_shift t).comp
    hFuture hPast).symm
  have hspace : (inferInstance : MeasurableSpace C(Level, ℝ)) =
      MeasurableSpace.pi.comap (fun path : C(Level, ℝ) => fun r => path r) := by
    calc
      _ = ⨆ r : Level, (inferInstance : MeasurableSpace ℝ).comap
          (fun path : C(Level, ℝ) => path r) := ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = _ := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
          Function.comp_def]
  apply (IndepFun_iff_Indep _ _ _).mpr
  have hp := congrArg (MeasurableSpace.comap (scalarLevelPath R hR a b i x)) hspace
  have hf := congrArg (MeasurableSpace.comap (shiftedLevelPath R hR b c i t)) hspace
  rw [MeasurableSpace.comap_comp] at hp hf
  rw [hp, hf]
  exact (IndepFun_iff_Indep _ _ _).mp hi

private theorem levelPaths_joint_law {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a ≤ b) (x : Fin m → ℝ) :
    (vectorBrownianMeasure m).map (fun w => (levelPath R hR a b x w,
      fun i => shiftedLevelPath R hR b c i (rowClockElapsed R i a b) (w i))) =
      ((vectorBrownianMeasure m).map (levelPath R hR a b x)).prod
        ((vectorBrownianMeasure m).map (levelPath R hR b c 0)) := by
  let f i := scalarLevelPath R hR a b i (x i)
  let g i := shiftedLevelPath R hR b c i (rowClockElapsed R i a b)
  let h i := scalarLevelPath R hR b c i 0
  have hf (i : Fin m) : Measurable (f i) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro r
    exact measurable_const.add (Paper.measurable_canonicalBrownian _)
  have hg (i : Fin m) : Measurable (g i) := measurable_shiftedLevelPath R hR b c i _
  have hh (i : Fin m) : Measurable (h i) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro r
    exact measurable_const.add (Paper.measurable_canonicalBrownian _)
  let (i : Fin m) : IsProbabilityMeasure (Paper.canonicalBrownianMeasure.map (g i)) :=
    (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
  let (i : Fin m) : IsProbabilityMeasure (Paper.canonicalBrownianMeasure.map (h i)) :=
    (Measure.isProbabilityMeasure_map_iff (hh i).aemeasurable).mpr inferInstance
  have hi := indepFun_finiteProduct (fun _ => Paper.canonicalBrownianMeasure) f g hf hg
    (fun i => scalarLevelPath_indep R hR hab i (x i))
  refine (hi.map_prod_eq_prod_map_map
    (Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)).aemeasurable
    (Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply i)).aemeasurable).trans ?_
  unfold vectorBrownianMeasure
  congr 1
  change Measure.map (fun (w : VectorBrownianSample m) i => g i (w i)) _ =
    Measure.map (fun (w : VectorBrownianSample m) i => h i (w i)) _
  rw [Measure.pi_map_pi (fun i => (hg i).aemeasurable), Measure.pi_map_pi (fun i => (hh i).aemeasurable)]
  congr 1
  funext i
  exact shiftedLevelPath_law R hR b c i _

private def levelPathValue {m : ℕ} (p : VectorLevelPath m) (r : Level) : Fin m → ℝ :=
  fun i => p i r

private theorem continuous_levelPathValue {m : ℕ} :
    Continuous (fun z : VectorLevelPath m × Level => levelPathValue z.1 z.2) := by
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

private def addLevelPaths {m : ℕ} (p : VectorLevelPath m × VectorLevelPath m) : VectorLevelPath m :=
  fun i => p.1 i + p.2 i

private theorem measurable_addLevelPaths (m : ℕ) :
    Measurable (addLevelPaths (m := m)) := by
  apply Measurable.of_eval
  intro i
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact ((continuous_eval_const r).measurable.comp
    ((measurable_pi_apply i).comp measurable_fst)).add
    ((continuous_eval_const r).measurable.comp ((measurable_pi_apply i).comp measurable_snd))

private theorem levelPath_on_segment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b r : Level} (ha : a ≤ r) (hb : r ≤ b) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    levelPathValue (levelPath R hR a b x w) r = edgeField R a x w r := by
  have he : clipLevel a b r = r := by simp [clipLevel, min_eq_right hb, max_eq_right ha]
  funext i
  change edgeField R a x w (clipLevel a b r) i = _
  rw [he]

private theorem edgeField_at_start {m : ℕ} (R : CascadeRow m) (a : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : edgeField R a x w a = x := by
  funext i
  simp [edgeField]

private theorem levelPath_glue_after_shift {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    addLevelPaths (levelPath R hR a b x w,
      fun i => shiftedLevelPath R hR b c i (rowClockElapsed R i a b) (w i)) =
      levelPath R hR a c x w := by
  funext i
  ext r
  change (x i + Paper.canonicalBrownian (rowClockElapsed R i a (clipLevel a b r)) (w i)) +
    (Paper.canonicalBrownian (rowClockElapsed R i a b + rowClockElapsed R i b (clipLevel b c r)) (w i) -
      Paper.canonicalBrownian (rowClockElapsed R i a b) (w i)) =
    x i + Paper.canonicalBrownian (rowClockElapsed R i a (clipLevel a c r)) (w i)
  by_cases hr : r ≤ b
  · simp only [clipLevel, min_eq_right hr, min_eq_right (hr.trans hbc),
      max_eq_left hr, rowClockElapsed_zero, add_zero, sub_self]
  · have hbr : b ≤ r := le_of_not_ge hr
    have ht : b ≤ min c r := le_min hbc hbr
    simp only [clipLevel, min_eq_left hbr, max_eq_right hab, max_eq_right ht,
      max_eq_right (hab.trans ht), rowClockElapsed_add R hR i hab ht]
    ring

private theorem levelPath_glue_eval {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (u v : VectorBrownianSample m) (r : Level) :
    levelPathValue (addLevelPaths (levelPath R hR a b x u, levelPath R hR b c 0 v)) r =
      if r ≤ b then observedSegment R a b x u r
      else observedSegment R b c (edgeField R a x u b) v r := by
  funext i
  split
  · rename_i hr
    change edgeField R a x u (clipLevel a b r) i + edgeField R b 0 v (clipLevel b c r) i =
      edgeField R a x u (clipLevel a b r) i
    rw [show clipLevel b c r = b by simp [clipLevel, min_eq_right (hr.trans hbc), max_eq_left hr],
      edgeField_at_start]
    simp
  · rename_i hr
    have hbr : b ≤ r := le_of_not_ge hr
    change edgeField R a x u (clipLevel a b r) i + edgeField R b 0 v (clipLevel b c r) i =
      edgeField R b (edgeField R a x u b) v (clipLevel b c r) i
    rw [show clipLevel a b r = b by simp [clipLevel, min_eq_left hbr, max_eq_right hab]]
    simp [edgeField]

private theorem referenceLevelPath_glue {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ) :
    (vectorBrownianMeasure m).map (levelPath R hR a c x) =
      ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map
        (fun z => addLevelPaths (levelPath R hR a b x z.1, levelPath R hR b c 0 z.2)) := by
  have hpre : Measurable (levelPath R hR a b x) :=
    measurable_levelPath R hR a b (x := fun _ => x) (w := id) measurable_const measurable_id
  have hpost : Measurable (levelPath R hR b c 0) :=
    measurable_levelPath R hR b c (x := fun _ => 0) (w := id) measurable_const measurable_id
  have hshift : Measurable (fun w : VectorBrownianSample m => fun i =>
      shiftedLevelPath R hR b c i (rowClockElapsed R i a b) (w i)) :=
    Measurable.of_eval fun i =>
      (measurable_shiftedLevelPath R hR b c i _).comp (measurable_pi_apply i)
  have h := congrArg (fun μ : Measure (VectorLevelPath m × VectorLevelPath m) =>
    μ.map addLevelPaths) (levelPaths_joint_law R hR (c := c) hab x)
  rw [Measure.map_map (measurable_addLevelPaths _) (hpre.prodMk hshift),
    Measure.map_prod_map _ _ hpre hpost,
    Measure.map_map (measurable_addLevelPaths _) (hpre.prodMap hpost)] at h
  have he :
      (addLevelPaths ∘ fun w => (levelPath R hR a b x w,
        fun i => shiftedLevelPath R hR b c i (rowClockElapsed R i a b) (w i))) =
      levelPath R hR a c x :=
    funext (levelPath_glue_after_shift R hR hab hbc x)
  rw [he] at h
  exact h

set_option maxHeartbeats 900000 in
private theorem potentialAlongPath_integrable {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (p : VectorLevelPath m) (μ : Measure Level) [IsFiniteMeasure μ] :
    Integrable (fun r => rowPotential R g r (levelPathValue p r)) μ := by
  let d := Classical.choice (inferInstance : Nonempty ℝ)
  let σ : Configuration m := fun _ => false
  have hp : Continuous (levelPathValue p) :=
    continuous_levelPathValue.comp (continuous_const.prodMk continuous_id)
  have hme : Measurable (fun r => rowPotential R g r (levelPathValue p r)) :=
    (measurable_rowPotential R hR).comp (measurable_const.prodMk (measurable_id.prodMk hp.measurable))
  have hL : Continuous (fun r => min d (rowEnergy R g (levelPathValue p r) σ)) :=
    continuous_const.min ((continuous_rowEnergy R σ).comp (continuous_const.prodMk hp))
  have hZ : Continuous (fun r => rowPartition R g (levelPathValue p r)) :=
    continuous_finsetSum _ fun τ _ =>
      Real.continuous_exp.comp ((continuous_rowEnergy R τ).comp (continuous_const.prodMk hp))
  have hB : Continuous (fun r => max d (Real.log (rowPartition R g (levelPathValue p r)) +
      edgeVarianceHalf R 0 1)) :=
    continuous_const.max ((hZ.log fun _ => (rowPartition_pos R g _).ne').add continuous_const)
  obtain ⟨l, hl⟩ := (isCompact_range hL).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range hB).bddAbove
  exact Integrable.of_bound hme.aestronglyMeasurable (max (-l) b)
    (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_le]
      have ⟨h₁, h₂⟩ := rowPotential_bounds R hR g r (levelPathValue p r) σ
      have hneg : -(max (-l) b) ≤ l := by
        simpa only [neg_neg] using neg_le_neg (le_max_left (-l) b)
      exact ⟨hneg.trans ((hl (mem_range_self r)).trans h₁),
        h₂.trans ((hb (mem_range_self r)).trans (le_max_right (-l) b))⟩)

private def pathAction {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (p : VectorLevelPath m) : ℝ :=
  let U := fun r => rowPotential R g r (levelPathValue p r)
  Paper.parisiCDF R.μ b * U b - Paper.parisiCDF R.μ a * U a -
    ∫ r in Ioc a b, U r ∂(R.μ : Measure Level)

set_option maxHeartbeats 900000 in
private theorem measurable_pathAction {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) : Measurable (pathAction R g a b) := by
  have hU : Measurable (fun z : VectorLevelPath m × Level =>
      rowPotential R g z.2 (levelPathValue z.1 z.2)) :=
    (measurable_rowPotential R hR).comp (measurable_const.prodMk
      (measurable_snd.prodMk continuous_levelPathValue.measurable))
  have hm (q : Level) : Measurable (fun p : VectorLevelPath m =>
      rowPotential R g q (levelPathValue p q)) :=
    hU.comp (measurable_id.prodMk measurable_const)
  exact (((hm b).const_mul _).sub ((hm a).const_mul _)).sub
    (hU.stronglyMeasurable.integral_prod_right' (ν := (R.μ : Measure Level).restrict (Ioc a b))).measurable

private theorem pathAction_add {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (p : VectorLevelPath m) :
    pathAction R g a c p = pathAction R g a b p + pathAction R g b c p := by
  have h := potentialAlongPath_integrable R hR g p (R.μ : Measure Level)
  unfold pathAction
  dsimp only
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc h.integrableOn h.integrableOn]
  ring

private theorem pathAction_congr {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    {a b : Level} (hab : a ≤ b) {p q : VectorLevelPath m}
    (h : ∀ r ∈ Icc a b, levelPathValue p r = levelPathValue q r) :
    pathAction R g a b p = pathAction R g a b q := by
  unfold pathAction
  dsimp only
  rw [h b ⟨hab, le_rfl⟩, h a ⟨le_rfl, hab⟩]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact congrArg (rowPotential R g r) (h r ⟨hr.1.le, hr.2⟩)

private theorem parisiCDF_left_add_atom (μ : Paper.ParisiMeasure) (b : Level) :
    Paper.parisiCDF μ b = (μ : Measure Level).real (Iio b) + (μ : Measure Level).real {b} := by
  have he : {r : Level | (r : ℝ) ≤ (b : ℝ)} = Iio b ∪ {b} := by
    ext r
    change r ≤ b ↔ r < b ∨ r = b
    exact le_iff_lt_or_eq
  have hd : Disjoint (Iio b) {b} := by simp
  change (μ : Measure Level).real {r : Level | (r : ℝ) ≤ (b : ℝ)} = _
  rw [he, measureReal_union hd (measurableSet_singleton b)]

private theorem free_restrict_away_from_zero {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {s : Set Level} (h : zeroOverlap ∉ s) :
    (R.μ : Measure Level).restrict s = (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict s := by
  classical
  have he : (R.μ : Measure Level) =
      ENNReal.ofReal R.s • Measure.dirac zeroOverlap + QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
    (QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s
      ⟨hR.1.1.le, hR.1.2.le⟩ hR.2.1).symm
  rw [he, Measure.restrict_add, Measure.restrict_smul, restrict_dirac, ite_eq_right h, smul_zero, zero_add]

private def pathDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level) :
    VectorLevelPath m → ℝ≥0∞ :=
  fun p => ENNReal.ofReal (Real.exp (pathAction R g a b p))

private theorem measurable_pathDensity {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) : Measurable (pathDensity R g a b) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pathAction R hR g a b))

private theorem freshEdge_eq_pathDensity {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b : Level} (hab : a ≤ b) (x : Fin m → ℝ) :
    freshEdge R g a b x =
      (vectorBrownianMeasure m).withDensity (fun w => pathDensity R g a b (levelPath R hR a b x w)) := by
  unfold freshEdge
  dsimp only
  apply congrArg ((vectorBrownianMeasure m).withDensity)
  funext w
  apply congrArg (fun z : ℝ => ENNReal.ofReal (Real.exp z))
  by_cases h : a = b
  · subst b
    simp [pathAction]
  · have hlt := lt_of_le_of_ne hab h
    rw [ite_eq_right h]
    let U (r : Level) := rowPotential R g r (levelPathValue (levelPath R hR a b x w) r)
    have hm := potentialAlongPath_integrable R hR g (levelPath R hR a b x w) (R.μ : Measure Level)
    have he : Ioc a b = Ioo a b ∪ {b} := by
      simpa only [Icc_self] using (Ioo_union_Icc_eq_Ioc hlt (le_refl b)).symm
    have hdisjoint : Disjoint (Ioo a b) {b} := by simp
    have hfree : zeroOverlap ∉ Ioo a b := fun hh => (not_lt_of_ge a.property.1) hh.1
    have heq (r : Level) (hr : r ∈ Ioo a b) : U r = rowPotential R g r (edgeField R a x w r) :=
      congrArg (rowPotential R g r) (levelPath_on_segment R hR hr.1.le hr.2.le x w)
    have hIa : U a = rowPotential R g a x := by
      unfold U
      rw [levelPath_on_segment R hR le_rfl hab, edgeField_at_start]
    have hIb : U b = rowPotential R g b (edgeField R a x w b) :=
      congrArg (rowPotential R g b) (levelPath_on_segment R hR hab le_rfl x w)
    have hInt : (∫ r in Ioo a b, U r ∂(R.μ : Measure Level)) =
        ∫ r in Ioo a b, rowPotential R g r (edgeField R a x w r)
          ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s := by
      rw [free_restrict_away_from_zero R hR hfree]
      exact setIntegral_congr_fun measurableSet_Ioo heq
    change (R.μ : Measure Level).real (Iio b) * _ - _ - _ =
      Paper.parisiCDF R.μ b * U b - Paper.parisiCDF R.μ a * U a -
        ∫ r in Ioc a b, U r ∂(R.μ : Measure Level)
    rw [he, setIntegral_union hdisjoint (measurableSet_singleton b) hm.integrableOn hm.integrableOn,
      integral_singleton, smul_eq_mul, hInt, hIa, hIb, parisiCDF_left_add_atom R.μ b]
    rw [levelPath_on_segment R hR hab le_rfl x w]
    ring

private theorem pathDensity_glue {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (u v : VectorBrownianSample m) :
    pathDensity R g a c (addLevelPaths (levelPath R hR a b x u, levelPath R hR b c 0 v)) =
      pathDensity R g a b (levelPath R hR a b x u) *
        pathDensity R g b c (levelPath R hR b c (edgeField R a x u b) v) := by
  let p := addLevelPaths (levelPath R hR a b x u, levelPath R hR b c 0 v)
  have hpre : pathAction R g a b p = pathAction R g a b (levelPath R hR a b x u) := by
    apply pathAction_congr R g hab
    intro r hr
    exact (levelPath_glue_eval R hR hab hbc x u v r).trans (ite_eq_left hr.2)
  have hpost : pathAction R g b c p =
      pathAction R g b c (levelPath R hR b c (edgeField R a x u b) v) := by
    apply pathAction_congr R g hbc
    intro r hr
    by_cases h : r ≤ b
    · have he : r = b := le_antisymm h hr.1
      subst r
      rw [levelPath_glue_eval R hR hab hbc, ite_eq_left le_rfl]
      change levelPathValue (levelPath R hR a b x u) b = _
      rw [levelPath_on_segment R hR hab le_rfl, levelPath_on_segment R hR le_rfl hbc, edgeField_at_start]
    · exact (levelPath_glue_eval R hR hab hbc x u v r).trans (ite_eq_right h)
  change pathDensity R g a c p = _
  simp only [pathDensity, pathAction_add R hR g hab hbc p, hpre, hpost, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem bind_weighted_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : Measure A) (Q : Measure B) [SFinite Q]
    {F : A × B → C} {e : A → ℝ≥0∞} {d : A × B → ℝ≥0∞}
    (hF : Measurable F) (he : Measurable e) (hd : Measurable d) :
    (P.withDensity e).bind (fun u => (Q.withDensity (fun v => d (u,v))).map (fun v => F (u,v))) =
      ((P.prod Q).withDensity (fun z => e z.1 * d z)).map F := by
  classical
  let K (u : A) := (Q.withDensity (fun v => d (u,v))).map (fun v => F (u,v))
  let f (s : Set C) : A × B → ℝ≥0∞ := (F ⁻¹' s).indicator d
  have hm (s : Set C) (hs : MeasurableSet s) : Measurable (f s) :=
    hd.indicator (hF hs)
  have hKset (s : Set C) (hs : MeasurableSet s) (u : A) :
      K u s = ∫⁻ v, f s (u,v) ∂Q := by
    have hFu : Measurable (fun v : B => F (u,v)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    change ((Q.withDensity (fun v => d (u,v))).map (fun v => F (u,v))) s = _
    rw [Measure.map_apply hFu hs, withDensity_apply _ (hFu hs), ← lintegral_indicator (hFu hs)]
    rfl
  have hK : Measurable K := Measure.measurable_of_measurable_coe K fun s hs => by
    simp only [hKset s hs]
    exact Measurable.lintegral_prod_right' (ν := Q) (hm s hs)
  change (P.withDensity e).bind K = _
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable]
  simp_rw [hKset s hs]
  rw [lintegral_withDensity_eq_lintegral_mul _ he
    (Measurable.lintegral_prod_right' (ν := Q) (hm s hs)),
    Measure.map_apply hF hs, withDensity_apply _ (hF hs), ← lintegral_indicator (hF hs)]
  have hfac : (F ⁻¹' s).indicator (fun z => e z.1 * d z) = fun z => e z.1 * f s z := by
    funext z
    by_cases hz : z ∈ F ⁻¹' s <;> simp [f, hz]
  have hmul : Measurable (fun z => e z.1 * f s z) :=
    (he.comp measurable_fst).mul (hm s hs)
  rw [hfac, lintegral_prod _ hmul.aemeasurable]
  apply lintegral_congr
  intro u
  have hsec : Measurable (fun v : B => f s (u,v)) :=
    (hm s hs).comp (measurable_const.prodMk measurable_id)
  exact (lintegral_const_mul _ hsec).symm

set_option maxHeartbeats 1200000 in
private theorem measurable_edge_weight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Couplings m} {x : Ω → Fin m → ℝ}
    (a b : Level) (hg : Measurable g) (hx : Measurable x) :
    Measurable (fun v : Ω × VectorBrownianSample m =>
      pathDensity R (g v.1) a b (levelPath R hR a b (x v.1) v.2)) := by
  let p (v : Ω × VectorBrownianSample m) := levelPath R hR a b (x v.1) v.2
  have hp : Measurable p := measurable_levelPath R hR a b (hx.comp measurable_fst) measurable_snd
  unfold pathDensity pathAction
  apply Measurable.ennreal_ofReal
  apply Real.measurable_exp.comp
  have hpU (h : Level) : Measurable (fun v : Ω × VectorBrownianSample m =>
      rowPotential R (g v.1) h (levelPathValue (p v) h)) :=
    (measurable_rowPotential R hR).comp ((hg.comp measurable_fst).prodMk
      (measurable_const.prodMk (continuous_levelPathValue.measurable.comp
        (hp.prodMk measurable_const))))
  have hpI : Measurable (fun v : Ω × VectorBrownianSample m =>
      ∫ r in Ioc a b, rowPotential R (g v.1) r (levelPathValue (p v) r)
        ∂(R.μ : Measure Level)) := by
    have h := (measurable_rowPotential R hR).comp
      ((hg.comp measurable_fst.fst).prodMk
        (measurable_snd.prodMk (continuous_levelPathValue.measurable.comp
          ((hp.comp measurable_fst).prodMk measurable_snd))))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  exact ((measurable_const.mul (hpU b)).sub (measurable_const.mul (hpU a))).sub hpI

set_option maxHeartbeats 800000 in
private theorem measurable_edge_integral {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Couplings m} {x : Ω → Fin m → ℝ}
    {a b : Level} (hab : a ≤ b) (hg : Measurable g) (hx : Measurable x)
    {F : Ω × VectorBrownianSample m → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z => ∫⁻ w, F (z,w) ∂freshEdge R (g z) a b (x z)) := by
  let P := vectorBrownianMeasure m
  let d (v : Ω × VectorBrownianSample m) :=
    pathDensity R (g v.1) a b (levelPath R hR a b (x v.1) v.2)
  have hd : Measurable d := measurable_edge_weight R hR a b hg hx
  have hident (z : Ω) :
      (∫⁻ w, F (z,w) ∂freshEdge R (g z) a b (x z)) =
        ∫⁻ w, d (z,w) * F (z,w) ∂P := by
    rw [freshEdge_eq_pathDensity R hR (g z) hab (x z)]
    exact lintegral_withDensity_eq_lintegral_mul _
      (hd.comp measurable_prodMk_left) (hF.comp measurable_prodMk_left)
  simp_rw [hident]
  exact (hd.mul hF).lintegral_prod_right'

set_option maxHeartbeats 1300000 in
private theorem edge_lintegral_glue {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    {F : VectorLevelPath m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F (levelPath R hR a c x w) ∂freshEdge R g a c x) =
      ∫⁻ u, (∫⁻ v, F (addLevelPaths (levelPath R hR a b x u, levelPath R hR b c 0 v))
        ∂freshEdge R g b c (edgeField R a x u b)) ∂freshEdge R g a b x := by
  let P := vectorBrownianMeasure m
  let full := levelPath R hR a c x
  let pre := levelPath R hR a b x
  let post := levelPath R hR b c 0
  let glued (z : VectorBrownianSample m × VectorBrownianSample m) :=
    addLevelPaths (pre z.1, post z.2)
  let next (z : VectorBrownianSample m × VectorBrownianSample m) :=
    levelPath R hR b c (edgeField R a x z.1 b) z.2
  let e (u : VectorBrownianSample m) := pathDensity R g a b (pre u)
  let d (z : VectorBrownianSample m × VectorBrownianSample m) := pathDensity R g b c (next z)
  let weight := pathDensity R g a c
  have hfull : Measurable full :=
    measurable_levelPath R hR a c (x := fun _ => x) (w := id) measurable_const measurable_id
  have hpre : Measurable pre :=
    measurable_levelPath R hR a b (x := fun _ => x) (w := id) measurable_const measurable_id
  have hpost : Measurable post :=
    measurable_levelPath R hR b c (x := fun _ => 0) (w := id) measurable_const measurable_id
  have hglued : Measurable glued :=
    (measurable_addLevelPaths _).comp ((hpre.comp measurable_fst).prodMk (hpost.comp measurable_snd))
  have hnext : Measurable next :=
    measurable_levelPath R hR b c
      (measurable_edgeField R hR measurable_const measurable_const measurable_const measurable_fst)
      measurable_snd
  have he : Measurable e := (measurable_pathDensity R hR g a b).comp hpre
  have hd : Measurable d := (measurable_pathDensity R hR g b c).comp hnext
  have hw : Measurable weight := measurable_pathDensity R hR g a c
  have hweight : (fun z => weight (glued z)) = fun z => e z.1 * d z :=
    funext fun z => pathDensity_glue R hR g hab hbc x z.1 z.2
  have hmap : (freshEdge R g a c x).map full =
      (P.withDensity e).bind (fun u =>
        (P.withDensity (fun v => d (u,v))).map (fun v => glued (u,v))) := by
    calc
      _ = (P.map full).withDensity weight := by
        rw [freshEdge_eq_pathDensity R hR g (hab.trans hbc) x,
          ← FRSB.map_withDensity_pullback P full hfull weight hw]
      _ = ((P.prod P).withDensity (fun z => e z.1 * d z)).map glued := by
        rw [show P.map full = (P.prod P).map glued from referenceLevelPath_glue R hR hab hbc x,
          ← FRSB.map_withDensity_pullback (P.prod P) glued hglued weight hw, hweight]
      _ = _ := (bind_weighted_map P P hglued he hd).symm
  rw [← lintegral_map hF hfull, hmap]
  have hK : Measurable (fun u =>
      (P.withDensity (fun v => d (u,v))).map (fun v => glued (u,v))) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hEq (u : VectorBrownianSample m) :
        ((P.withDensity (fun v => d (u,v))).map (fun v => glued (u,v))) s =
          ∫⁻ v, (glued ⁻¹' s).indicator d (u,v) ∂P := by
      have hf : Measurable (fun v : VectorBrownianSample m => glued (u,v)) :=
        hglued.comp measurable_prodMk_left
      have hh := hf hs
      rw [Measure.map_apply hf hs, withDensity_apply _ hh,
        ← lintegral_indicator hh]
      rfl
    simp_rw [hEq]
    exact (hd.indicator (hglued hs)).lintegral_prod_right'
  rw [Measure.lintegral_bind hK.aemeasurable hF.aemeasurable, freshEdge_eq_pathDensity R hR g hab x]
  apply lintegral_congr
  intro u
  have hf : Measurable (fun v : VectorBrownianSample m => glued (u,v)) :=
    hglued.comp measurable_prodMk_left
  rw [freshEdge_eq_pathDensity R hR g hbc (edgeField R a x u b), lintegral_map hF hf]

private abbrev FieldValue (m : ℕ) := Fin m → ℝ

private abbrev LeafReadout (m r : ℕ) := Configuration m × (Fin r → FieldValue m)

private def prependObservations {m r : ℕ} (mark : Fin r → Level) (b : Level)
    (p : VectorLevelPath m) (z : LeafReadout m r) : LeafReadout m r :=
  (z.1, fun i => if mark i ≤ b then levelPathValue p (mark i) else z.2 i)

private theorem measurable_prependObservations {m r : ℕ} (mark : Fin r → Level) (b : Level) :
    Measurable (fun z : VectorLevelPath m × LeafReadout m r =>
      prependObservations mark b z.1 z.2) := by
  refine measurable_snd.fst.prodMk (Measurable.of_eval fun i => ?_)
  change Measurable (fun z : VectorLevelPath m × LeafReadout m r =>
    if mark i ≤ b then levelPathValue z.1 (mark i) else z.2.2 i)
  split
  · exact continuous_levelPathValue.measurable.comp (measurable_fst.prodMk measurable_const)
  · exact (measurable_pi_apply i).comp measurable_snd.snd

private inductive TimedTree (I : Type)
  | leaf (i : I)
  | fork (left right : TimedTree I)
  | edge (endLevel : Level) (child : TimedTree I)

private def TimedTree.fromNative {I : Type} (q : ℕ → Level) :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → (SpinAddress T → I) → TimedTree I
  | _, .leaf, f => .leaf (f ())
  | _, .fork T U, f => .fork (fromNative q T (f ∘ Sum.inl)) (fromNative q U (f ∘ Sum.inr))
  | _, @FiniteTerminalGenealogy.advance j T, f => .edge (q j) (fromNative q T f)

private inductive TimedTree.Valid {I : Type} : Level → TimedTree I → Prop
  | leaf (i : I) : Valid 1 (.leaf i)
  | fork {a T U} : Valid a T → Valid a U → Valid a (.fork T U)
  | edge {a b T} : a ≤ b → Valid b T → Valid a (.edge b T)

private theorem TimedTree.valid_fromNative {I : Type} (q : ℕ → Level) (hq : Antitone q)
    (hzero : q 0 = 1) {j : ℕ} (T : FiniteTerminalGenealogy j) (f : SpinAddress T → I) :
    Valid (q j) (fromNative q T f) := by
  induction T with
  | leaf => simpa only [fromNative, hzero] using Valid.leaf (f ())
  | fork T U ihT ihU => exact Valid.fork (ihT _) (ihU _)
  | advance T ih => exact Valid.edge (hq (Nat.le_succ _)) (ih _)

private def TimedTree.evaluate {I : Type} {m r : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level) :
    TimedTree I → Level → FieldValue m → (I → LeafReadout m r → ℝ≥0∞) → ℝ≥0∞
  | .leaf i, _, x, F => ∫⁻ σ, F i (σ, fun _ => x) ∂rowGibbs R g x
  | .fork T U, a, x, F => evaluate R hR g mark T a x F * evaluate R hR g mark U a x F
  | .edge b T, a, x, F =>
    ∫⁻ w, evaluate R hR g mark T b (edgeField R a x w b)
      (fun i z => F i (prependObservations mark b (levelPath R hR a b x w) z))
      ∂freshEdge R g a b x

private def gibbsWeight {m : ℕ} (R : CascadeRow m)
    (z : Couplings m × FieldValue m × Configuration m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rowEnergy R z.1 z.2.1 z.2.2) / rowPartition R z.1 z.2.1)

private theorem measurable_gibbsWeight {m : ℕ} (R : CascadeRow m) :
    Measurable (gibbsWeight R) := by
  have hm : Measurable (fun z : Couplings m × FieldValue m × Configuration m =>
      rowEnergy R z.1 z.2.1 z.2.2) := by
    have h : Measurable (fun p : Configuration m × (Couplings m × FieldValue m) =>
        rowEnergy R p.2.1 p.2.2 p.1) :=
      measurable_from_prod_countable_right fun σ => (continuous_rowEnergy R σ).measurable
    exact h.comp (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst))
  have hp : Measurable (fun z : Couplings m × FieldValue m × Configuration m =>
      rowPartition R z.1 z.2.1) :=
    Finset.measurable_sum _ fun σ _ =>
      Real.measurable_exp.comp ((continuous_rowEnergy R σ).measurable.comp
        (measurable_fst.prodMk measurable_snd.fst))
  unfold gibbsWeight
  exact ((Real.measurable_exp.comp hm).div hp).ennreal_ofReal

set_option maxHeartbeats 1200000 in
private theorem TimedTree.measurable_evaluate {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (mark : Fin r → Level) {T : TimedTree I} {a : Level}
    (hT : T.Valid a) {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Couplings m}
    {x : Ω → FieldValue m} (hg : Measurable g) (hx : Measurable x)
    {F : I → Ω × LeafReadout m r → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    Measurable (fun z => T.evaluate R hR (g z) mark a (x z) (fun i p => F i (z,p))) := by
  induction hT generalizing Ω with
  | leaf i =>
    let input (p : Ω × Configuration m) : Couplings m × FieldValue m × Configuration m :=
      (g p.1, x p.1, p.2)
    have hp : Measurable input :=
      (hg.comp measurable_fst).prodMk ((hx.comp measurable_fst).prodMk measurable_snd)
    let weight := gibbsWeight R ∘ input
    have he : Measurable weight := (measurable_gibbsWeight R).comp hp
    let query (p : Ω × Configuration m) : Ω × LeafReadout m r :=
      (p.1, p.2, fun _ => x p.1)
    have hq : Measurable query :=
      measurable_fst.prodMk (measurable_snd.prodMk (Measurable.of_eval fun _ => hx.comp measurable_fst))
    let test := F i ∘ query
    have hf : Measurable test := (hF i).comp hq
    have hEq (z : Ω) :
        (∫⁻ σ, test (z,σ) ∂rowGibbs R (g z) (x z)) =
        ∫⁻ σ, weight (z,σ) * test (z,σ) ∂(Measure.count : Measure (Configuration m)) := by
      change (∫⁻ σ, test (z,σ) ∂(Measure.count.withDensity (fun σ => weight (z,σ)))) = _
      exact lintegral_withDensity_eq_lintegral_mul _
        (he.comp (measurable_prodMk_left (x := z))) (hf.comp (measurable_prodMk_left (x := z)))
    change Measurable (fun z => ∫⁻ σ, test (z,σ) ∂rowGibbs R (g z) (x z))
    simp_rw [hEq]
    exact (he.mul hf).lintegral_prod_right'
  | fork hT hU ihT ihU =>
    exact (ihT hg hx hF).mul (ihU hg hx hF)
  | @edge a b T hab hT ih =>
    simp only [evaluate]
    let p (z : Ω × VectorBrownianSample m) := levelPath R hR a b (x z.1) z.2
    have hp : Measurable p :=
      measurable_levelPath R hR a b (hx.comp measurable_fst) measurable_snd
    let y (z : Ω × VectorBrownianSample m) := edgeField R a (x z.1) z.2 b
    have hy : Measurable y := measurable_edgeField R hR measurable_const measurable_const
      (hx.comp measurable_fst) measurable_snd
    let h (z : (Ω × VectorBrownianSample m) × LeafReadout m r) : Ω × LeafReadout m r :=
      (z.1.1, prependObservations mark b (p z.1) z.2)
    have hh : Measurable h := measurable_fst.fst.prodMk
      ((measurable_prependObservations mark b).comp ((hp.comp measurable_fst).prodMk measurable_snd))
    exact measurable_edge_integral R hR hab hg hx
      (ih (hg.comp measurable_fst) hy (fun i => (hF i).comp hh))

set_option maxHeartbeats 1000000 in
private theorem TimedTree.evaluate_edge_edge {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    (T : TimedTree I) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) (hT : T.Valid c)
    (x : FieldValue m) (F : I → LeafReadout m r → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (TimedTree.edge c T).evaluate R hR g mark a x F =
      (TimedTree.edge b (.edge c T)).evaluate R hR g mark a x F := by
  let A (p : VectorLevelPath m) := T.evaluate R hR g mark c (levelPathValue p c)
    (fun i z => F i (prependObservations mark c p z))
  have hA : Measurable A :=
    measurable_evaluate R hR mark hT measurable_const
      (continuous_levelPathValue.measurable.comp (measurable_id.prodMk measurable_const))
      (fun i => (hF i).comp (measurable_prependObservations mark c))
  simp only [evaluate]
  simp_rw [← levelPath_on_segment R hR (hab.trans hbc) (le_refl c) x]
  change (∫⁻ w, A (levelPath R hR a c x w) ∂freshEdge R g a c x) =
    (∫⁻ w, _ ∂freshEdge R g a b x)
  rw [edge_lintegral_glue R hR g hab hbc x hA]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro v
  let y := edgeField R a x u b
  have he : levelPathValue
      (addLevelPaths (levelPath R hR a b x u, levelPath R hR b c 0 v)) c =
      edgeField R b y v c := by
    rw [levelPath_glue_eval R hR hab hbc]
    by_cases hc : c ≤ b
    · obtain rfl := le_antisymm hc hbc
      rw [ite_eq_left le_rfl, observedSegment, min_self, max_eq_right hab,
        edgeField_at_start]
    · rw [ite_eq_right hc, observedSegment, min_self, max_eq_right hbc]
  unfold A
  rw [he]
  congr 1
  funext i z
  apply congrArg (F i)
  refine Prod.ext ?_ ?_
  · rfl
  funext t
  simp only [prependObservations]
  by_cases ht : mark t ≤ b
  · rw [ite_eq_left ht, ite_eq_left (ht.trans hbc), levelPath_glue_eval R hR hab hbc, ite_eq_left ht]
    rfl
  · rw [ite_eq_right ht]
    by_cases ht' : mark t ≤ c
    · rw [ite_eq_left ht', ite_eq_left ht', levelPath_glue_eval R hR hab hbc, ite_eq_right ht]
      rfl
    · rw [ite_eq_right ht', ite_eq_right ht']

private theorem TimedTree.evaluate_constant_prefix {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    {T : TimedTree I} {a : Level} (hT : T.Valid a) (x : FieldValue m)
    (F : I → LeafReadout m r → ℝ≥0∞) :
    T.evaluate R hR g mark a x (fun i z =>
      F i (z.1, fun t => if mark t ≤ a then x else z.2 t)) =
    T.evaluate R hR g mark a x F := by
  induction hT with
  | leaf i =>
    simp only [evaluate]
    congr 1
    funext σ
    simp
  | fork hT hU ihT ihU => simp only [evaluate, ihT, ihU]
  | @edge a b T hab hT ih =>
    simp only [evaluate]
    apply lintegral_congr
    intro w
    congr 1
    funext i z
    apply congrArg (F i)
    refine Prod.ext ?_ ?_
    · rfl
    funext t
    by_cases ht : mark t ≤ a
    · simp only [ht, ht.trans hab, ite_true, prependObservations]
      change x = observedSegment R a b x w (mark t)
      rw [observedSegment, min_eq_right (ht.trans hab), max_eq_left ht, edgeField_at_start]
    · exact ite_eq_right ht

private theorem TimedTree.evaluate_edge_self {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    {T : TimedTree I} {a : Level} (hT : T.Valid a) (x : FieldValue m)
    (F : I → LeafReadout m r → ℝ≥0∞) :
    (TimedTree.edge a T).evaluate R hR g mark a x F = T.evaluate R hR g mark a x F := by
  have hμ : freshEdge R g a a x = vectorBrownianMeasure m := by
    simp [freshEdge]
  simp only [evaluate, hμ, edgeField_at_start]
  have hP (w : VectorBrownianSample m) :
      (fun i z => F i (prependObservations mark a (levelPath R hR a a x w) z)) =
        fun i z => F i (z.1, fun t => if mark t ≤ a then x else z.2 t) := by
    funext i z
    apply congrArg (F i)
    refine Prod.ext ?_ ?_
    · rfl
    funext t
    unfold prependObservations
    dsimp only
    congr 1
    change observedSegment R a a x w (mark t) = x
    simp only [observedSegment, max_eq_left (min_le_left _ _), edgeField_at_start]
  simp only [hP, evaluate_constant_prefix R hR g mark hT, lintegral_const, measure_univ, mul_one]

private def TimedTree.pad {I : Type} (ts : List Level) (T : TimedTree I) : TimedTree I :=
  ts.foldr TimedTree.edge T

private theorem TimedTree.valid_pad {I : Type} {ts : List Level} {T : TimedTree I}
    {a b : Level} (hT : T.Valid b) (hab : a ≤ b)
    (hmem : ∀ c ∈ ts, a ≤ c ∧ c ≤ b) (hs : ts.Pairwise (· < ·))
    (hend : a < b → b ∈ ts) : (pad ts T).Valid a := by
  induction ts generalizing a with
  | nil =>
    have h : a = b := hab.antisymm (le_of_not_gt (fun h => List.not_mem_nil (hend h)))
    subst b
    exact hT
  | cons c ts ih =>
    have hc := hmem c List.mem_cons_self
    have hps := List.pairwise_cons.mp hs
    apply Valid.edge hc.1
    exact ih hc.2 (fun d hd => ⟨(hps.1 d hd).le, (hmem d (List.mem_cons_of_mem c hd)).2⟩)
      hps.2 (fun hcb => (List.mem_cons.mp (hend (hc.1.trans_lt hcb))).resolve_left hcb.ne')

private theorem TimedTree.evaluate_pad {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    {ts : List Level} {T : TimedTree I}
    {a b : Level} (hT : T.Valid b) (hab : a ≤ b)
    (hmem : ∀ c ∈ ts, a ≤ c ∧ c ≤ b) (hs : ts.Pairwise (· < ·))
    (hend : a < b → b ∈ ts)
    (x : FieldValue m) (F : I → LeafReadout m r → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (pad ts T).evaluate R hR g mark a x F =
      (TimedTree.edge b T).evaluate R hR g mark a x F := by
  induction ts generalizing a x F with
  | nil =>
    have h : a = b := hab.antisymm (le_of_not_gt (fun h => List.not_mem_nil (hend h)))
    subst b
    exact (evaluate_edge_self R hR g mark hT x F).symm
  | cons c ts ih =>
    have hc := hmem c List.mem_cons_self
    have hps := List.pairwise_cons.mp hs
    rw [evaluate_edge_edge R hR g mark T hc.1 hc.2 hT x F hF]
    change (TimedTree.edge c (pad ts T)).evaluate R hR g mark a x F = _
    simp only [evaluate]
    apply lintegral_congr
    intro w
    exact ih hc.2 (fun d hd => ⟨(hps.1 d hd).le, (hmem d (List.mem_cons_of_mem c hd)).2⟩)
      hps.2 (fun hcb => (List.mem_cons.mp (hend (hc.1.trans_lt hcb))).resolve_left hcb.ne')
      _ _ (fun i => (hF i).comp
        ((measurable_prependObservations mark c).comp (measurable_const.prodMk measurable_id)))

private def TimedTree.cuts (ts : List Level) (a b : Level) : List Level :=
  ts.filter fun c => decide (a < c ∧ c ≤ b)

private theorem TimedTree.mem_cuts {ts : List Level} {a b c : Level} :
    c ∈ cuts ts a b ↔ c ∈ ts ∧ a < c ∧ c ≤ b := by
  simp [cuts]

private theorem TimedTree.split_cuts (ts : List Level) (hs : ts.Pairwise (· < ·))
    {a b : Level} (hab : a ≤ b) :
    ts.filter (fun c => decide (a < c)) = cuts ts a b ++ ts.filter (fun c => decide (b < c)) := by
  induction ts with
  | nil => rfl
  | cons c ts ih =>
    have hs' := List.pairwise_cons.mp hs
    by_cases ha : a < c
    · by_cases hb : c ≤ b
      · simp [cuts, ha, hb, not_lt_of_ge hb] at ih ⊢
        exact ih hs'.2
      · have hbc := lt_of_not_ge hb
        have hempty : cuts (c :: ts) a b = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro d hd
          have h := mem_cuts.mp hd
          rcases List.mem_cons.mp h.1 with he | hd'
          · exact hb (he ▸ h.2.2)
          · exact (not_le_of_gt (hbc.trans (hs'.1 d hd'))) h.2.2
        have hfull (e : Level) (he : e < c) :
            (c :: ts).filter (fun d => decide (e < d)) = c :: ts := by
          apply List.filter_eq_self.mpr
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact decide_eq_true he
          · exact decide_eq_true (he.trans (hs'.1 _ hd))
        rw [hempty, List.nil_append, hfull _ ha, hfull _ hbc]
    · have hbc : ¬ b < c := fun h => ha (hab.trans_lt h)
      simpa [cuts, ha, hbc] using ih hs'.2

private def TimedTree.refineGrid {I : Type} (ts : List Level) :
    TimedTree I → Level → TimedTree I
  | .leaf i, _ => .leaf i
  | .fork T U, a => .fork (refineGrid ts T a) (refineGrid ts U a)
  | .edge b T, a => pad (cuts ts a b) (refineGrid ts T b)

private def TimedTree.edgeEnds {I : Type} : TimedTree I → List Level
  | .leaf _ => []
  | .fork T U => T.edgeEnds ++ U.edgeEnds
  | .edge b T => b :: T.edgeEnds

private theorem TimedTree.valid_refineGrid {I : Type} (ts : List Level) (hs : ts.Pairwise (· < ·))
    {T : TimedTree I} {a : Level} (hT : T.Valid a)
    (hends : ∀ b ∈ T.edgeEnds, b ∈ ts) : (refineGrid ts T a).Valid a := by
  induction hT with
  | leaf i => exact Valid.leaf i
  | fork hT hU ihT ihU =>
    exact Valid.fork (ihT fun b hb => hends b (List.mem_append_left _ hb))
      (ihU fun b hb => hends b (List.mem_append_right _ hb))
  | @edge a b T hab hT ih =>
    exact valid_pad (ih fun c hc => hends c (List.mem_cons_of_mem b hc)) hab
      (fun c hc => ⟨(mem_cuts.mp hc).2.1.le, (mem_cuts.mp hc).2.2⟩)
      (hs.filter _) (fun h => mem_cuts.mpr ⟨hends b List.mem_cons_self, h, le_rfl⟩)

private theorem TimedTree.evaluate_refineGrid {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    (ts : List Level) (hs : ts.Pairwise (· < ·)) {T : TimedTree I} {a : Level} (hT : T.Valid a)
    (hends : ∀ b ∈ T.edgeEnds, b ∈ ts)
    (x : FieldValue m) (F : I → LeafReadout m r → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (refineGrid ts T a).evaluate R hR g mark a x F = T.evaluate R hR g mark a x F := by
  induction hT generalizing x F with
  | leaf i => rfl
  | fork hT hU ihT ihU =>
    simp only [refineGrid, evaluate, ihT (fun b hb => hends b (List.mem_append_left _ hb)) x F hF,
      ihU (fun b hb => hends b (List.mem_append_right _ hb)) x F hF]
  | @edge a b T hab hT ih =>
    have ht (c : Level) (hc : c ∈ T.edgeEnds) : c ∈ ts := hends c (List.mem_cons_of_mem b hc)
    rw [refineGrid, evaluate_pad R hR g mark (valid_refineGrid ts hs hT ht) hab
      (fun c hc => ⟨(mem_cuts.mp hc).2.1.le, (mem_cuts.mp hc).2.2⟩)
      (hs.filter _) (fun h => mem_cuts.mpr ⟨hends b List.mem_cons_self, h, le_rfl⟩) x F hF]
    simp only [evaluate]
    apply lintegral_congr
    intro w
    exact ih ht _ _ (fun i => (hF i).comp
      ((measurable_prependObservations mark b).comp (measurable_const.prodMk measurable_id)))

private inductive TimedTree.OnGrid {I : Type} : List Level → TimedTree I → Prop
  | leaf (i : I) : OnGrid [] (.leaf i)
  | fork {ts T U} : OnGrid ts T → OnGrid ts U → OnGrid ts (.fork T U)
  | edge {ts b T} : OnGrid ts T → OnGrid (b :: ts) (.edge b T)

private theorem TimedTree.onGrid_pad {I : Type} (ts : List Level)
    {us : List Level} {T : TimedTree I} (h : T.OnGrid us) : (pad ts T).OnGrid (ts ++ us) := by
  induction ts with
  | nil => exact h
  | cons b ts ih => exact OnGrid.edge ih

private theorem TimedTree.onGrid_refineGrid {I : Type} (ts : List Level) (hs : ts.Pairwise (· < ·))
    {T : TimedTree I} {a : Level} (hT : T.Valid a) :
    (refineGrid ts T a).OnGrid (ts.filter (fun c => decide (a < c))) := by
  induction hT with
  | leaf i =>
    have h : ts.filter (fun c => decide ((1 : Level) < c)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have hl : c ≤ (1 : Level) := c.property.2
      exact (not_lt_of_ge hl) (of_decide_eq_true (List.mem_filter.mp hc).2)
    rw [h]
    exact OnGrid.leaf i
  | fork hT hU ihT ihU => exact OnGrid.fork ihT ihU
  | edge hab hT ih =>
    rw [refineGrid, split_cuts ts hs hab]
    exact onGrid_pad _ ih

private def TimedTree.leaves {I : Type} : TimedTree I → List I
  | .leaf i => [i]
  | .fork T U => T.leaves ++ U.leaves
  | .edge _ T => T.leaves

private theorem TimedTree.leaves_nonempty {I : Type} (T : TimedTree I) :
    ∃ i, i ∈ T.leaves := by
  induction T with
  | leaf i => exact ⟨i, List.mem_cons_self⟩
  | fork T U ihT ihU =>
    obtain ⟨i, hi⟩ := ihT
    exact ⟨i, List.mem_append_left _ hi⟩
  | edge b T ih => exact ih

private noncomputable def TimedTree.meet {I : Type} (T : TimedTree I) (a : Level)
    (i j : I) : Level :=
  match T with
  | .leaf _ => 1
  | .edge b T => T.meet b i j
  | .fork T U => by
    classical
    exact if i ∈ T.leaves ∧ j ∈ T.leaves then T.meet a i j
      else if i ∈ U.leaves ∧ j ∈ U.leaves then U.meet a i j else a

private theorem TimedTree.meet_ge {I : Type} {T : TimedTree I} {a : Level} (hT : T.Valid a)
    (i j : I) : a ≤ T.meet a i j := by
  classical
  induction hT with
  | leaf b => exact le_rfl
  | fork hT hU ihT ihU => simp only [meet]; split <;> first | exact ihT | split <;> first | assumption | exact le_rfl
  | edge hab hT ih => exact hab.trans ih

private theorem TimedTree.leaves_pad {I : Type} (ts : List Level) (T : TimedTree I) :
    (pad ts T).leaves = T.leaves := by
  induction ts with
  | nil => rfl
  | cons b ts ih => exact ih

private theorem TimedTree.leaves_refineGrid {I : Type} (ts : List Level) (T : TimedTree I)
    (a : Level) : (refineGrid ts T a).leaves = T.leaves := by
  induction T generalizing a with
  | leaf => rfl
  | fork T U ihT ihU => simp only [refineGrid, leaves, ihT, ihU]
  | edge b T ih => simp only [refineGrid, leaves_pad, leaves, ih]

private theorem TimedTree.meet_pad {I : Type} {ts : List Level} (T : TimedTree I)
    {a b : Level} (hab : a ≤ b) (hmem : ∀ c ∈ ts, a ≤ c ∧ c ≤ b)
    (hs : ts.Pairwise (· < ·)) (hend : a < b → b ∈ ts) (i j : I) :
    (pad ts T).meet a i j = T.meet b i j := by
  induction ts generalizing a with
  | nil =>
    have h : a = b := hab.antisymm (le_of_not_gt (fun h => List.not_mem_nil (hend h)))
    subst b
    rfl
  | cons c ts ih =>
    have hc := hmem c List.mem_cons_self
    have hps := List.pairwise_cons.mp hs
    exact ih hc.2 (fun d hd => ⟨(hps.1 d hd).le, (hmem d (List.mem_cons_of_mem c hd)).2⟩)
      hps.2 (fun hcb => (List.mem_cons.mp (hend (hc.1.trans_lt hcb))).resolve_left hcb.ne')

private theorem TimedTree.meet_refineGrid {I : Type} (ts : List Level) (hs : ts.Pairwise (· < ·))
    {T : TimedTree I} {a : Level} (hT : T.Valid a)
    (hends : ∀ b ∈ T.edgeEnds, b ∈ ts) (i j : I) :
    (refineGrid ts T a).meet a i j = T.meet a i j := by
  classical
  induction hT with
  | leaf => rfl
  | fork hT hU ihT ihU =>
    simp only [refineGrid, meet, leaves_refineGrid,
      ihT (fun b hb => hends b (List.mem_append_left _ hb)),
      ihU (fun b hb => hends b (List.mem_append_right _ hb))]
  | @edge a b T hab hT ih =>
    rw [refineGrid, meet_pad (refineGrid ts T b) hab
      (fun c hc => ⟨(mem_cuts.mp hc).2.1.le, (mem_cuts.mp hc).2.2⟩)
      (hs.filter _) (fun h => mem_cuts.mpr ⟨hends b List.mem_cons_self, h, le_rfl⟩)]
    exact ih fun c hc => hends c (List.mem_cons_of_mem b hc)

private theorem TimedTree.mem_leaves_fromNative {I : Type} (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (f : SpinAddress T → I) (i : I) :
    i ∈ (fromNative q T f).leaves ↔ ∃ v, f v = i := by
  induction T with
  | leaf =>
    constructor
    · intro h
      exact ⟨(), (List.mem_singleton.mp h).symm⟩
    · rintro ⟨⟨⟩, h⟩
      exact List.mem_singleton.mpr h.symm
  | advance T ih => exact ih f
  | fork T U ihT ihU =>
    simp only [fromNative, leaves, List.mem_append, ihT, ihU]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr b, hb⟩
    · rintro ⟨a | b, h⟩
      · exact Or.inl ⟨a, h⟩
      · exact Or.inr ⟨b, h⟩

private theorem TimedTree.disjoint_fromNative {I : Type} (q : ℕ → Level)
    {j : ℕ} (T U : FiniteTerminalGenealogy j) {f : SpinAddress (.fork T U) → I}
    (hf : Function.Injective f) :
    (fromNative q T (f ∘ Sum.inl)).leaves.Disjoint
      (fromNative q U (f ∘ Sum.inr)).leaves := by
  intro i hi hj
  obtain ⟨u, hu⟩ := (mem_leaves_fromNative q T _ i).mp hi
  obtain ⟨v, hv⟩ := (mem_leaves_fromNative q U _ i).mp hj
  have h : (Sum.inl u : SpinAddress T ⊕ SpinAddress U) = Sum.inr v := hf (hu.trans hv.symm)
  cases h

private theorem TimedTree.nodup_fromNative {I : Type} (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (f : SpinAddress T → I) (hf : Function.Injective f) :
    (fromNative q T f).leaves.Nodup := by
  induction T with
  | leaf => simp [fromNative, leaves]
  | advance T ih => exact ih f hf
  | fork T U ihT ihU =>
    exact List.Nodup.append (ihT _ (hf.comp Sum.inl_injective))
      (ihU _ (hf.comp Sum.inr_injective)) (disjoint_fromNative q T U hf)

private theorem TimedTree.meet_fromNative {I : Type} (q : ℕ → Level) (h0 : q 0 = 1)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (f : SpinAddress T → I) (hf : Function.Injective f)
    (u v : SpinAddress T) :
    (fromNative q T f).meet (q j) (f u) (f v) = q (observationCommonLevel T u v) := by
  classical
  induction T with
  | leaf => exact h0.symm
  | advance T ih => exact ih f hf u v
  | @fork j T U ihT ihU =>
    have hd := disjoint_fromNative q T U hf
    have hl (a : SpinAddress T) : f (Sum.inl a) ∈ (fromNative q T (f ∘ Sum.inl)).leaves :=
      (mem_leaves_fromNative q T _ _).mpr ⟨a, rfl⟩
    have hr (a : SpinAddress U) : f (Sum.inr a) ∈ (fromNative q U (f ∘ Sum.inr)).leaves :=
      (mem_leaves_fromNative q U _ _).mpr ⟨a, rfl⟩
    have hl' (a : SpinAddress T) : f (Sum.inl a) ∉ (fromNative q U (f ∘ Sum.inr)).leaves :=
      fun h => hd (hl a) h
    have hr' (a : SpinAddress U) : f (Sum.inr a) ∉ (fromNative q T (f ∘ Sum.inl)).leaves :=
      fun h => hd h (hr a)
    cases u <;> cases v <;> simp only [fromNative, meet, observationCommonLevel, Sum.elim_inl, Sum.elim_inr]
    · rw [ite_eq_left ⟨hl _, hl _⟩]
      exact ihT _ (hf.comp Sum.inl_injective) _ _
    · rw [ite_eq_right (fun h => hr' _ h.2), ite_eq_right (fun h => hl' _ h.1)]
    · rw [ite_eq_right (fun h => hr' _ h.1), ite_eq_right (fun h => hl' _ h.2)]
    · rw [ite_eq_right (fun h => hr' _ h.1), ite_eq_left ⟨hr _, hr _⟩]
      exact ihU _ (hf.comp Sum.inr_injective) _ _

private def TimedTree.components {I : Type} : TimedTree I → List (TimedTree I)
  | .fork T U => T.components ++ U.components
  | T => [T]

private theorem TimedTree.component_sub {I : Type} {T S : TimedTree I}
    (hS : S ∈ T.components) {i : I} (hi : i ∈ S.leaves) : i ∈ T.leaves := by
  induction T with
  | leaf j => cases (List.mem_singleton.mp hS); exact hi
  | edge b T => cases (List.mem_singleton.mp hS); exact hi
  | fork T U ihT ihU =>
    exact List.mem_append.mpr ((List.mem_append.mp hS).imp (fun h => ihT h) (fun h => ihU h))

private theorem TimedTree.component_of_leaf {I : Type} {T : TimedTree I}
    {i : I} (hi : i ∈ T.leaves) : ∃ S ∈ T.components, i ∈ S.leaves := by
  induction T with
  | leaf j => exact ⟨_, List.mem_cons_self, hi⟩
  | edge b T => exact ⟨_, List.mem_cons_self, hi⟩
  | fork T U ihT ihU =>
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨S, hS, hi⟩ := ihT h
      exact ⟨S, List.mem_append_left _ hS, hi⟩
    · obtain ⟨S, hS, hi⟩ := ihU h
      exact ⟨S, List.mem_append_right _ hS, hi⟩

private theorem TimedTree.components_disjoint {I : Type} {T : TimedTree I} (h : T.leaves.Nodup) :
    T.components.Pairwise (fun S U => S.leaves.Disjoint U.leaves) := by
  induction T with
  | leaf i => simp [components]
  | edge b T => simp [components]
  | fork T U ihT ihU =>
    have hd := List.nodup_append'.mp h
    exact List.pairwise_append.mpr ⟨ihT hd.1, ihU hd.2.1,
      fun S hS V hV => fun i hi hj => hd.2.2 (component_sub hS hi) (component_sub hV hj)⟩

private theorem TimedTree.components_nodup {I : Type} {T : TimedTree I} (h : T.leaves.Nodup) :
    T.components.Nodup := by
  apply (components_disjoint h).imp
  intro S U hd he
  subst U
  obtain ⟨i, hi⟩ := leaves_nonempty S
  exact hd hi hi

private theorem TimedTree.component_unique {I : Type} {T S U : TimedTree I}
    (hT : T.leaves.Nodup) (hS : S ∈ T.components) (hU : U ∈ T.components)
    {i : I} (hi : i ∈ S.leaves) (hj : i ∈ U.leaves) : S = U := by
  induction T with
  | leaf => exact (List.mem_singleton.mp hS).trans (List.mem_singleton.mp hU).symm
  | edge => exact (List.mem_singleton.mp hS).trans (List.mem_singleton.mp hU).symm
  | fork T V ihT ihV =>
    have hd := List.nodup_append'.mp hT
    rcases List.mem_append.mp hS with hs | hs <;> rcases List.mem_append.mp hU with hu | hu
    · exact ihT hd.1 hs hu
    · exact (hd.2.2 (component_sub hs hi) (component_sub hu hj)).elim
    · exact (hd.2.2 (component_sub hu hj) (component_sub hs hi)).elim
    · exact ihV hd.2.1 hs hu

private theorem TimedTree.component_shape {I : Type} {ts : List Level} {b : Level}
    {T : TimedTree I} (hT : T.OnGrid (b :: ts)) {a : Level} (hV : T.Valid a)
    {S : TimedTree I} (hS : S ∈ T.components) :
    ∃ Q, S = .edge b Q ∧ Q.OnGrid ts ∧ Q.Valid b := by
  cases hT with
  | edge h =>
    cases hV with
    | edge hab hv => exact ⟨_, List.mem_singleton.mp hS, h, hv⟩
  | fork hT hU =>
    cases hV with
    | fork hvT hvU =>
      exact (List.mem_append.mp hS).elim (component_shape hT hvT) (component_shape hU hvU)
termination_by structural T

private theorem TimedTree.component_labels_iff {I : Type} {ts : List Level} {a b : Level}
    {T S : TimedTree I} (hg : T.OnGrid (b :: ts)) (hv : T.Valid a) (hab : a < b)
    (hn : T.leaves.Nodup) (hS : S ∈ T.components) {i j : I} (hi : i ∈ S.leaves) :
    j ∈ S.leaves ↔ j ∈ T.leaves ∧ a < T.meet a i j := by
  classical
  cases hg with
  | edge h =>
    have hs := List.mem_singleton.mp hS
    subst S
    cases hv with
    | edge hl hv =>
      exact ⟨fun hj => ⟨hj, hab.trans_le (meet_ge hv i j)⟩, And.left⟩
  | @fork _ L U hL hU =>
    cases hv with
    | fork hvL hvU =>
      have hd := List.nodup_append'.mp hn
      rcases List.mem_append.mp hS with hs | hs
      · have hli := component_sub hs hi
        have hni : i ∉ U.leaves := fun h => hd.2.2 hli h
        rw [component_labels_iff hL hvL hab hd.1 hs hi]
        simp only [leaves, meet, hli, hni, true_and, false_and, ite_false, List.mem_append]
        by_cases hj : j ∈ L.leaves <;> simp [hj, lt_irrefl]
      · have hri := component_sub hs hi
        have hni : i ∉ L.leaves := fun h => hd.2.2 h hri
        rw [component_labels_iff hU hvU hab hd.2.1 hs hi]
        simp only [leaves, meet, hri, hni, true_and, false_and, ite_false, List.mem_append]
        by_cases hj : j ∈ U.leaves <;> simp [hj, lt_irrefl]
termination_by structural T

private theorem TimedTree.component_meet {I : Type} {a : Level} {T S : TimedTree I}
    (hn : T.leaves.Nodup) (hS : S ∈ T.components) {i j : I}
    (hi : i ∈ S.leaves) (hj : j ∈ S.leaves) : T.meet a i j = S.meet a i j := by
  classical
  induction T with
  | leaf => rw [List.mem_singleton.mp hS]
  | edge => rw [List.mem_singleton.mp hS]
  | fork T U ihT ihU =>
    have hd := List.nodup_append'.mp hn
    rcases List.mem_append.mp hS with hs | hs
    · rw [meet, ite_eq_left ⟨component_sub hs hi, component_sub hs hj⟩]
      exact ihT hd.1 hs
    · rw [meet, ite_eq_right (fun h => hd.2.2 h.1 (component_sub hs hi)),
        ite_eq_left ⟨component_sub hs hi, component_sub hs hj⟩]
      exact ihU hd.2.1 hs

private theorem TimedTree.component_leaf_nodup {I : Type} {T S : TimedTree I}
    (hn : T.leaves.Nodup) (hS : S ∈ T.components) : S.leaves.Nodup := by
  induction T with
  | leaf => rwa [List.mem_singleton.mp hS]
  | edge => rwa [List.mem_singleton.mp hS]
  | fork T U ihT ihU =>
    exact (List.mem_append.mp hS).elim (ihT hn.of_append_left) (ihU hn.of_append_right)

private theorem TimedTree.evaluate_components {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    (T : TimedTree I) (a : Level) (x : FieldValue m) (F : I → LeafReadout m r → ℝ≥0∞) :
    T.evaluate R hR g mark a x F =
      (T.components.map (fun S => S.evaluate R hR g mark a x F)).prod := by
  induction T with
  | leaf i => simp [components]
  | edge b T => simp [components]
  | fork A B ihA ihB => simp only [components, List.map_append, List.prod_append, evaluate, ← ihA, ← ihB]

private theorem TimedTree.evaluate_no_cuts {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level)
    {T : TimedTree I} (hg : T.OnGrid []) (a : Level) (x : FieldValue m)
    (F : I → LeafReadout m r → ℝ≥0∞) :
    T.evaluate R hR g mark a x F =
      (T.leaves.map (fun i => ∫⁻ σ, F i (σ, fun _ => x) ∂rowGibbs R g x)).prod := by
  cases hg with
  | leaf i => simp [evaluate, leaves]
  | fork hT hU =>
    simp only [evaluate, leaves, List.map_append, List.prod_append]
    rw [evaluate_no_cuts R hR g mark hT a x F, evaluate_no_cuts R hR g mark hU a x F]
termination_by structural T

private theorem TimedTree.evaluate_of_meets {I : Type} {m r : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (mark : Fin r → Level) (ts : List Level)
    {T U : TimedTree I} {a : Level} (hT : T.Valid a) (hU : U.Valid a)
    (hGT : T.OnGrid ts) (hGU : U.OnGrid ts) (hs : (a :: ts).Pairwise (· < ·))
    (hnT : T.leaves.Nodup) (hnU : U.leaves.Nodup)
    (hl : ∀ i, i ∈ T.leaves ↔ i ∈ U.leaves)
    (hm : ∀ i j, i ∈ T.leaves → j ∈ T.leaves → T.meet a i j = U.meet a i j)
    (x : FieldValue m) (F : I → LeafReadout m r → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    T.evaluate R hR g mark a x F = U.evaluate R hR g mark a x F := by
  classical
  induction ts generalizing a T U x F with
  | nil =>
    rw [evaluate_no_cuts R hR g mark hGT, evaluate_no_cuts R hR g mark hGU,
      ← List.prod_toFinset _ hnT, ← List.prod_toFinset _ hnU]
    congr 1
    exact Finset.ext (fun i => by simpa using hl i)
  | cons b ts ih =>
    have hab := (List.pairwise_cons.mp hs).1 b List.mem_cons_self
    have hmatch {S V : TimedTree I} (hS : S ∈ T.components) (hV : V ∈ U.components)
        {i : I} (hi : i ∈ S.leaves) (hi' : i ∈ V.leaves) (j : I) :
        j ∈ S.leaves ↔ j ∈ V.leaves := by
      rw [component_labels_iff hGT hT hab hnT hS hi, component_labels_iff hGU hU hab hnU hV hi']
      constructor
      · rintro ⟨hj, hj'⟩
        exact ⟨(hl j).mp hj, (hm i j (component_sub hS hi) hj) ▸ hj'⟩
      · rintro ⟨hj, hj'⟩
        have hj₀ := (hl j).mpr hj
        exact ⟨hj₀, (hm i j (component_sub hS hi) hj₀).symm ▸ hj'⟩
    have hforward (S : TimedTree I) (hS : S ∈ T.components) :
        ∃ V ∈ U.components, ∀ j, j ∈ S.leaves ↔ j ∈ V.leaves := by
      obtain ⟨i, hi⟩ := leaves_nonempty S
      obtain ⟨V, hV, hi'⟩ := component_of_leaf ((hl i).mp (component_sub hS hi))
      exact ⟨V, hV, hmatch hS hV hi hi'⟩
    choose matchBranch match_mem match_leaves using hforward
    rw [evaluate_components R hR g mark T, evaluate_components R hR g mark U,
      ← List.prod_toFinset _ (components_nodup hnT), ← List.prod_toFinset _ (components_nodup hnU)]
    refine Finset.prod_bij
      (fun S hS => matchBranch S (List.mem_toFinset.mp hS))
      (fun S hS => List.mem_toFinset.mpr (match_mem S (List.mem_toFinset.mp hS))) ?_ ?_ ?_
    · intro S hS V hV he
      obtain ⟨i, hi⟩ := leaves_nonempty S
      have hiv := (match_leaves V (List.mem_toFinset.mp hV) i).mpr
        (he ▸ (match_leaves S (List.mem_toFinset.mp hS) i).mp hi)
      exact component_unique hnT (List.mem_toFinset.mp hS) (List.mem_toFinset.mp hV) hi hiv
    · intro V hV
      obtain ⟨i, hi⟩ := leaves_nonempty V
      obtain ⟨S, hS, hi'⟩ := component_of_leaf
        ((hl i).mpr (component_sub (List.mem_toFinset.mp hV) hi))
      exact ⟨S, List.mem_toFinset.mpr hS, component_unique hnU (match_mem S hS)
        (List.mem_toFinset.mp hV) ((match_leaves S hS i).mp hi') hi⟩
    · intro S hS
      let V := matchBranch S (List.mem_toFinset.mp hS)
      have hs₀ := List.mem_toFinset.mp hS
      have hv₀ : V ∈ U.components := match_mem S hs₀
      have hleaves (i : I) : i ∈ S.leaves ↔ i ∈ V.leaves := match_leaves S hs₀ i
      change S.evaluate R hR g mark a x F = V.evaluate R hR g mark a x F
      obtain ⟨P, hP, hgP, hvP⟩ := component_shape hGT hT hs₀
      obtain ⟨Q, hQ, hgQ, hvQ⟩ := component_shape hGU hU hv₀
      have hnP : P.leaves.Nodup := by
        simpa only [hP, leaves] using component_leaf_nodup hnT hs₀
      have hnQ : Q.leaves.Nodup := by
        simpa only [hQ, leaves] using component_leaf_nodup hnU hv₀
      have hl' (i : I) : i ∈ P.leaves ↔ i ∈ Q.leaves := calc
        _ ↔ i ∈ S.leaves := by rw [hP]; rfl
        _ ↔ i ∈ V.leaves := hleaves i
        _ ↔ _ := by rw [hQ]; rfl
      have hm' (i j : I) (hi : i ∈ P.leaves) (hj : j ∈ P.leaves) :
          P.meet b i j = Q.meet b i j := by
        have hi' : i ∈ S.leaves := by rwa [hP]
        have hj' : j ∈ S.leaves := by rwa [hP]
        have h1 := component_meet (a := a) hnT hs₀ hi' hj'
        have h2 := component_meet (a := a) hnU hv₀ ((hleaves i).mp hi') ((hleaves j).mp hj')
        have he : S.meet a i j = V.meet a i j :=
          h1.symm.trans ((hm i j (component_sub hs₀ hi') (component_sub hs₀ hj')).trans h2)
        simpa only [hP, hQ, meet] using he
      rw [hP, hQ]
      simp only [evaluate]
      apply lintegral_congr
      intro w
      exact ih hvP hvQ hgP hgQ (List.pairwise_cons.mp hs).2 hnP hnQ hl' hm' _ _
        (fun i => (hF i).comp
          ((measurable_prependObservations mark b).comp (measurable_const.prodMk measurable_id)))

open FiniteTerminalGenealogy

private def treeReference {m : ℕ} : {j : ℕ} → (T : FiniteTerminalGenealogy j) →
    Measure (Records (VectorBrownianSample m) (Configuration m) T)
  | _, .leaf => Measure.count
  | _, .fork T U => (treeReference T).prod (treeReference U)
  | _, .advance T => (vectorBrownianMeasure m).prod (treeReference T)

private theorem finite_treeReference {m j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (treeReference (m := m) T) := by
  induction T with
  | leaf => change IsFiniteMeasure (Measure.count : Measure (Configuration m)); infer_instance
  | advance T ih =>
    letI := ih
    change IsFiniteMeasure ((vectorBrownianMeasure m).prod (treeReference T))
    infer_instance
  | fork T U ihT ihU =>
    letI := ihT
    letI := ihU
    change IsFiniteMeasure ((treeReference (m := m) T).prod (treeReference U))
    infer_instance

private def treeWeight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → Couplings m → FieldValue m →
    Records (VectorBrownianSample m) (Configuration m) T → ℝ≥0∞
  | _, .leaf, g, x, σ => gibbsWeight R (g,x,σ)
  | _, .fork T U, g, x, z => treeWeight R hR q T g x z.1 * treeWeight R hR q U g x z.2
  | _, @FiniteTerminalGenealogy.advance j T, g, x, z =>
    pathDensity R g (q (j+1)) (q j) (levelPath R hR (q (j+1)) (q j) x z.1) *
      treeWeight R hR q T g (edgeField R (q (j+1)) x z.1 (q j)) z.2

set_option maxHeartbeats 1500000 in
private theorem measurable_treeWeight {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    Measurable (fun z : (Couplings m × FieldValue m) ×
        Records (VectorBrownianSample m) (Configuration m) T =>
      treeWeight R hR q T z.1.1 z.1.2 z.2) := by
  induction T with
  | leaf =>
    let f (z : (Couplings m × FieldValue m) × Configuration m) :=
      (z.1.1,z.1.2,z.2)
    have hf : Measurable f :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    change Measurable (gibbsWeight R ∘ f)
    exact (measurable_gibbsWeight R).comp hf
  | fork T U ihT ihU =>
    let left (z : (Couplings m × FieldValue m) ×
        (Records (VectorBrownianSample m) (Configuration m) T ×
          Records (VectorBrownianSample m) (Configuration m) U)) := (z.1,z.2.1)
    let right (z : (Couplings m × FieldValue m) ×
        (Records (VectorBrownianSample m) (Configuration m) T ×
          Records (VectorBrownianSample m) (Configuration m) U)) := (z.1,z.2.2)
    have hLeft : Measurable left := measurable_fst.prodMk measurable_snd.fst
    have hRight : Measurable right := measurable_fst.prodMk measurable_snd.snd
    change Measurable (fun z =>
      treeWeight R hR q T (left z).1.1 (left z).1.2 (left z).2 *
        treeWeight R hR q U (right z).1.1 (right z).1.2 (right z).2)
    exact (ihT.comp hLeft).mul (ihU.comp hRight)
  | @advance j T ih =>
    let a := q (j+1)
    let b := q j
    let pre (p : (Couplings m × FieldValue m) × (VectorBrownianSample m ×
        Records (VectorBrownianSample m) (Configuration m) T)) := (p.1,p.2.1)
    let step (p : (Couplings m × FieldValue m) × (VectorBrownianSample m ×
        Records (VectorBrownianSample m) (Configuration m) T)) :=
      ((p.1.1,edgeField R a p.1.2 p.2.1 b),p.2.2)
    have hp : Measurable pre := measurable_fst.prodMk measurable_snd.fst
    have hs : Measurable step :=
      (measurable_fst.fst.prodMk (measurable_edgeField R hR measurable_const
        measurable_const measurable_fst.snd measurable_snd.fst)).prodMk measurable_snd.snd
    have he := measurable_edge_weight (Ω := Couplings m × FieldValue m) R hR a b
      (g := Prod.fst) (x := Prod.snd) measurable_fst measurable_snd
    change Measurable (fun z =>
      pathDensity R (pre z).1.1 a b (levelPath R hR a b (pre z).1.2 (pre z).2) *
        treeWeight R hR q T (step z).1.1 (step z).1.2 (step z).2)
    exact (he.comp hp).mul (ih.comp hs)

set_option maxHeartbeats 1700000 in
private theorem treeContinuation_density {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy j)
    (g : Couplings m) (x : FieldValue m) :
    treeContinuation R g q T x = (treeReference T).withDensity (treeWeight R hR q T g x) := by
  induction T generalizing x with
  | leaf => rfl
  | fork T U ihT ihU =>
    letI := finite_treeReference (m := m) T
    letI := finite_treeReference (m := m) U
    have hT : Measurable (treeWeight R hR q T g x) :=
      (measurable_treeWeight R hR q T).comp (measurable_prodMk_left (x := (g,x)))
    have hU : Measurable (treeWeight R hR q U g x) :=
      (measurable_treeWeight R hR q U).comp (measurable_prodMk_left (x := (g,x)))
    simp only [treeContinuation, ihT, ihU, treeWeight, treeReference]
    exact prod_withDensity hT hU
  | @advance j T ih =>
    letI := finite_treeReference (m := m) T
    let a := q (j+1)
    let b := q j
    let e (w : VectorBrownianSample m) := pathDensity R g a b (levelPath R hR a b x w)
    let d (z : VectorBrownianSample m × Records (VectorBrownianSample m) (Configuration m) T) :=
      treeWeight R hR q T g (edgeField R a x z.1 b) z.2
    have hPath : Measurable (levelPath R hR a b x) :=
      measurable_levelPath R hR a b (x := fun _ => x) (w := id) measurable_const measurable_id
    have he : Measurable e := (measurable_pathDensity R hR g a b).comp hPath
    let f (z : VectorBrownianSample m × Records (VectorBrownianSample m) (Configuration m) T) :=
      ((g,edgeField R a x z.1 b),z.2)
    have hf : Measurable f :=
      ((measurable_const (a := g)).prodMk (measurable_edgeField R hR measurable_const measurable_const
        measurable_const measurable_fst)).prodMk measurable_snd
    have hd : Measurable d := (measurable_treeWeight R hR q T).comp hf
    simp only [treeContinuation, ih, freshEdge_eq_pathDensity R hR g (hq (Nat.le_succ j)) x]
    exact (bind_weighted_map (vectorBrownianMeasure m) (treeReference T)
      (F := id) measurable_id he hd).trans Measure.map_id

private theorem measurable_treeContinuation {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy j) :
    Measurable (fun z : Couplings m × FieldValue m => treeContinuation R z.1 q T z.2) := by
  letI := finite_treeReference (m := m) T
  simp_rw [treeContinuation_density R hR q hq T]
  exact measurable_withDensity (measurable_treeWeight R hR q T)

private theorem sfinite_treeContinuation {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy j)
    (g : Couplings m) (x : FieldValue m) : SFinite (treeContinuation R g q T x) := by
  rw [treeContinuation_density R hR q hq T]
  letI := finite_treeReference (m := m) T
  infer_instance

private def fieldSize {m : ℕ} (x : FieldValue m) : ℝ := ∑ i, |x i|

private theorem fieldSize_nonneg {m : ℕ} (x : FieldValue m) : 0 ≤ fieldSize x :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (x i))

private theorem fieldSize_add_le {m : ℕ} (x y : FieldValue m) :
    fieldSize (x+y) ≤ fieldSize x + fieldSize y := by
  simp only [fieldSize, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

private theorem measurable_fieldSize {m : ℕ} : Measurable (fieldSize (m := m)) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).abs

set_option maxHeartbeats 1000000 in
private theorem potential_growth {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x, -C ≤ rowPotential R g a x ∧
      rowPotential R g a x ≤ C + fieldSize x := by
  let d := Classical.choice (inferInstance : Nonempty ℝ)
  let B := ∑ e : Edge m, |Real.sqrt (R.bondVar e) * g e + R.bondShift e|
  let V := edgeVarianceHalf R 0 1
  let n : ℝ := Fintype.card (Configuration m)
  have hn : 0 < n := by
    change 0 < (Fintype.card (Configuration m) : ℝ)
    exact_mod_cast (show 0 < Fintype.card (Configuration m) from Fintype.card_pos)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C := |d| + B + |V| + |Real.log n|
  refine ⟨C, by dsimp [C]; positivity, fun a x => ?_⟩
  let bonds (σ : Configuration m) := ∑ e : Edge m,
    (Real.sqrt (R.bondVar e) * g e + R.bondShift e) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  have hbound (σ : Configuration m) : |bonds σ| ≤ B := by
    unfold bonds B
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun e _ => by simp [abs_mul, Paper.abs_spinSign]
  let σ : Configuration m := fun i => decide (0 ≤ x i)
  have hσ (i : Fin m) : x i * Paper.spinSign (σ i) = |x i| := by
    by_cases h : 0 ≤ x i
    · simp [σ, Paper.spinSign, h, abs_of_nonneg h]
    · simp [σ, Paper.spinSign, h, abs_of_neg (lt_of_not_ge h)]
  have hlow := (rowPotential_bounds R hR g a x σ).1
  have hlo : -C ≤ rowPotential R g a x := by
    apply le_trans _ hlow
    apply le_min
    · dsimp [C, d]; linarith [neg_abs_le (Classical.choice (inferInstance : Nonempty ℝ)),
        abs_nonneg V, abs_nonneg (Real.log n)]
    · change -C ≤ (∑ i, x i * Paper.spinSign (σ i)) + bonds σ
      simp_rw [hσ]
      change -C ≤ fieldSize x + bonds σ
      have hneg := (abs_le.mp (hbound σ)).1
      dsimp [C]
      linarith [abs_nonneg d, abs_nonneg V, abs_nonneg (Real.log n), fieldSize_nonneg x]
  have hhigh (τ : Configuration m) : rowEnergy R g x τ ≤ fieldSize x + B := by
    change (∑ i, x i * Paper.spinSign (τ i)) + bonds τ ≤ _
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ((abs_le.mp (hbound τ)).2)
    simpa only [abs_mul, Paper.abs_spinSign, mul_one] using le_abs_self (x i * Paper.spinSign (τ i))
  have hZ : rowPartition R g x ≤ n * Real.exp (fieldSize x + B) := by
    simpa [n, mul_comm] using (Finset.sum_le_sum fun (τ : Configuration m) (_ : τ ∈ Finset.univ) =>
      Real.exp_le_exp.mpr (hhigh τ))
  have hlog := Real.log_le_log (rowPartition_pos R g x) hZ
  rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  refine ⟨hlo, ((rowPotential_bounds R hR g a x σ).2.trans (max_le ?_ ?_))⟩
  · dsimp [C, d]
    linarith [le_abs_self (Classical.choice (inferInstance : Nonempty ℝ)), abs_nonneg V,
      abs_nonneg (Real.log n), fieldSize_nonneg x]
  · dsimp [C]
    linarith [abs_nonneg d, le_abs_self V, le_abs_self (Real.log n)]

set_option maxHeartbeats 900000 in
private theorem pathDensity_growth {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ a x, -C ≤ rowPotential R g a x ∧ rowPotential R g a x ≤ C + fieldSize x)
    (a b : Level) (p : VectorLevelPath m) :
    pathDensity R g a b p ≤ ENNReal.ofReal (Real.exp (3*C + fieldSize (levelPathValue p b))) := by
  let U (r : Level) := rowPotential R g r (levelPathValue p r)
  have hp := potentialAlongPath_integrable R hR g p (R.μ : Measure Level)
  have hcdf (z : Level) : Paper.parisiCDF R.μ z ∈ Icc (0 : ℝ) 1 :=
    ⟨Paper.parisiCDF_nonneg _ _, Paper.parisiCDF_le_one _ _⟩
  have ha : -C ≤ Paper.parisiCDF R.μ a * U a := by
    have h : Paper.parisiCDF R.μ a * -C ≤ Paper.parisiCDF R.μ a * U a :=
      mul_le_mul_of_nonneg_left (hU a (levelPathValue p a)).1 (hcdf a).1
    nlinarith [mul_nonneg hC (sub_nonneg.mpr (hcdf a).2)]
  have hb : Paper.parisiCDF R.μ b * U b ≤ C + fieldSize (levelPathValue p b) := by
    exact (mul_le_mul_of_nonneg_left (hU b _).2 (hcdf b).1).trans
      (mul_le_of_le_one_left (add_nonneg hC (fieldSize_nonneg _)) (hcdf b).2)
  let μ := (R.μ : Measure Level).restrict (Ioc a b)
  have hmass : μ.real univ ≤ 1 := by
    change ((R.μ : Measure Level).restrict (Ioc a b) univ).toReal ≤ 1
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    simp only [ENNReal.ofReal_one, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := (R.μ : Measure Level)))
  have hi := integral_mono (integrable_const (-C) (μ := μ)) hp.integrableOn
    (fun r => (hU r _).1)
  rw [integral_const, smul_eq_mul] at hi
  have hInt : -C ≤ ∫ r in Ioc a b, U r ∂(R.μ : Measure Level) := by
    exact (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hmass)] :
      -C ≤ μ.real univ * -C).trans hi
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    change Paper.parisiCDF R.μ b * U b - Paper.parisiCDF R.μ a * U a -
      (∫ r in Ioc a b, U r ∂(R.μ : Measure Level)) ≤ _
    linarith))

set_option maxHeartbeats 850000 in
private theorem integrable_edge_abs_exp {m : ℕ} (R : CascadeRow m) (a b : Level) (K : ℝ) :
    Integrable (fun w => Real.exp (K * fieldSize (edgeField R a 0 w b)))
      (vectorBrownianMeasure m) := by
  let t (i : Fin m) := (R.clock i b - R.clock i a).toNNReal
  let f (i : Fin m) (w : Paper.BrownianSample) := Real.exp (K * |Paper.canonicalBrownian (t i) w|)
  have hi (i : Fin m) : Integrable (f i) Paper.canonicalBrownianMeasure := by
    have h : HasLaw (Paper.canonicalBrownian (t i)) (gaussianReal 0 (t i))
        Paper.canonicalBrownianMeasure :=
      Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval (t i)
    have hf : Integrable (fun y : ℝ => Real.exp (K * |y|)) (gaussianReal 0 (t i)) := by
      apply ((integrable_exp_mul_gaussianReal (μ := 0) (v := t i) K).add
        (integrable_exp_mul_gaussianReal (μ := 0) (v := t i) (-K))).mono'
        (by fun_prop)
      refine .of_forall fun y => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg (lt_of_not_ge hy), mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact h.integrable_comp hf
  rw [vectorBrownianMeasure]
  convert Integrable.fintype_prod hi using 1
  funext w
  simp [f, fieldSize, edgeField, t, Finset.mul_sum, Real.exp_sum]

private theorem measurable_weighted_image {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : Measure B) [SFinite P] {d : A × B → ℝ≥0∞}
    {f : A × B → C} (hd : Measurable d) (hf : Measurable f) :
    Measurable (fun a => (P.withDensity (fun b => d (a,b))).map (fun b => f (a,b))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he (a : A) : ((P.withDensity (fun b => d (a,b))).map (fun b => f (a,b))) s =
      ∫⁻ b, (f ⁻¹' s).indicator d (a,b) ∂P := by
    have hm : Measurable (fun b : B => f (a,b)) := hf.comp measurable_prodMk_left
    rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), ← lintegral_indicator (hm hs)]
    rfl
  simp_rw [he]
  exact (hd.indicator (hf hs)).lintegral_prod_right'

set_option maxHeartbeats 1700000 in
private theorem treeContinuation_finite {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy j) (g : Couplings m)
    (x : FieldValue m) : IsFiniteMeasure (treeContinuation R g q T x) := by
  obtain ⟨C, hC, hU⟩ := potential_growth R hR g
  suffices ∃ A : ℝ≥0∞, A < ⊤ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      treeContinuation R g q T x univ ≤ A * ENNReal.ofReal (Real.exp (K * fieldSize x)) by
    obtain ⟨A, hA, K, _, h⟩ := this
    exact ⟨(h x).trans_lt (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top)⟩
  clear x
  induction T with
  | leaf =>
    refine ⟨(Measure.count : Measure (Configuration m)) univ, measure_lt_top _ _, 0, le_rfl, ?_⟩
    intro x
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    rw [treeContinuation, rowGibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun σ => (ENNReal.ofReal_le_ofReal ((div_le_one
      (rowPartition_pos R g x)).mpr (Finset.single_le_sum (fun τ _ => (Real.exp_pos _).le)
        (Finset.mem_univ σ)))).trans_eq ENNReal.ofReal_one).trans_eq (by simp)
  | fork T V ihT ihV =>
    obtain ⟨A, hA, K, hK, hT⟩ := ihT
    obtain ⟨B, hB, L, hL, hV⟩ := ihV
    refine ⟨A*B, ENNReal.mul_lt_top hA hB, K+L, add_nonneg hK hL, fun x => ?_⟩
    letI := sfinite_treeContinuation R hR q hq V g x
    rw [treeContinuation, ← univ_prod_univ, Measure.prod_prod]
    calc
      _ ≤ (A * ENNReal.ofReal (Real.exp (K * fieldSize x))) *
          (B * ENNReal.ofReal (Real.exp (L * fieldSize x))) := mul_le_mul' (hT x) (hV x)
      _ = _ := by rw [add_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ac_rfl
  | @advance j T ih =>
    obtain ⟨A, hA, K, hK, hT⟩ := ih
    let a := q (j+1)
    let b := q j
    let P := vectorBrownianMeasure m
    let W (w : VectorBrownianSample m) := fieldSize (edgeField R a 0 w b)
    let B := ∫⁻ w, ENNReal.ofReal (Real.exp ((K+1) * W w)) ∂P
    have hB : B < ⊤ := by
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).mp
        (integrable_edge_abs_exp R a b (K+1)).hasFiniteIntegral
    refine ⟨A * ENNReal.ofReal (Real.exp (3*C)) * B,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) hB,
      K+1, by positivity, fun x => ?_⟩
    let Y (w : VectorBrownianSample m) := edgeField R a x w b
    let f (w : VectorBrownianSample m) := pathDensity R g a b (levelPath R hR a b x w)
    have hY : Measurable Y := measurable_edgeField R hR measurable_const measurable_const
      measurable_const measurable_id
    have hf : Measurable f := (measurable_pathDensity R hR g a b).comp
      (measurable_levelPath R hR a b measurable_const measurable_id)
    have hμ : Measurable (fun w => treeContinuation R g q T (Y w)) :=
      (measurable_treeContinuation R hR q hq T).comp (measurable_const.prodMk hY)
    have hKern : Measurable (fun w : VectorBrownianSample m =>
        (treeContinuation R g q T (Y w)).map (fun z => (w,z))) := by
      letI := finite_treeReference (m := m) T
      simp_rw [treeContinuation_density R hR q hq T]
      exact measurable_weighted_image (treeReference T)
        ((measurable_treeWeight R hR q T).comp
          ((measurable_const.prodMk (hY.comp measurable_fst)).prodMk measurable_snd))
        measurable_id
    change ((freshEdge R g a b x).bind (fun w =>
      (treeContinuation R g q T (Y w)).map (fun z => (w,z)))) univ ≤ _
    rw [Measure.bind_apply MeasurableSet.univ hKern.aemeasurable]
    simp_rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
    have hmassMeas : Measurable (fun w => treeContinuation R g q T (Y w) univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp hμ
    have hab : a ≤ b := hq (Nat.le_succ j)
    rw [freshEdge_eq_pathDensity R hR g hab, lintegral_withDensity_eq_lintegral_mul _ hf hmassMeas]
    have hW : Measurable W := measurable_fieldSize.comp (measurable_edgeField R hR
      measurable_const measurable_const measurable_const measurable_id)
    let D := A * ENNReal.ofReal (Real.exp (3*C)) * ENNReal.ofReal (Real.exp ((K+1) * fieldSize x))
    calc
      _ ≤ ∫⁻ w, D * ENNReal.ofReal (Real.exp ((K+1) * W w)) ∂P := by
        apply lintegral_mono
        intro w
        have he := pathDensity_growth R hR g hC hU a b (levelPath R hR a b x w)
        rw [levelPath_on_segment R hR hab le_rfl] at he
        change f w ≤ ENNReal.ofReal (Real.exp (3*C + fieldSize (Y w))) at he
        have hYeq : Y w = x + edgeField R a 0 w b := by
          funext i
          simp [Y, edgeField, Pi.add_apply]
        have hs : fieldSize (Y w) ≤ fieldSize x + W w :=
          hYeq ▸ fieldSize_add_le x (edgeField R a 0 w b)
        refine (mul_le_mul' he (hT (Y w))).trans ?_
        have h1 : 3*C + fieldSize (Y w) + K * fieldSize (Y w) ≤
            3*C + (K+1) * fieldSize x + (K+1) * W w := by
          nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ K+1 by positivity)]
        calc
          _ = A * ENNReal.ofReal (Real.exp (3*C + fieldSize (Y w) + K * fieldSize (Y w))) := by
            rw [Real.exp_add (3*C + fieldSize (Y w)), ENNReal.ofReal_mul (Real.exp_pos _).le]
            ac_rfl
          _ ≤ A * ENNReal.ofReal (Real.exp (3*C + (K+1)*fieldSize x + (K+1)*W w)) := by
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h1))
          _ = _ := by
            rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
              Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
            dsimp only [D]
            ac_rfl
      _ = D * B := by
        have h : Measurable (fun w => ENNReal.ofReal (Real.exp ((K+1) * W w))) :=
          (Real.measurable_exp.comp (hW.const_mul _)).ennreal_ofReal
        exact lintegral_const_mul D h
      _ = _ := by dsimp only [D]; ac_rfl

private def nativeReadout {m r j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (mark : Fin r → Level) (i : SpinAddress T)
    (x : FieldValue m) (z : Records (VectorBrownianSample m) (Configuration m) T) :
    LeafReadout m r := (spinAt i z, fun t => fieldAlong R q T i x z (mark t))

private theorem nativeReadout_advance {m r j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (mark : Fin r → Level) (i : SpinAddress T)
    (x : FieldValue m) (z : Records (VectorBrownianSample m) (Configuration m) (.advance T)) :
    nativeReadout R q (.advance T) mark i x z =
      prependObservations mark (q j) (levelPath R hR (q (j+1)) (q j) x z.1)
        (nativeReadout R q T mark i (edgeField R (q (j+1)) x z.1 (q j)) z.2) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext t
  simp only [nativeReadout, fieldAlong, prependObservations] <;> rfl

set_option maxHeartbeats 1400000 in
private theorem measurable_nativeReadout {m r j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (mark : Fin r → Level) (i : SpinAddress T) :
    Measurable (fun p : FieldValue m × Records (VectorBrownianSample m) (Configuration m) T =>
      nativeReadout R q T mark i p.1 p.2) := by
  induction T with
  | leaf => exact measurable_snd.prodMk (Measurable.of_eval fun _ => measurable_fst)
  | fork T U ihT ihU =>
    cases i with
    | inl i => exact (ihT i).comp (measurable_fst.prodMk measurable_snd.fst)
    | inr i => exact (ihU i).comp (measurable_fst.prodMk measurable_snd.snd)
  | @advance j T ih =>
    simp_rw [nativeReadout_advance R hR q T]
    exact (measurable_prependObservations mark (q j)).comp
      ((measurable_levelPath R hR (q (j+1)) (q j) measurable_fst measurable_snd.fst).prodMk
        ((ih i).comp ((measurable_edgeField R hR measurable_const measurable_const
          measurable_fst measurable_snd.fst).prodMk measurable_snd.snd)))

private def leafProduct {j : ℕ} (T : FiniteTerminalGenealogy j)
    (f : SpinAddress T → ℝ≥0∞) : ℝ≥0∞ :=
  match T with
  | .leaf => f ()
  | .advance U => leafProduct U f
  | .fork U V => leafProduct U (f ∘ Sum.inl) * leafProduct V (f ∘ Sum.inr)

private theorem measurable_leafProduct {j : ℕ} (T : FiniteTerminalGenealogy j)
    {Ω : Type*} [MeasurableSpace Ω] {f : SpinAddress T → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : Measurable (fun z => leafProduct T (fun i => f i z)) := by
  induction T with
  | leaf => exact hf ()
  | advance T ih => exact ih hf
  | fork T U ihT ihU => exact (ihT (fun i => hf (.inl i))).mul (ihU (fun i => hf (.inr i)))

open scoped Classical

private theorem leafProduct_indicator {j : ℕ} (T : FiniteTerminalGenealogy j)
    (P : SpinAddress T → Prop) :
    leafProduct T (fun i => if P i then 1 else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  induction T with
  | leaf =>
    have h : (∀ i : SpinAddress FiniteTerminalGenealogy.leaf, P i) ↔ P () :=
      ⟨fun hp => hp (), fun hp i => by cases i; exact hp⟩
    simp only [leafProduct, h]
  | advance T ih => exact ih P
  | fork T U ihT ihU =>
    simp only [leafProduct, Function.comp_def, ihT (fun i => P (.inl i)),
      ihU (fun i => P (.inr i)), Sum.forall]
    split <;> split <;> simp_all

set_option maxHeartbeats 2200000 in
private theorem native_evaluate {I : Type} {m r j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy j)
    (f : SpinAddress T → I) (mark : Fin r → Level) (x : FieldValue m)
    (F : I → LeafReadout m r → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ z, leafProduct T (fun i => F (f i) (nativeReadout R q T mark i x z))
        ∂treeContinuation R g q T x) =
      (TimedTree.fromNative q T f).evaluate R hR g mark (q j) x F := by
  induction T generalizing x F with
  | leaf => rfl
  | fork T U ihT ihU =>
    letI := sfinite_treeContinuation R hR q hq U g x
    have hm (j : ℕ) (V : FiniteTerminalGenealogy j) (f' : SpinAddress V → I) :
        Measurable (fun z => leafProduct V (fun i => F (f' i) (nativeReadout R q V mark i x z))) :=
      measurable_leafProduct V (fun i => (hF (f' i)).comp
        ((measurable_nativeReadout R hR q V mark i).comp measurable_prodMk_left))
    simp only [treeContinuation, leafProduct, TimedTree.fromNative, TimedTree.evaluate]
    exact (lintegral_prod_mul (hm _ T (f ∘ Sum.inl)).aemeasurable
      (hm _ U (f ∘ Sum.inr)).aemeasurable).trans
        (congrArg₂ (· * ·) (ihT (f ∘ Sum.inl) x F hF) (ihU (f ∘ Sum.inr) x F hF))
  | @advance j T ih =>
    let a := q (j+1)
    let b := q j
    let Y (w : VectorBrownianSample m) := edgeField R a x w b
    let K (w : VectorBrownianSample m) := (treeContinuation R g q T (Y w)).map (fun z => (w,z))
    let G (z : Records (VectorBrownianSample m) (Configuration m) (.advance T)) :=
      leafProduct (.advance T) (fun i => F (f i) (nativeReadout R q (.advance T) mark i x z))
    letI := finite_treeReference (m := m) T
    have hY : Measurable Y := measurable_edgeField R hR measurable_const measurable_const
      measurable_const measurable_id
    have hK : Measurable K := by
      simp_rw [K, treeContinuation_density R hR q hq T]
      exact measurable_weighted_image (treeReference T)
        ((measurable_treeWeight R hR q T).comp
          ((measurable_const.prodMk (hY.comp measurable_fst)).prodMk measurable_snd))
        measurable_id
    have hG : Measurable G := measurable_leafProduct _ (fun i => (hF (f i)).comp
      ((measurable_nativeReadout R hR q (.advance T) mark i).comp measurable_prodMk_left))
    change (∫⁻ z, G z ∂(freshEdge R g a b x).bind K) = _
    rw [Measure.lintegral_bind hK.aemeasurable hG.aemeasurable]
    simp only [TimedTree.fromNative, TimedTree.evaluate]
    apply lintegral_congr
    intro w
    have h : Measurable (fun z : Records (VectorBrownianSample m) (Configuration m) T => (w,z)) :=
      measurable_prodMk_left
    rw [show K w = (treeContinuation R g q T (Y w)).map (fun z => (w,z)) from rfl,
      lintegral_map hG h]
    simp only [G, leafProduct, nativeReadout_advance R hR]
    let p := levelPath R hR a b x w
    exact ih f (Y w) (fun i z => F i (prependObservations mark b p z))
      (fun i => (hF i).comp ((measurable_prependObservations mark b).comp
        ((measurable_const (a := p)).prodMk measurable_id)))

private def labeledReadout {m r k : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (mark : Fin r → Level)
    (z : Records (VectorBrownianSample m) (Configuration m) G.tree) (i : Fin k) :
    LeafReadout m r :=
  nativeReadout R G.level G.tree mark (G.labels i) 0 z

private theorem measurable_labeledReadout {m r k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (mark : Fin r → Level) : Measurable (labeledReadout R G mark) :=
  Measurable.of_eval fun i =>
    (measurable_nativeReadout R hR G.level G.tree mark (G.labels i)).comp measurable_prodMk_left

set_option maxHeartbeats 1400000 in
private theorem labeledReadout_rectangle {m r k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (G : OriginalTree k) (mark : Fin r → Level)
    (s : Fin k → Set (LeafReadout m r)) (hs : ∀ i, MeasurableSet (s i)) :
    ((treeContinuation R g G.level G.tree 0).map (labeledReadout R G mark)) (Set.pi univ s) =
      (TimedTree.fromNative G.level G.tree G.labels.symm).evaluate R hR g mark 0 0
        (fun i => (s i).indicator 1) := by
  classical
  have hm := measurable_labeledReadout R hR G mark
  have hs' := MeasurableSet.pi (Set.to_countable univ) (fun i _ => hs i)
  rw [Measure.map_apply hm hs', ← lintegral_indicator_one (hm hs')]
  let F : Fin k → LeafReadout m r → ℝ≥0∞ := fun i => (s i).indicator 1
  have hF (i : Fin k) : Measurable (F i) := measurable_const.indicator (hs i)
  have hn := native_evaluate R hR g G.level G.schedule.1 G.tree G.labels.symm mark
    (0 : FieldValue m) F hF
  rw [G.schedule.2.2] at hn
  rw [← hn]
  apply lintegral_congr
  intro z
  simp only [F, Set.indicator_apply, Pi.one_apply, leafProduct_indicator]
  have he :
      z ∈ labeledReadout R G mark ⁻¹' Set.pi univ s ↔
        ∀ i : SpinAddress G.tree, nativeReadout R G.level G.tree mark i 0 z ∈ s (G.labels.symm i) := by
    change (∀ i ∈ (univ : Set (Fin k)), labeledReadout R G mark z i ∈ s i) ↔ _
    constructor
    · intro h i
      simpa only [labeledReadout, Equiv.apply_symm_apply] using h (G.labels.symm i) (mem_univ _)
    · intro h i _
      simpa only [labeledReadout, Equiv.symm_apply_apply] using h (G.labels i)
  simp [he]

set_option maxHeartbeats 1400000 in
private theorem labeledReadout_eq {m r k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (G H : OriginalTree k) (mark : Fin r → Level)
    (hmeet : ∀ i j : Fin k, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel H.level (H.labels i) (H.labels j)) :
    (treeContinuation R g G.level G.tree 0).map (labeledReadout R G mark) =
      (treeContinuation R g H.level H.tree 0).map (labeledReadout R H mark) := by
  classical
  let μ := (treeContinuation R g G.level G.tree 0).map (labeledReadout R G mark)
  let ν := (treeContinuation R g H.level H.tree 0).map (labeledReadout R H mark)
  letI := treeContinuation_finite R hR G.level G.schedule.1 G.tree g (0 : FieldValue m)
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((treeContinuation R g G.level G.tree 0).map (labeledReadout R G mark)))
  let C := Set.pi univ '' Set.pi univ (fun i : Fin k => {s : Set (LeafReadout m r) | MeasurableSet s})
  change μ = ν
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) generateFrom_pi.symm
    isPiSystem_pi ?_ ?_ ?_ ?_
  · ext z; simp
  · intro n
    refine ⟨fun _ => univ, ?_, Set.pi_univ _⟩
    intro i _
    change MeasurableSet (univ : Set (LeafReadout m r))
    exact MeasurableSet.univ
  · intro i
    exact (measure_lt_top μ univ).ne
  rintro _ ⟨s, hs, rfl⟩
  change μ (Set.pi univ s) = ν (Set.pi univ s)
  have hm (i : Fin k) : MeasurableSet (s i) := hs i (mem_univ _)
  unfold μ ν
  rw [labeledReadout_rectangle R hR g G mark s hm, labeledReadout_rectangle R hR g H mark s hm]
  let T := TimedTree.fromNative G.level G.tree G.labels.symm
  let U := TimedTree.fromNative H.level H.tree H.labels.symm
  let ts := (T.edgeEnds ++ U.edgeEnds).toFinset.sort
  have hs₀ : ts.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hT : T.Valid 0 := G.schedule.2.2 ▸
    TimedTree.valid_fromNative G.level G.schedule.1 G.schedule.2.1 G.tree G.labels.symm
  have hU : U.Valid 0 := H.schedule.2.2 ▸
    TimedTree.valid_fromNative H.level H.schedule.1 H.schedule.2.1 H.tree H.labels.symm
  have hcT (b : Level) (hb : b ∈ T.edgeEnds) : b ∈ ts := by
    simp [ts, hb]
  have hcU (b : Level) (hb : b ∈ U.edgeEnds) : b ∈ ts := by
    simp [ts, hb]
  let F : Fin k → LeafReadout m r → ℝ≥0∞ := fun i => (s i).indicator 1
  have hF (i : Fin k) : Measurable (F i) := measurable_const.indicator (hm i)
  change T.evaluate R hR g mark 0 0 F = U.evaluate R hR g mark 0 0 F
  rw [← TimedTree.evaluate_refineGrid R hR g mark ts hs₀ hT hcT _ _ hF,
    ← TimedTree.evaluate_refineGrid R hR g mark ts hs₀ hU hcU _ _ hF]
  refine TimedTree.evaluate_of_meets R hR g mark _
    (TimedTree.valid_refineGrid ts hs₀ hT hcT) (TimedTree.valid_refineGrid ts hs₀ hU hcU)
    (TimedTree.onGrid_refineGrid ts hs₀ hT) (TimedTree.onGrid_refineGrid ts hs₀ hU) ?_ ?_ ?_ ?_ ?_
    _ _ hF
  · exact List.pairwise_cons.mpr ⟨fun b h => by simpa using (List.mem_filter.mp h).2, hs₀.filter _⟩
  · rw [TimedTree.leaves_refineGrid]
    exact TimedTree.nodup_fromNative _ _ _ G.labels.symm.injective
  · rw [TimedTree.leaves_refineGrid]
    exact TimedTree.nodup_fromNative _ _ _ H.labels.symm.injective
  · intro i
    simp only [TimedTree.leaves_refineGrid, T, U, TimedTree.mem_leaves_fromNative]
    exact ⟨fun _ => ⟨H.labels i, H.labels.symm_apply_apply i⟩, fun _ => ⟨G.labels i, G.labels.symm_apply_apply i⟩⟩
  · intro i j _ _
    rw [TimedTree.meet_refineGrid ts hs₀ hT hcT, TimedTree.meet_refineGrid ts hs₀ hU hcU]
    have ha := TimedTree.meet_fromNative G.level G.schedule.2.1 G.tree G.labels.symm
      G.labels.symm.injective (G.labels i) (G.labels j)
    have hb := TimedTree.meet_fromNative H.level H.schedule.2.1 H.tree H.labels.symm
      H.labels.symm.injective (H.labels i) (H.labels j)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, G.schedule.2.2] at ha
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, H.schedule.2.2] at hb
    exact ha.trans ((hmeet i j).trans hb.symm)

private def projectObserved {m r k : ℕ} (path : Fin r → Fin k) (g : Couplings m)
    (z : Fin k → LeafReadout m r) : ObservedTreeSample m k r :=
  (g, (fun i => (z i).1), fun t => (z (path t)).2 t)

private theorem measurable_projectObserved {m r k : ℕ} (path : Fin r → Fin k) :
    Measurable (fun p : Couplings m × (Fin k → LeafReadout m r) => projectObserved path p.1 p.2) := by
  have hEval (i : Fin k) : Measurable (fun p : Couplings m × (Fin k → LeafReadout m r) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact measurable_fst.prodMk ((Measurable.of_eval fun i => (hEval i).fst).prodMk
    (Measurable.of_eval fun t => (measurable_pi_apply t).comp (hEval (path t)).snd))

set_option maxHeartbeats 1400000 in
private theorem observedTreeLaw_eq_of_meets {m r k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G H : OriginalTree k) (path : Fin r → Fin k) (mark : Fin r → Level)
    (hmeet : ∀ i j : Fin k, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel H.level (H.labels i) (H.labels j)) :
    observedTreeLaw R G path mark = observedTreeLaw R H path mark := by
  have hcalc (X : OriginalTree k) (s : Set (ObservedTreeSample m k r)) (hs : MeasurableSet s) :
      observedTreeLaw R X path mark s =
        ∫⁻ g, ((treeContinuation R g X.level X.tree 0).map (labeledReadout R X mark))
          ((projectObserved path g) ⁻¹' s) ∂rowRoot R := by
    let K (g : Couplings m) := (treeContinuation R g X.level X.tree 0).map (fun w => (g,w))
    let f (p : Couplings m × Records (VectorBrownianSample m) (Configuration m) X.tree) :=
      projectObserved path p.1 (labeledReadout R X mark p.2)
    have hf : Measurable f := (measurable_projectObserved path).comp
      (measurable_fst.prodMk ((measurable_labeledReadout R hR X mark).comp measurable_snd))
    have hK : Measurable K := by
      letI := finite_treeReference (m := m) X.tree
      simp_rw [K, treeContinuation_density R hR X.level X.schedule.1 X.tree]
      exact measurable_weighted_image (treeReference X.tree)
        ((measurable_treeWeight R hR X.level X.tree).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
        measurable_id
    change ((rowRoot R).bind K).map f s = _
    rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hK.aemeasurable]
    apply lintegral_congr
    intro g
    have hproj : Measurable (projectObserved (m := m) path g) :=
      (measurable_projectObserved path).comp measurable_prodMk_left
    rw [show K g = (treeContinuation R g X.level X.tree 0).map (fun w => (g,w)) from rfl,
      Measure.map_apply measurable_prodMk_left (hf hs),
      Measure.map_apply (measurable_labeledReadout R hR X mark) (hproj hs)] <;> rfl
  ext1 s hs
  rw [hcalc G s hs, hcalc H s hs]
  apply lintegral_congr
  intro g
  rw [labeledReadout_eq R hR g G H mark hmeet]

private theorem kept_meets {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (keep : KeepsHistory H J) (i j : Fin k) :
    meetLevel H.original.level (H.original.labels i) (H.original.labels j) =
      meetLevel J.original.level (J.original.labels (keep.spin i)) (J.original.labels (keep.spin j)) := by
  have hlegal (i : Fin k) : legalAddress H.skeleton (H.skeleton.terminal i, 1) :=
    Or.inl (H.skeleton.ends i).symm
  have hpoint (i : Fin k) :
      keep.point (H.skeleton.terminal i, 1) = (J.skeleton.terminal (keep.spin i), 1) := by
    have h : (H.skeleton.terminal i, (1 : Level)) =
        (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) :=
      congrArg (Prod.mk _) (H.skeleton.ends i).symm
    rw [h, keep.keep_vertex, keep.terminals, J.skeleton.ends]
  rw [contraction_meets H.contraction, contraction_meets J.contraction]
  have h := keep.ancestry _ _ (hlegal i) (hlegal j)
  rw [hpoint i, hpoint j] at h
  exact h.symm

set_option maxHeartbeats 1000000 in
public theorem subdivideObservedPath_of_deps : SubdivideObservedPathStatement := by
  intro m k l r R hR H J keep hsurj path mark
  let e := Equiv.ofBijective keep.spin ⟨keep.spin_injective, hsurj⟩
  let G : OriginalTree k := { J.original with labels := e.trans J.original.labels }
  have hob :
      Measurable (fun z : Couplings m × Records (VectorBrownianSample m) (Configuration m) J.original.tree =>
        projectObserved (keep.spin ∘ path) z.1 (labeledReadout R J.original mark z.2)) :=
    (measurable_projectObserved _).comp
      (measurable_fst.prodMk ((measurable_labeledReadout R hR J.original mark).comp measurable_snd))
  have hp : Measurable (fun z : ObservedTreeSample m l r =>
      (z.1, z.2.1 ∘ keep.spin, z.2.2)) :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_pi_apply (keep.spin i)).comp measurable_snd.fst).prodMk measurable_snd.snd)
  change ((rawLaw R J.original.level J.original.tree).map
    (fun z => projectObserved (keep.spin ∘ path) z.1 (labeledReadout R J.original mark z.2))).map
      (fun z : ObservedTreeSample m l r => (z.1,z.2.1 ∘ keep.spin,z.2.2)) =
      observedTreeLaw R H.original path mark
  rw [Measure.map_map hp hob]
  change observedTreeLaw R G path mark = observedTreeLaw R H.original path mark
  exact observedTreeLaw_eq_of_meets R hR G H.original path mark (fun i j => (kept_meets keep i j).symm)

end SKUpper
