module
public import SX.Short.Statements.ShiftGroups
import HeatCubicTrialFamily
import HeatCubicSlotSum
import KChoiceFrameMeas
import SitesNative

namespace SKSharp.Short.Proofs
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.MarkedNames
open SKUpper QuantitativePaper QuantitativeFollowup

private abbrev Tr (h : ℕ) := CompactTree (Name (JointName h))

private def sideChild {h : ℕ} (slot : Fin h) (side : Bool) (U : Tr h) (i : Fin h) (b : Bool) : Tr h :=
  if i = slot ∧ b = side then U else CompactTree.twig (Sum.inl (some i, b))

private def comb {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (ks : List (Fin h)) (U L V : Tr h) : Tr h :=
  ks.foldr (fun i T => CompactTree.fork (v i) (.cons (sideChild slot side U i false)
    (.cons (sideChild slot side U i true) (.cons T .nil)))) (.fork P0 (.cons L (.cons V .nil)))

private theorem comb_nil {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (U L V : Tr h) : comb v slot side P0 [] U L V = .fork P0 (.cons L (.cons V .nil)) := rfl

private theorem comb_cons {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (i : Fin h) (ks : List (Fin h)) (U L V : Tr h) : comb v slot side P0 (i :: ks) U L V =
      .fork (v i) (.cons (sideChild slot side U i false) (.cons (sideChild slot side U i true)
        (.cons (comb v slot side P0 ks U L V) .nil))) := rfl

private theorem comb_indep {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (ks : List (Fin h)) (hs : slot ∉ ks) (U U' L V : Tr h) :
    comb v slot side P0 ks U L V = comb v slot side P0 ks U' L V := by
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    have hi : i ≠ slot := fun e => hs (e ▸ List.mem_cons_self ..)
    have hks : slot ∉ ks := fun e => hs (List.mem_cons_of_mem _ e)
    simp only [comb_cons, sideChild, hi, false_and, ite_false, ih hks]

private theorem comb_injective {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h)
    (side : Bool) (P0 : ClockLevel) (ks : List (Fin h)) {U L V U' L' V' : Tr h}
    (he : comb v slot side P0 ks U L V = comb v slot side P0 ks U' L' V') :
    (slot ∈ ks → U = U') ∧ L = L' ∧ V = V' := by
  induction ks with
  | nil =>
    simp only [comb_nil, CompactTree.fork.injEq, CompactForest.cons.injEq, and_true, true_and] at he
    exact ⟨fun hs => (List.not_mem_nil hs).elim, he⟩
  | cons i ks ih =>
    simp only [comb_cons, CompactTree.fork.injEq, CompactForest.cons.injEq, and_true] at he
    obtain ⟨-, hfalse, htrue, htail⟩ := he
    obtain ⟨hU, hLV⟩ := ih htail
    refine ⟨fun hs => ?_, hLV⟩
    rcases List.mem_cons.mp hs with rfl | hk
    · cases side
      · simpa [sideChild] using hfalse
      · simpa [sideChild] using htrue
    · exact hU hk

private def CombShape {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (ks : List (Fin h)) (T : Tr h) : Prop :=
  ∃ U L V, T = comb v slot side P0 ks U L V ∧
    (slot ∈ ks → (Sum.inl (some slot, side) : Name (JointName h)) ∈ U.labels) ∧
    (Sum.inl (none, false) : Name (JointName h)) ∈ L.labels ∧
    (Sum.inl (none, true) : Name (JointName h)) ∈ V.labels

private theorem result_ne_twig {h : ℕ} {x y : Name (JointName h)} (hxy : y ≠ x) {u a : ClockLevel}
    {T : Tr h} {s : Step (Tr h)} (hs : s ∈ steps x u a T) : s.result ≠ CompactTree.twig y := by
  intro he
  have hl := step_names x u a T hs
  rw [he] at hl
  have hx : x ∈ (CompactTree.twig y).labels := by rw [hl]; exact Multiset.mem_cons_self _ _
  simp [CompactTree.twig, CompactTree.labels] at hx
  exact hxy hx.symm

private theorem sum_map_congr {α : Type} {l : List α} {f g : α → ℝ}
    (hf : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left hf)

private theorem sum_map_zero {α : Type} (l : List α) (f : α → ℝ) (hf : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  rw [List.map_congr_left hf]
  simp

private theorem twig_labels {h : ℕ} (y : Name (JointName h)) :
    (CompactTree.twig y).labels = y ::ₘ 0 := rfl

private theorem sum_descents {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (x : Name (JointName h)) (hx : ∀ o, x ≠ Sum.inl o) (u : ClockLevel) :
    ∀ (ks : List (Fin h)), ks.Nodup → ∀ (q : ClockLevel) (U L V : Tr h) (Ψ : Step (Tr h) → ℝ),
    (∀ s, ¬ CombShape v slot side P0 ks s.result → Ψ s = 0) →
    ((steps x u q (comb v slot side P0 ks U L V)).map Ψ).sum =
      (if slot ∈ ks then ((steps x u (v slot) U).map
        (fun s => Ψ (s.map (fun U' => comb v slot side P0 ks U' L V)))).sum else 0) +
      ((steps x u P0 L).map (fun s => Ψ (s.map (fun L' => comb v slot side P0 ks U L' V)))).sum +
      ((steps x u P0 V).map (fun s => Ψ (s.map (fun V' => comb v slot side P0 ks U L V')))).sum := by
  intro ks
  induction ks with
  | nil =>
    intro _ q U L V Ψ hΨ
    have hj : Ψ ⟨.join P0 (CompactForest.cons L (.cons V .nil)).length,
        .fork P0 (.cons (CompactTree.twig x) (.cons L (.cons V .nil)))⟩ = 0 := by
      apply hΨ
      rintro ⟨U', L', V', he, -⟩
      simp [comb_nil] at he
    have hb : Ψ ⟨.birth u q (some P0), CompactTree.branchAt u x (.fork P0 (.cons L (.cons V .nil)))⟩ = 0 := by
      apply hΨ
      rintro ⟨U', L', V', he, -, -, hV⟩
      simp only [comb_nil, CompactTree.branchAt, CompactTree.fork.injEq, CompactForest.cons.injEq,
        and_true] at he
      rw [← he.2.2, twig_labels] at hV
      exact hx _ (Multiset.mem_singleton.mp hV).symm
    simp only [comb_nil, steps, forestSteps, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.not_mem_nil, ite_false,
      hj, hb, add_zero, zero_add]
    rfl
  | cons i ks ih =>
    intro hnd q U L V Ψ hΨ
    have hi_ks : i ∉ ks := (List.nodup_cons.mp hnd).1
    let Ψ' : Step (Tr h) → ℝ := fun s => Ψ (s.map (fun R => CompactTree.fork (v i)
      (.cons (sideChild slot side U i false) (.cons (sideChild slot side U i true) (.cons R .nil)))))
    have hΨ' : ∀ s, ¬ CombShape v slot side P0 ks s.result → Ψ' s = 0 := by
      intro s hs
      apply hΨ
      rintro ⟨U', L', V', he, h1, h2, h3⟩
      apply hs
      simp only [Step.map, comb_cons, CompactTree.fork.injEq, CompactForest.cons.injEq, and_true] at he
      exact ⟨U', L', V', he.2.2.2, fun hk => h1 (List.mem_cons_of_mem _ hk), h2, h3⟩
    have IH := ih (List.nodup_cons.mp hnd).2 (v i) U L V Ψ' hΨ'
    have hj : Ψ ⟨.join (v i) (CompactForest.cons (sideChild slot side U i false) (.cons (sideChild slot side U i true)
        (.cons (comb v slot side P0 ks U L V) .nil))).length,
        .fork (v i) (.cons (CompactTree.twig x) (.cons (sideChild slot side U i false) (.cons (sideChild slot side U i true)
        (.cons (comb v slot side P0 ks U L V) .nil))))⟩ = 0 := by
      apply hΨ
      rintro ⟨U', L', V', he, -⟩
      simp [comb_cons] at he
    have hb : Ψ ⟨.birth u q (some (v i)), CompactTree.branchAt u x (.fork (v i)
        (.cons (sideChild slot side U i false) (.cons (sideChild slot side U i true)
        (.cons (comb v slot side P0 ks U L V) .nil))))⟩ = 0 := by
      apply hΨ
      rintro ⟨U', L', V', he, -⟩
      simp [comb_cons, CompactTree.branchAt] at he

    let cf := sideChild slot side U i false
    let ct := sideChild slot side U i true
    let rest := comb v slot side P0 ks U L V
    let Fa : Step (Tr h) → ℝ := fun s => Ψ (s.map (fun W => CompactTree.fork (v i)
      (.cons W (.cons ct (.cons rest .nil)))))
    let Fb : Step (Tr h) → ℝ := fun s => Ψ (s.map (fun W => CompactTree.fork (v i)
      (.cons cf (.cons W (.cons rest .nil)))))
    have hsplit : ((steps x u q (comb v slot side P0 (i :: ks) U L V)).map Ψ).sum =
        ((steps x u (v i) cf).map Fa).sum + (((steps x u (v i) ct).map Fb).sum +
          ((steps x u (v i) rest).map Ψ').sum) := by
      simp only [comb_cons, steps, forestSteps, List.map_append, List.map_map, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hj, hb, add_zero]
      rfl
    have hFa : ¬ (i = slot ∧ false = side) → ((steps x u (v i) cf).map Fa).sum = 0 := by
      intro hb'
      refine sum_map_zero _ _ (fun s hs => hΨ _ ?_)
      rintro ⟨U', L', V', he, -⟩
      have hc : sideChild slot side U' i false = CompactTree.twig (Sum.inl (some i, false)) := by
        rw [sideChild, ite_eq_right_iff]; exact fun hc => absurd hc hb'
      have hc0 : cf = CompactTree.twig (Sum.inl (some i, false)) := by
        simp only [cf]; rw [sideChild, ite_eq_right_iff]; exact fun hc => absurd hc hb'
      rw [hc0] at hs
      simp only [Step.map, comb_cons, CompactTree.fork.injEq, CompactForest.cons.injEq, and_true] at he
      rw [hc] at he
      exact result_ne_twig (fun e => hx _ e.symm) hs he.2.1
    have hFb : ¬ (i = slot ∧ true = side) → ((steps x u (v i) ct).map Fb).sum = 0 := by
      intro hb'
      refine sum_map_zero _ _ (fun s hs => hΨ _ ?_)
      rintro ⟨U', L', V', he, -⟩
      have hc : sideChild slot side U' i true = CompactTree.twig (Sum.inl (some i, true)) := by
        rw [sideChild, ite_eq_right_iff]; exact fun hc => absurd hc hb'
      have hc0 : ct = CompactTree.twig (Sum.inl (some i, true)) := by
        simp only [ct]; rw [sideChild, ite_eq_right_iff]; exact fun hc => absurd hc hb'
      rw [hc0] at hs
      simp only [Step.map, comb_cons, CompactTree.fork.injEq, CompactForest.cons.injEq, and_true] at he
      rw [hc] at he
      exact result_ne_twig (fun e => hx _ e.symm) hs he.2.2.1
    rw [hsplit, IH]
    have hL : ((steps x u P0 L).map (fun s => Ψ' (s.map (fun L' => comb v slot side P0 ks U L' V)))).sum =
        ((steps x u P0 L).map (fun s => Ψ (s.map (fun L' => comb v slot side P0 (i :: ks) U L' V)))).sum := rfl
    have hV : ((steps x u P0 V).map (fun s => Ψ' (s.map (fun V' => comb v slot side P0 ks U L V')))).sum =
        ((steps x u P0 V).map (fun s => Ψ (s.map (fun V' => comb v slot side P0 (i :: ks) U L V')))).sum := rfl
    rw [hL, hV]
    by_cases hsl : i = slot
    · subst hsl
      have hk : i ∉ ks := hi_ks
      simp only [hk, ite_false, List.mem_cons_self, ite_true, zero_add]
      have hU : ∀ U' : Tr h, comb v i side P0 (i :: ks) U' L V = CompactTree.fork (v i)
          (.cons (sideChild i side U' i false) (.cons (sideChild i side U' i true) (.cons rest .nil))) := by
        intro U'
        rw [comb_cons, comb_indep v i side P0 ks hk U' U L V]
      cases side
      · rw [hFb (by simp)]
        have hcf : cf = U := by simp [cf, sideChild]
        have hct : ct = CompactTree.twig (Sum.inl (some i, true)) := by simp [ct, sideChild]
        rw [hcf, zero_add]
        have hfun : Fa = fun s => Ψ (s.map (fun U' => comb v i false P0 (i :: ks) U' L V)) := by
          funext s
          have e : (fun W => CompactTree.fork (v i) (.cons W (.cons ct (.cons rest .nil)))) =
              (fun U' => comb v i false P0 (i :: ks) U' L V) := by
            funext W; rw [hU, hct]; simp [sideChild]
          simp only [Fa, e]
        rw [hfun]
        ring
      · rw [hFa (by simp)]
        have hct : ct = U := by simp [ct, sideChild]
        have hcf : cf = CompactTree.twig (Sum.inl (some i, false)) := by simp [cf, sideChild]
        rw [hct, zero_add]
        have hfun : Fb = fun s => Ψ (s.map (fun U' => comb v i true P0 (i :: ks) U' L V)) := by
          funext s
          have e : (fun W => CompactTree.fork (v i) (.cons cf (.cons W (.cons rest .nil)))) =
              (fun U' => comb v i true P0 (i :: ks) U' L V) := by
            funext W; rw [hU, hcf]; simp [sideChild]
          simp only [Fb, e]
        rw [hfun]
        ring
    · rw [hFa (fun e => hsl e.1), hFb (fun e => hsl e.1), zero_add, zero_add]
      have hmem : (slot ∈ i :: ks) ↔ slot ∈ ks := by
        simp only [List.mem_cons]
        constructor
        · rintro (e | e)
          · exact absurd e.symm hsl
          · exact e
        · exact Or.inr
      by_cases hk : slot ∈ ks
      · simp only [hk, hmem, ite_true]
        have : ∀ s : Step (Tr h), Ψ' (s.map (fun U' => comb v slot side P0 ks U' L V)) =
            Ψ (s.map (fun U' => comb v slot side P0 (i :: ks) U' L V)) := by
          intro s
          simp only [Ψ', Step.map, comb_cons, sideChild, hsl, false_and, ite_false]
        simp only [this]
      · simp only [hk, hmem, ite_false]

private theorem mem_steps_leaf {X : Type} {x : X} {u q : ClockLevel} {A : Multiset X}
    {s : Step (CompactTree X)} (hs : s ∈ steps x u q (.leaf A)) :
    s.result = .leaf (x ::ₘ A) ∨ s.result = CompactTree.branchAt u x (.leaf A) := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem mem_steps_fork {X : Type} {x : X} {u q r : ClockLevel} {cs : CompactForest X}
    {s : Step (CompactTree X)} (hs : s ∈ steps x u q (.fork r cs)) :
    (∃ s' ∈ forestSteps x u r cs, s.result = .fork r s'.result) ∨
      s.result = .fork r (.cons (CompactTree.twig x) cs) ∨
      s.result = CompactTree.branchAt u x (.fork r cs) := by
  simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨s', hs', rfl⟩ | rfl | rfl
  · exact Or.inl ⟨s', hs', rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem mem_forestSteps {X : Type} {x : X} {u a : ClockLevel} {t : CompactTree X}
    {ts : CompactForest X} {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a (.cons t ts)) :
    (∃ s1 ∈ steps x u a t, s.result = .cons s1.result ts) ∨
      (∃ s2 ∈ forestSteps x u a ts, s.result = .cons t s2.result) := by
  simp only [forestSteps, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨s1, hs1, rfl⟩ | ⟨s2, hs2, rfl⟩
  · exact Or.inl ⟨s1, hs1, rfl⟩
  · exact Or.inr ⟨s2, hs2, rfl⟩

private theorem not_mem_forestSteps_nil {X : Type} {x : X} {u a : ClockLevel}
    {s : Step (CompactForest X)} : s ∉ forestSteps x u a (.nil : CompactForest X) := by
  simp [forestSteps]

private theorem forestSteps_ne_nil {X : Type} {x : X} {u a : ClockLevel} {cs : CompactForest X}
    {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs) : s.result ≠ .nil := by
  cases cs with
  | nil => exact absurd hs not_mem_forestSteps_nil
  | cons t ts =>
    rcases mem_forestSteps hs with ⟨s1, -, he⟩ | ⟨s2, -, he⟩ <;> rw [he] <;> simp

private theorem ite_t {α : Type} {P : Prop} [Decidable P] (hp : P) (a b : α) :
    (if P then a else b) = a := by simp [hp]

private theorem ite_f {α : Type} {P : Prop} [Decidable P] (hp : ¬P) (a b : α) :
    (if P then a else b) = b := by simp [hp]

private theorem descend_to_fork {X : Type} {x : X} {u q r : ClockLevel} {T : CompactTree X}
    {s : Step (CompactTree X)} {cs : CompactForest X} (hs : s ∈ steps x u q T)
    (he : s.result = .fork r cs) (hj : ∀ ds, cs ≠ .cons (CompactTree.twig x) ds)
    (hb : ∀ U, cs ≠ .cons U (.cons (CompactTree.twig x) .nil)) :
    ∃ ds t, T = .fork r ds ∧ t ∈ forestSteps x u r ds ∧ t.result = cs := by
  cases T with
  | leaf A =>
    rcases mem_steps_leaf hs with e | e <;> rw [e] at he
    · cases he
    · exact (hb _ (CompactTree.fork.inj he).2.symm).elim
  | fork p ds =>
    rcases mem_steps_fork hs with ⟨t, ht, e⟩ | e | e <;> rw [e] at he
    · obtain ⟨rfl, hcs⟩ := CompactTree.fork.inj he
      exact ⟨ds, t, rfl, ht, hcs⟩
    · exact (hj _ (CompactTree.fork.inj he).2.symm).elim
    · exact (hb _ (CompactTree.fork.inj he).2.symm).elim

private theorem forest_step_to_cons {X : Type} {x : X} {u q : ClockLevel} {cs : CompactForest X}
    {s : Step (CompactForest X)} {T : CompactTree X} {ts : CompactForest X}
    (hs : s ∈ forestSteps x u q cs) (he : s.result = .cons T ts) :
    (∃ U t, cs = .cons U ts ∧ t ∈ steps x u q U ∧ t.result = T) ∨
      (∃ us t, cs = .cons T us ∧ t ∈ forestSteps x u q us ∧ t.result = ts) := by
  cases cs with
  | nil => exact absurd hs not_mem_forestSteps_nil
  | cons U us =>
    rcases mem_forestSteps hs with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ <;> rw [e] at he
    · obtain ⟨hT, rfl⟩ := CompactForest.cons.inj he
      exact Or.inl ⟨U, t, rfl, ht, hT⟩
    · obtain ⟨rfl, hts⟩ := CompactForest.cons.inj he
      exact Or.inr ⟨us, t, rfl, ht, hts⟩

private theorem contains_old_ne_twig {h : ℕ} {x : Name (JointName h)}
    (hx : ∀ o, x ≠ Sum.inl o) {T : Tr h} {o : JointName h} (ho : Sum.inl o ∈ T.labels) :
    T ≠ CompactTree.twig x := by
  intro he
  rw [he, twig_labels] at ho
  exact hx _ (Multiset.mem_singleton.mp ho).symm

private def AssignedShape {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (tU tL tV : Multiset (Name (JointName h))) (ks : List (Fin h)) (T : Tr h) : Prop :=
  ∃ U L V, T = comb v slot side P0 ks U L V ∧
    (slot ∈ ks → (Sum.inl (some slot, side) : Name (JointName h)) ∈ U.labels ∧ U.labels ≤ tU) ∧
    (Sum.inl (none, false) : Name (JointName h)) ∈ L.labels ∧ L.labels ≤ tL ∧
    (Sum.inl (none, true) : Name (JointName h)) ∈ V.labels ∧ V.labels ≤ tV

private theorem goodS_shape {h : ℕ} {v : Fin h → ClockLevel} {slot : Fin h} {side : Bool} {P0 : ClockLevel}
    {tU tL tV : Multiset (Name (JointName h))} {ks : List (Fin h)} {T : Tr h}
    (hg : AssignedShape v slot side P0 tU tL tV ks T) : CombShape v slot side P0 ks T := by
  obtain ⟨U, L, V, he, h1, h2, -, h3, -⟩ := hg
  exact ⟨U, L, V, he, fun hk => (h1 hk).1, h2, h3⟩

private theorem labels_step_sub {h : ℕ} {x y : Name (JointName h)} (hxy : y ≠ x) {u a : ClockLevel}
    {T : Tr h} {s : Step (Tr h)} (hs : s ∈ steps x u a T) {t : Multiset (Name (JointName h))}
    (hy : y ∈ s.result.labels) (ht : s.result.labels ≤ t) : y ∈ T.labels ∧ T.labels ≤ t := by
  rw [step_names x u a T hs] at hy ht
  exact ⟨(Multiset.mem_cons.mp hy).resolve_left hxy, (Multiset.le_cons_self _ _).trans ht⟩

private theorem assigned_shape_before_step {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (tU tL tV : Multiset (Name (JointName h)))
    (x : Name (JointName h)) (hx : ∀ o, x ≠ Sum.inl o) (u : ClockLevel) :
    ∀ (ks : List (Fin h)), ks.Nodup → ∀ (q : ClockLevel) (T : Tr h) (s : Step (Tr h)),
    s ∈ steps x u q T → AssignedShape v slot side P0 tU tL tV ks s.result → AssignedShape v slot side P0 tU tL tV ks T := by
  have hxi : ∀ o, (Sum.inl o : Name (JointName h)) ≠ x := fun o e => hx o e.symm
  intro ks
  induction ks with
  | nil =>
    rintro _ q T s hs ⟨U, L, V, he, -, hL, hLt, hV, hVt⟩
    rw [comb_nil] at he
    have hj ds (e : CompactForest.cons L (.cons V .nil) = .cons (CompactTree.twig x) ds) :=
      contains_old_ne_twig hx hL (CompactForest.cons.inj e).1
    have hb C (e : CompactForest.cons L (.cons V .nil) = .cons C (.cons (CompactTree.twig x) .nil)) :=
      contains_old_ne_twig hx hV (CompactForest.cons.inj (CompactForest.cons.inj e).2).1
    obtain ⟨ds, t, rfl, ht, hres⟩ := descend_to_fork hs he hj hb
    rcases forest_step_to_cons ht hres with ⟨L', t', rfl, ht', e⟩ | ⟨ds', t', rfl, ht', e⟩
    · obtain ⟨hm, hsub⟩ := labels_step_sub (hxi _) ht' (e ▸ hL) (e ▸ hLt)
      exact ⟨U, L', V, rfl, by simp, hm, hsub, hV, hVt⟩
    · rcases forest_step_to_cons ht' e with ⟨V', t'', rfl, ht'', e'⟩ | ⟨_, t'', _, ht'', e'⟩
      · obtain ⟨hm, hsub⟩ := labels_step_sub (hxi _) ht'' (e' ▸ hV) (e' ▸ hVt)
        exact ⟨U, L, V', rfl, by simp, hL, hLt, hm, hsub⟩
      · exact (forestSteps_ne_nil ht'' e').elim
  | cons i ks ih =>
    rintro hnd q T s hs ⟨U, L, V, he, hU, hL, hLt, hV, hVt⟩
    obtain ⟨hik, hn⟩ := List.nodup_cons.mp hnd
    rw [comb_cons] at he
    have hj' : sideChild slot side U i false ≠ CompactTree.twig x := by
      by_cases hi : i = slot ∧ false = side
      · rw [sideChild, ite_t hi]
        exact contains_old_ne_twig hx (hU (hi.1 ▸ List.mem_cons_self ..)).1
      · rw [sideChild, ite_f hi]
        exact contains_old_ne_twig hx (o := (some i, false)) (by simp [twig_labels])
    obtain ⟨ds, t, rfl, ht, hres⟩ := descend_to_fork hs he
      (fun _ e => hj' (CompactForest.cons.inj e).1) (by simp)
    have from_side (b : Bool) {C : Tr h} {r : Step (Tr h)} (hr : r ∈ steps x u (v i) C)
        (e : r.result = sideChild slot side U i b) :
        i = slot ∧ b = side ∧ (Sum.inl (some slot, side) : Name (JointName h)) ∈ C.labels ∧
          C.labels ≤ tU := by
      by_cases hi : i = slot ∧ b = side
      · rw [sideChild, ite_t hi] at e
        obtain ⟨hm, hsub⟩ := hU (hi.1 ▸ List.mem_cons_self ..)
        exact ⟨hi.1, hi.2, labels_step_sub (hxi _) hr (e ▸ hm) (e ▸ hsub)⟩
      · rw [sideChild, ite_f hi] at e
        exact (result_ne_twig (hxi _) hr e).elim
    rcases forest_step_to_cons ht hres with ⟨C, r, rfl, hr, e⟩ | ⟨ds', r, rfl, hr, e⟩
    · obtain ⟨rfl, rfl, hm, hsub⟩ := from_side false hr e
      refine ⟨C, L, V, ?_, fun _ => ⟨hm, hsub⟩, hL, hLt, hV, hVt⟩
      rw [comb_cons, comb_indep v i false P0 ks hik C U L V]
      simp [sideChild]
    · rcases forest_step_to_cons hr e with ⟨C, t', rfl, ht', e'⟩ | ⟨ds'', t', rfl, ht', e'⟩
      · obtain ⟨rfl, rfl, hm, hsub⟩ := from_side true ht' e'
        refine ⟨C, L, V, ?_, fun _ => ⟨hm, hsub⟩, hL, hLt, hV, hVt⟩
        rw [comb_cons, comb_indep v i true P0 ks hik C U L V]
        simp [sideChild]
      · rcases forest_step_to_cons ht' e' with ⟨C, t'', rfl, ht'', e''⟩ | ⟨_, t'', _, ht'', e''⟩
        · obtain ⟨U', L', V', rfl, hU', hL', hLt', hV', hVt'⟩ :=
            ih hn (v i) C t'' ht''
              ⟨U, L, V, e'', fun hi => hU (List.mem_cons_of_mem _ hi), hL, hLt, hV, hVt⟩
          by_cases hi : i = slot
          · subst hi
            refine ⟨U, L', V', ?_, hU, hL', hLt', hV', hVt'⟩
            rw [comb_cons, comb_indep v i side P0 ks hik U' U L' V']
          · refine ⟨U', L', V', ?_, fun hk => hU' ((List.mem_cons.mp hk).resolve_left (Ne.symm hi)),
              hL', hLt', hV', hVt'⟩
            simp [comb_cons, sideChild, hi]
        · exact (forestSteps_ne_nil ht'' e'').elim

private theorem assigned_shape_before_route {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (tU tL tV : Multiset (Name (JointName h))) (a : ClockLevel) :
    ∀ (l : List (Name (JointName h) × ClockLevel)) (T : Tr h) (R : Route (Name (JointName h))),
    (∀ z ∈ l, ∀ o, z.1 ≠ Sum.inl o) → R ∈ routes a l T →
    AssignedShape v slot side P0 tU tL tV (List.finRange h) R.tree →
    AssignedShape v slot side P0 tU tL tV (List.finRange h) T := by
  intro l
  induction l with
  | nil =>
    intro T R _ hR hg
    simp only [routes, List.mem_singleton] at hR
    subst hR
    exact hg
  | cons z l ih =>
    intro T R hl hR hg
    obtain ⟨x, u⟩ := z
    simp only [routes, List.mem_flatMap, List.mem_map] at hR
    obtain ⟨s, hs, R', hR', rfl⟩ := hR
    have h1 := ih s.result R' (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hR' hg
    exact assigned_shape_before_step v slot side P0 tU tL tV x (hl (x, u) (List.mem_cons_self ..)) u (List.finRange h)
      (List.nodup_finRange h) a T s hs h1

private def FinalShape {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (tU tL tV : Multiset (Name (JointName h))) (T : Tr h) : Prop :=
  ∃ U L V, T = comb v slot side P0 (List.finRange h) U L V ∧ U.labels = tU ∧ L.labels = tL ∧ V.labels = tV

private def selectTags {h : ℕ} (t : Multiset (Name (JointName h))) (l : List (Name (JointName h) × ClockLevel)) :
    List (Name (JointName h) × ClockLevel) :=
  l.filter (fun z => decide (z.1 ∈ t))

private theorem sum_flatMap' {α β : Type} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map (fun a => ((g a).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

private theorem sum_comm' {α β : Type} (A : List α) (B : List β) (f : α → β → ℝ) :
    (A.map (fun a => (B.map (fun b => f a b)).sum)).sum =
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

private def sumChildRoutes {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (Φ : List Draw → Tr h → ℝ) (lU lL lV : List (Name (JointName h) × ClockLevel)) (U L V : Tr h)
    (D : List Draw) : ℝ :=
  ((routes (v slot) lU U).map (fun R1 => ((routes P0 lL L).map (fun R2 =>
      ((routes P0 lV V).map (fun R3 => Φ (D ++ (R1.draws ++ (R2.draws ++ R3.draws)))
        (comb v slot side P0 (List.finRange h) R1.tree R2.tree R3.tree))).sum)).sum)).sum

private theorem sumChildRoutes_exterior {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (Φ : List Draw → Tr h → ℝ) (x : Name (JointName h)) (u : ClockLevel)
    (lU lL lV : List (Name (JointName h) × ClockLevel)) (U L V : Tr h) (D : List Draw) :
    sumChildRoutes v slot side P0 Φ ((x, u) :: lU) lL lV U L V D =
      ((steps x u (v slot) U).map (fun s => sumChildRoutes v slot side P0 Φ lU lL lV s.result L V (D ++ [s.draw]))).sum := by
  unfold sumChildRoutes
  simp only [routes]
  rw [sum_flatMap']
  apply sum_map_congr
  intro s _
  simp only [List.map_map, Function.comp_def, Route.cons, List.append_assoc, List.nil_append,
    List.cons_append]

private theorem sumChildRoutes_left {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (Φ : List Draw → Tr h → ℝ) (hΦ : ∀ ds ds' T, ds.Perm ds' → Φ ds T = Φ ds' T)
    (x : Name (JointName h)) (u : ClockLevel)
    (lU lL lV : List (Name (JointName h) × ClockLevel)) (U L V : Tr h) (D : List Draw) :
    sumChildRoutes v slot side P0 Φ lU ((x, u) :: lL) lV U L V D =
      ((steps x u P0 L).map (fun s => sumChildRoutes v slot side P0 Φ lU lL lV U s.result V (D ++ [s.draw]))).sum := by
  unfold sumChildRoutes
  simp only [routes, sum_flatMap', List.map_map, Function.comp_def, Route.cons]
  rw [sum_comm']
  apply sum_map_congr
  intro s _
  apply sum_map_congr
  intro R1 _
  apply sum_map_congr
  intro R2 _
  apply sum_map_congr
  intro R3 _
  apply hΦ
  simp only [List.append_assoc, List.cons_append]
  exact List.Perm.append_left D List.perm_middle

private theorem sumChildRoutes_right {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (Φ : List Draw → Tr h → ℝ) (hΦ : ∀ ds ds' T, ds.Perm ds' → Φ ds T = Φ ds' T)
    (x : Name (JointName h)) (u : ClockLevel)
    (lU lL lV : List (Name (JointName h) × ClockLevel)) (U L V : Tr h) (D : List Draw) :
    sumChildRoutes v slot side P0 Φ lU lL ((x, u) :: lV) U L V D =
      ((steps x u P0 V).map (fun s => sumChildRoutes v slot side P0 Φ lU lL lV U L s.result (D ++ [s.draw]))).sum := by
  unfold sumChildRoutes
  simp only [routes, sum_flatMap', List.map_map, Function.comp_def, Route.cons]
  simp only [sum_comm' (routes P0 lL L) (steps x u P0 V)]
  rw [sum_comm']
  apply sum_map_congr
  intro s _
  apply sum_map_congr
  intro R1 _
  apply sum_map_congr
  intro R2 _
  apply sum_map_congr
  intro R3 _
  apply hΦ
  simp only [List.append_assoc, List.cons_append]
  exact List.Perm.append_left D (List.Perm.trans (List.Perm.append_left _ List.perm_middle) List.perm_middle)

private theorem sum_assigned_routes {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 a : ClockLevel)
    (tU tL tV : Multiset (Name (JointName h)))
    (hold : (Sum.inl (some slot, side) : Name (JointName h)) ∈ tU)
    (haN : (Sum.inl (none, false) : Name (JointName h)) ∈ tL)
    (hbN : (Sum.inl (none, true) : Name (JointName h)) ∈ tV)
    (hUL : ∀ y, y ∈ tU → y ∉ tL) (hUV : ∀ y, y ∈ tU → y ∉ tV) (hLV : ∀ y, y ∈ tL → y ∉ tV)
    (Φ : List Draw → Tr h → ℝ) (hΦ : ∀ ds ds' T, ds.Perm ds' → Φ ds T = Φ ds' T) :
    ∀ (l : List (Name (JointName h) × ClockLevel)) (U L V : Tr h) (D : List Draw),
    (∀ z ∈ l, ∀ o, z.1 ≠ Sum.inl o) → (∀ z ∈ l, z.1 ∈ tU ∨ z.1 ∈ tL ∨ z.1 ∈ tV) →
    U.labels + ↑((selectTags tU l).map Prod.fst) = tU → L.labels + ↑((selectTags tL l).map Prod.fst) = tL →
    V.labels + ↑((selectTags tV l).map Prod.fst) = tV →
    ((routes a l (comb v slot side P0 (List.finRange h) U L V)).map (fun R =>
      if FinalShape v slot side P0 tU tL tV R.tree then Φ (D ++ R.draws) R.tree else 0)).sum =
    sumChildRoutes v slot side P0 Φ (selectTags tU l) (selectTags tL l) (selectTags tV l) U L V D := by
  intro l
  induction l with
  | nil =>
    intro U L V D _ _ hU hL hV
    simp only [selectTags, List.filter_nil, List.map_nil, Multiset.coe_nil, add_zero] at hU hL hV
    simp only [sumChildRoutes, routes, selectTags, List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.append_nil]
    rw [ite_t ⟨U, L, V, rfl, hU, hL, hV⟩]
  | cons z l ih =>
    intro U L V D hl hcov hU hL hV
    obtain ⟨x, u⟩ := z
    have hx : ∀ o, x ≠ Sum.inl o := hl (x, u) (List.mem_cons_self ..)
    have hl' : ∀ z ∈ l, ∀ o, z.1 ≠ Sum.inl o := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hcov' : ∀ z ∈ l, z.1 ∈ tU ∨ z.1 ∈ tL ∨ z.1 ∈ tV := fun z hz => hcov z (List.mem_cons_of_mem _ hz)
    let Ψ : Step (Tr h) → ℝ := fun s => ((routes a l s.result).map (fun R =>
      if FinalShape v slot side P0 tU tL tV R.tree then Φ ((D ++ [s.draw]) ++ R.draws) R.tree else 0)).sum
    have hLHS : ((routes a ((x, u) :: l) (comb v slot side P0 (List.finRange h) U L V)).map (fun R =>
        if FinalShape v slot side P0 tU tL tV R.tree then Φ (D ++ R.draws) R.tree else 0)).sum =
        ((steps x u a (comb v slot side P0 (List.finRange h) U L V)).map Ψ).sum := by
      simp only [routes]
      rw [sum_flatMap']
      apply sum_map_congr
      intro s _
      simp only [List.map_map, Ψ, Function.comp_def, Route.cons, List.append_assoc, List.singleton_append]
      rfl
    have hfin : ∀ T, FinalShape v slot side P0 tU tL tV T → AssignedShape v slot side P0 tU tL tV (List.finRange h) T := by
      rintro T ⟨U', L', V', rfl, h1, h2, h3⟩
      exact ⟨U', L', V', rfl, fun _ => ⟨h1 ▸ hold, h1.le⟩, h2 ▸ haN, h2.le, h3 ▸ hbN, h3.le⟩
    have hzero : ∀ s : Step (Tr h), ¬ AssignedShape v slot side P0 tU tL tV (List.finRange h) s.result → Ψ s = 0 := by
      intro s hs
      refine sum_map_zero _ _ (fun R hR => ?_)
      refine ite_f (fun hF => hs (assigned_shape_before_route v slot side P0 tU tL tV a l s.result R hl' hR (hfin _ hF))) _ _
    have hΨ : ∀ s : Step (Tr h), ¬ CombShape v slot side P0 (List.finRange h) s.result → Ψ s = 0 :=
      fun s hs => hzero s (fun hg => hs (goodS_shape hg))
    rw [hLHS, sum_descents v slot side P0 x hx u (List.finRange h) (List.nodup_finRange h) a U L V Ψ hΨ,
      ite_t (List.mem_finRange slot)]
    have hstep : ∀ {T : Tr h} {q : ClockLevel} {s : Step (Tr h)}, s ∈ steps x u q T → x ∈ s.result.labels :=
      fun {T q s} hs => by rw [step_names x u q T hs]; exact Multiset.mem_cons_self _ _
    have selc : ∀ t : Multiset (Name (JointName h)), selectTags t ((x, u) :: l) =
        if x ∈ t then (x, u) :: selectTags t l else selectTags t l := by
      intro t
      by_cases hxt : x ∈ t <;> simp [selectTags, hxt]
    have lab : ∀ {T : Tr h} {q : ClockLevel} {s : Step (Tr h)} {t : Multiset (Name (JointName h))},
        s ∈ steps x u q T → T.labels + ↑(((x, u) :: selectTags t l).map Prod.fst) = t →
        s.result.labels + ↑((selectTags t l).map Prod.fst) = t := by
      intro T q s t hs ht
      rw [step_names x u q T hs]
      conv_rhs => rw [← ht]
      rw [Multiset.cons_add]
      exact (Multiset.add_cons _ _ _).symm

    have hU0 : x ∉ tU → ((steps x u (v slot) U).map
        (fun s => Ψ (s.map (fun U' => comb v slot side P0 (List.finRange h) U' L V)))).sum = 0 := by
      intro hxU
      refine sum_map_zero _ _ (fun s hs => hzero _ ?_)
      rintro ⟨U'', L'', V'', he, hU'', -⟩
      have e := (comb_injective v slot side P0 _ he).1 (List.mem_finRange slot)
      exact hxU (Multiset.mem_of_le (hU'' (List.mem_finRange slot)).2 (e ▸ hstep hs))
    have hL0 : x ∉ tL → ((steps x u P0 L).map
        (fun s => Ψ (s.map (fun L' => comb v slot side P0 (List.finRange h) U L' V)))).sum = 0 := by
      intro hxL
      refine sum_map_zero _ _ (fun s hs => hzero _ ?_)
      rintro ⟨U'', L'', V'', he, -, -, hL2, -, -⟩
      have e := (comb_injective v slot side P0 _ he).2.1
      exact hxL (Multiset.mem_of_le hL2 (e ▸ hstep hs))
    have hV0 : x ∉ tV → ((steps x u P0 V).map
        (fun s => Ψ (s.map (fun V' => comb v slot side P0 (List.finRange h) U L V')))).sum = 0 := by
      intro hxV
      refine sum_map_zero _ _ (fun s hs => hzero _ ?_)
      rintro ⟨U'', L'', V'', he, -, -, -, -, hV2⟩
      have e := (comb_injective v slot side P0 _ he).2.2
      exact hxV (Multiset.mem_of_le hV2 (e ▸ hstep hs))
    rw [selc tU] at hU
    rw [selc tL] at hL
    rw [selc tV] at hV
    rw [selc tU, selc tL, selc tV]
    rcases hcov (x, u) (List.mem_cons_self ..) with hxU | hxL | hxV
    · have hxL : x ∉ tL := hUL x hxU
      have hxV : x ∉ tV := hUV x hxU
      rw [ite_t hxU] at hU ⊢
      rw [ite_f hxL] at hL ⊢
      rw [ite_f hxV] at hV ⊢
      rw [hL0 hxL, hV0 hxV, add_zero, add_zero, sumChildRoutes_exterior]
      apply sum_map_congr
      intro s hs
      exact ih s.result L V (D ++ [s.draw]) hl' hcov' (lab hs hU) hL hV
    · have hxU : x ∉ tU := fun e => hUL x e hxL
      have hxV : x ∉ tV := hLV x hxL
      rw [ite_f hxU] at hU ⊢
      rw [ite_t hxL] at hL ⊢
      rw [ite_f hxV] at hV ⊢
      rw [hU0 hxU, hV0 hxV, add_zero, zero_add, sumChildRoutes_left v slot side P0 Φ hΦ]
      apply sum_map_congr
      intro s hs
      exact ih U s.result V (D ++ [s.draw]) hl' hcov' hU (lab hs hL) hV
    · have hxU : x ∉ tU := fun e => hUV x e hxV
      have hxL : x ∉ tL := fun e => hLV x e hxV
      rw [ite_f hxU] at hU ⊢
      rw [ite_f hxL] at hL ⊢
      rw [ite_t hxV] at hV ⊢
      rw [hU0 hxU, hL0 hxL, zero_add, zero_add, sumChildRoutes_right v slot side P0 Φ hΦ]
      apply sum_map_congr
      intro s hs
      exact ih U L s.result (D ++ [s.draw]) hl' hcov' hU hL (lab hs hV)

private theorem integrateSlots_congr' (ν : Measure ClockLevel) (F G : Times → ℝ) :
    ∀ (s : List ClockLevel) (σ : Times), (∀ ρ : Times, (∀ y, y ∉ s → ρ y = σ y) → F ρ = G ρ) →
    integrateSlots ν F s σ = integrateSlots ν G s σ := by
  intro s
  induction s with
  | nil => intro σ h; exact h σ (fun _ _ => rfl)
  | cons u s ih =>
    intro σ h
    simp only [integrateSlots]
    congr 1
    funext r
    apply ih
    intro ρ hρ
    apply h
    intro y hy
    rw [hρ y (fun e => hy (List.mem_cons_of_mem _ e)),
      Function.update_of_ne (fun e => hy (by rw [e]; exact List.mem_cons_self ..))]

private theorem gate_regular (W : CompactWeights) {A M : ℝ} (hw : W.Bounded A M)
    (hL : Measurable W.left) (hR : Measurable W.right) (d : Draw) :
    Regular (fun ρ => Draw.gate W ρ d) := by
  have hA := hw.b_nonneg
  refine ⟨d.measurable_gate hL hR, 1 + (1 + (d.degree : ℝ)) * A, by positivity, fun ρ => ?_⟩
  unfold Draw.gate
  split
  · exact Draw.coeff_norm d hw ρ
  · rw [norm_zero]; positivity

private theorem prod_regular (W : CompactWeights) {A M : ℝ} (hw : W.Bounded A M)
    (hL : Measurable W.left) (hR : Measurable W.right) (ds : List Draw) :
    Regular (fun ρ => (ds.map (Draw.gate W ρ)).prod) := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact ⟨measurable_const, 1, zero_le_one, fun _ => by simp⟩
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons]
    exact regular_mul (gate_regular W hw hL hR d) ih

private theorem tree_regular {X : Type} (f : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ V, ‖f V‖ ≤ C) (T : CompactTree X) :
    Regular (fun ρ => f (T.retimeClocks ρ)) :=
  ⟨times_eval f hf T, C, hC, fun _ => hb _⟩

private theorem integrateSlots_sum {ι : Type} (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ι)
    (G : ι → Times → ℝ) (hG : ∀ i ∈ L, Regular (G i)) (s : List ClockLevel) (σ : Times) :
    integrateSlots ν (fun ρ => (L.map (fun i => G i ρ)).sum) s σ =
      (L.map (fun i => integrateSlots ν (G i) s σ)).sum := by
  induction L with
  | nil => exact integrateSlots_zero ν s σ
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    have htail j (hj : j ∈ L) := hG j (List.mem_cons_of_mem _ hj)
    rw [integrateSlots_add ν s _ _ (hG i (List.mem_cons_self ..)) (Regular.sum _ _ htail), ih htail]

private def canon (ds : List Draw) : List ClockLevel := (ds.flatMap Draw.fresh).toFinset.sort (· ≤ ·)

private def integratedRoute {X : Type} (W : CompactWeights) (f : CompactTree X → ℝ) (σ : Times) (ds : List Draw)
    (T : CompactTree X) : ℝ :=
  integrateSlots W.free (fun ρ => (ds.map (Draw.gate W ρ)).prod * f (T.retimeClocks ρ)) (canon ds) σ

private theorem integratedRoute_perm {X : Type} (W : CompactWeights) (f : CompactTree X → ℝ) (σ : Times)
    (ds ds' : List Draw) (T : CompactTree X) (hp : ds.Perm ds') : integratedRoute W f σ ds T = integratedRoute W f σ ds' T := by
  unfold integratedRoute canon
  have h1 : ∀ ρ, (ds.map (Draw.gate W ρ)).prod = (ds'.map (Draw.gate W ρ)).prod :=
    fun ρ => (hp.map _).prod_eq
  have h2 : (ds.flatMap Draw.fresh).toFinset = (ds'.flatMap Draw.fresh).toFinset :=
    List.toFinset_eq_of_perm _ _ (hp.flatMap_right _)
  simp only [h1, h2]

private theorem integratedRoute_eq {X : Type} (W : CompactWeights) [IsFiniteMeasure W.free] {A M : ℝ} (hw : W.Bounded A M)
    (hL : Measurable W.left) (hR : Measurable W.right) (f : CompactTree X → ℝ)
    (hf : TreeTestMeasurable (fun _ : Unit => f)) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ V, ‖f V‖ ≤ C)
    (σ : Times) (ds : List Draw) (T : CompactTree X) (s : List ClockLevel)
    (hs : s.Nodup) (hperm : s.Perm (ds.flatMap Draw.fresh)) :
    integratedRoute W f σ ds T = integrateSlots W.free (fun ρ => (ds.map (Draw.gate W ρ)).prod * f (T.retimeClocks ρ)) s σ := by
  unfold integratedRoute canon
  refine integrateSlots_perm (regular_mul (prod_regular W hw hL hR ds) (tree_regular f hf hC hb T)) ?_
    (Finset.sort_nodup _ _) σ
  refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) hs ?_
  rw [Finset.sort_toFinset]
  exact (List.toFinset_eq_of_perm _ _ hperm).symm

private theorem route_support {X : Type} {a : ClockLevel} :
    ∀ (l : List (X × ClockLevel)) (A : CompactTree X) (R : Route X), R ∈ routes a l A →
    (∀ d ∈ R.draws, ∀ y ∈ d.slots, y = a ∨ y ∈ l.map Prod.snd ∨ y ∈ A.forkNodes) ∧
    (∀ y ∈ R.tree.forkNodes, y ∈ l.map Prod.snd ∨ y ∈ A.forkNodes) := by
  intro l
  induction l with
  | nil =>
    intro A R hR
    simp only [routes, List.mem_singleton] at hR
    subst hR
    exact ⟨fun d hd => by simp at hd, fun y hy => Or.inr hy⟩
  | cons z l ih =>
    intro A R hR
    obtain ⟨x, u⟩ := z
    simp only [routes, List.mem_flatMap, List.mem_map] at hR
    obtain ⟨s, hs, R', hR', rfl⟩ := hR
    obtain ⟨h1, h2⟩ := ih s.result R' hR'
    have hb := step_bound A hs
    have hsup : ∀ y ∈ s.result.forkNodes, y = u ∨ y ∈ A.forkNodes := fun y hy =>
      Finset.mem_insert.mp (hb.support hy)
    refine ⟨fun d hd y hy => ?_, fun y hy => ?_⟩
    · simp only [Route.cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := hb.reads hy
        simp only [Finset.mem_insert] at this
        rcases this with e | e | e
        · exact Or.inr (Or.inl (by simp [e]))
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
      · rcases h1 d hd y hy with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (by simp only [List.map_cons, List.mem_cons]; exact Or.inr e))
        · rcases hsup y e with e' | e'
          · exact Or.inr (Or.inl (by simp [e']))
          · exact Or.inr (Or.inr e')
    · rcases h2 y hy with e | e
      · exact Or.inl (by simp only [List.map_cons, List.mem_cons]; exact Or.inr e)
      · rcases hsup y e with e' | e'
        · exact Or.inl (by simp [e'])
        · exact Or.inr e'

private theorem factor_update {X : Type} (W : CompactWeights) (R : Route X) (y : ClockLevel)
    (hy : ∀ d ∈ R.draws, y ∉ d.slots) (τ : Times) (r : ClockLevel) :
    R.factor W (Function.update τ y r) = R.factor W τ := by
  unfold Route.factor
  congr 1
  exact List.map_congr_left (fun d hd => Draw.gate_update W d (hy d hd) τ r)

private theorem cc_retime {h : ℕ} (slot : Fin h) (side : Bool) (U : Tr h) (i : Fin h) (b : Bool)
    (ρ : Times) : (sideChild slot side U i b).retimeClocks ρ = sideChild slot side (U.retimeClocks ρ) i b := by
  unfold sideChild
  split <;> rfl

private theorem comb_retime {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (ks : List (Fin h)) (U L V : Tr h) (ρ : Times) :
    (comb v slot side P0 ks U L V).retimeClocks ρ =
      comb (fun i => ρ (v i)) slot side (ρ P0) ks (U.retimeClocks ρ) (L.retimeClocks ρ) (V.retimeClocks ρ) := by
  induction ks with
  | nil => simp [comb_nil, CompactTree.retimeClocks, CompactForest.retimeClocks]
  | cons i ks ih =>
    simp only [comb_cons, CompactTree.retimeClocks, CompactForest.retimeClocks, ih, cc_retime]

private theorem tt_cm {E E' X : Type} [MeasurableSpace E] [MeasurableSpace E'] {F : E' → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) {g : E → E'} (hg : Measurable g) {f : E → CompactTree X}
    (hf : CompactTree.ClockMeasurable f) : Measurable (fun e => F (g e) (f e)) := by
  obtain ⟨S, q, hq, he⟩ := hf
  have h : (fun e => F (g e) (f e)) =
      (fun p : E' × CompactShape.clocks S => F p.1 (CompactShape.realize S p.2)) ∘ (fun e => (g e, q e)) := by
    funext e
    simp only [Function.comp_apply, he e]
  rw [h]
  exact (hF S).comp (hg.prodMk hq)

private theorem comb_cm {E : Type} [MeasurableSpace E] {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h)
    (side : Bool) (P0 : ClockLevel) (ks : List (Fin h)) {U L V : E → Tr h}
    (hU : CompactTree.ClockMeasurable U) (hL : CompactTree.ClockMeasurable L)
    (hV : CompactTree.ClockMeasurable V) :
    CompactTree.ClockMeasurable (fun e => comb v slot side P0 ks (U e) (L e) (V e)) := by
  have hc : ∀ (i : Fin h) (b : Bool), CompactTree.ClockMeasurable (fun e => sideChild slot side (U e) i b) := by
    intro i b
    by_cases hb : i = slot ∧ b = side
    · simpa [sideChild, hb] using hU
    · simpa [sideChild, hb] using CompactTree.ClockMeasurable.const (E := E) (CompactTree.twig (Sum.inl (some i, b)))
  induction ks with
  | nil =>
    exact CompactTree.ClockMeasurable.fork measurable_const (CompactForest.ClockMeasurable.cons hL
      (CompactForest.ClockMeasurable.cons hV (CompactForest.ClockMeasurable.const .nil)))
  | cons i ks ih =>
    exact CompactTree.ClockMeasurable.fork measurable_const
      (CompactForest.ClockMeasurable.cons (hc i false) (CompactForest.ClockMeasurable.cons (hc i true)
        (CompactForest.ClockMeasurable.cons ih (CompactForest.ClockMeasurable.const .nil))))

private theorem realize_cm {E : Type} [MeasurableSpace E] {X : Type} (S : CompactShape X)
    {q : E → CompactShape.clocks S} (hq : Measurable q) :
    CompactTree.ClockMeasurable (fun e => CompactShape.realize S (q e)) := ⟨S, q, hq, fun _ => rfl⟩

private theorem layer {X : Type} (W : CompactWeights) [IsFiniteMeasure W.free] {A M : ℝ}
    (hw : W.Bounded A M) (hL : Measurable W.left) (hR : Measurable W.right)
    (T : CompactTree X) (a : ClockLevel) (l : List (X × ClockLevel)) (hU : Unused a T l) (σ : Times)
    (f : Times → CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f σ)) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ V, ‖f σ V‖ ≤ C)
    (hloc : ∀ ρ : Times, (∀ y, y ∉ l.map Prod.snd → ρ y = σ y) → f ρ = f σ) :
    (T.retimeClocks σ).run W (σ a) (l.map Prod.fst) (f σ) =
      ((routes a l T).map (fun R => integrateSlots W.free
        (fun ρ => R.factor W ρ * f ρ (R.tree.retimeClocks ρ)) R.freeSlots σ)).sum := by
  rw [run_panels hw hL hR hf hC hb hU σ]
  apply sum_map_congr
  intro R hR
  apply integrateSlots_congr'
  intro ρ hρ
  unfold Route.panel
  rw [hloc ρ (fun y hy => hρ y (fun e => hy ((freeSlots_sub hR).subset e)))]

private def rightTest {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (f : Tr h → ℝ) (U L : Tr h) (ρ : Times) (V : Tr h) : ℝ :=
  f (comb (fun i => ρ (v i)) slot side (ρ P0) (List.finRange h) U L V)

private def leftTest {h : ℕ} (W : CompactWeights) (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool)
    (P0 : ClockLevel) (f : Tr h → ℝ) (xsV : List (Name (JointName h))) (U : Tr h) (ρ : Times) (L : Tr h) : ℝ :=
  (CompactTree.twig (Sum.inl (none, true))).run W (ρ P0) xsV (rightTest v slot side P0 f U L ρ)

private def exteriorTest {h : ℕ} (W : CompactWeights) (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool)
    (P0 : ClockLevel) (f : Tr h → ℝ) (xsL xsV : List (Name (JointName h))) (ρ : Times) (U : Tr h) : ℝ :=
  (CompactTree.twig (Sum.inl (none, false))).run W (ρ P0) xsL (leftTest W v slot side P0 f xsV U ρ)

private theorem rightTest_measurable {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (f : Tr h → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f)) {E : Type} [MeasurableSpace E]
    {U L : E → Tr h} (hU : CompactTree.ClockMeasurable U) (hL : CompactTree.ClockMeasurable L) (ρ : Times) :
    TreeTestMeasurable (fun e V => rightTest v slot side P0 f (U e) (L e) ρ V) := by
  intro tV
  exact tt_cm hf (g := fun _ => ()) measurable_const
    (comb_cm _ slot side _ _ (hU.comp measurable_fst) (hL.comp measurable_fst)
      (realize_cm tV measurable_snd))

private theorem leftTest_measurable {h : ℕ} (W : CompactWeights) [IsFiniteMeasure W.free] (hWL : Measurable W.left)
    (hWR : Measurable W.right) (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (f : Tr h → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f)) (xsV : List (Name (JointName h)))
    {E : Type} [MeasurableSpace E] {U : E → Tr h} (hU : CompactTree.ClockMeasurable U) (ρ : Times) :
    TreeTestMeasurable (fun e L => leftTest W v slot side P0 f xsV (U e) ρ L) := by
  intro tL
  have h3 := rightTest_measurable v slot side P0 f hf (E := E × CompactShape.clocks tL)
    (U := fun e => U e.1) (L := fun e => CompactShape.realize tL e.2) (hU.comp measurable_fst)
    (realize_cm tL measurable_snd) ρ
  exact (h3.run_each W hWL hWR (ρ P0) xsV).eval _

private theorem exteriorTest_measurable {h : ℕ} (W : CompactWeights) [IsFiniteMeasure W.free] (hWL : Measurable W.left)
    (hWR : Measurable W.right) (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (f : Tr h → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f)) (xsL xsV : List (Name (JointName h)))
    (ρ : Times) : TreeTestMeasurable (fun _ : Unit => exteriorTest W v slot side P0 f xsL xsV ρ) := by
  intro tU
  have h2 := leftTest_measurable W hWL hWR v slot side P0 f hf xsV (E := Unit × CompactShape.clocks tU)
    (U := fun e => CompactShape.realize tU e.2) (realize_cm tU measurable_snd) ρ
  exact (h2.run_each W hWL hWR (ρ P0) xsL).eval _

private theorem twig_forkNodes {X : Type} (x : X) : (CompactTree.twig x).forkNodes = ∅ := rfl

private theorem twig_route_slots {X : Type} {a : ClockLevel} {l : List (X × ClockLevel)} {x : X}
    {R : Route X} (hR : R ∈ routes a l (CompactTree.twig x)) :
    (∀ d ∈ R.draws, ∀ y ∈ d.slots, y = a ∨ y ∈ l.map Prod.snd) ∧
    (∀ y ∈ R.tree.forkNodes, y ∈ l.map Prod.snd) := by
  obtain ⟨h1, h2⟩ := route_support l _ R hR
  refine ⟨fun d hd y hy => ?_, fun y hy => ?_⟩
  · rcases h1 d hd y hy with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · simp [twig_forkNodes] at e
  · rcases h2 y hy with e | e
    · exact e
    · simp [twig_forkNodes] at e

private theorem mulI (ν : Measure ClockLevel) (s : List ClockLevel) (A F : Times → ℝ)
    (h : ∀ u ∈ s, ∀ τ : Times, ∀ r, A (Function.update τ u r) = A τ) (σ : Times) :
    A σ * integrateSlots ν F s σ = integrateSlots ν (fun τ => A τ * F τ) s σ :=
  (integrateSlots_factor ν s A F h σ).symm

private theorem expand_child_runs {h : ℕ} (W : CompactWeights) [IsFiniteMeasure W.free] {A M : ℝ}
    (hw : W.Bounded A M) (hWL : Measurable W.left) (hWR : Measurable W.right)
    (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (f : Tr h → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ V, ‖f V‖ ≤ C)
    (lU lL lV : List (Name (JointName h) × ClockLevel))
    (hUU : Unused (v slot) (CompactTree.twig (Sum.inl (some slot, side))) lU)
    (hUL : Unused P0 (CompactTree.twig (Sum.inl (none, false))) lL)
    (hUV : Unused P0 (CompactTree.twig (Sum.inl (none, true))) lV)
    (hd1 : ∀ y ∈ lU.map Prod.snd, y ∉ lL.map Prod.snd ∧ y ∉ lV.map Prod.snd)
    (hd2 : ∀ y ∈ lL.map Prod.snd, y ∉ lV.map Prod.snd)
    (hfix : ∀ y, (y ∈ lU.map Prod.snd ∨ y ∈ lL.map Prod.snd ∨ y ∈ lV.map Prod.snd) →
      y ≠ P0 ∧ ∀ i, y ≠ v i)
    (σ : Times) :
    (CompactTree.twig (Sum.inl (some slot, side))).run W (σ (v slot)) (lU.map Prod.fst)
      (exteriorTest W v slot side P0 f (lL.map Prod.fst) (lV.map Prod.fst) σ) =
    ((routes (v slot) lU (CompactTree.twig (Sum.inl (some slot, side)))).map (fun R1 =>
      ((routes P0 lL (CompactTree.twig (Sum.inl (none, false)))).map (fun R2 =>
        ((routes P0 lV (CompactTree.twig (Sum.inl (none, true)))).map (fun R3 =>
          integrateSlots W.free (fun ρ => ((R1.draws ++ (R2.draws ++ R3.draws)).map (Draw.gate W ρ)).prod *
            f ((comb v slot side P0 (List.finRange h) R1.tree R2.tree R3.tree).retimeClocks ρ))
          (R1.freeSlots ++ (R2.freeSlots ++ R3.freeSlots)) σ)).sum)).sum)).sum := by
  have hA := hw.b_nonneg
  have hM := hw.m_nonneg
  set sU := lU.map Prod.snd with hsU
  set sL := lL.map Prod.snd with hsL
  set sV := lV.map Prod.snd with hsV
  set xsL := lL.map Prod.fst with hxsL
  set xsV := lV.map Prod.fst with hxsV
  let C2 := compactRunEnvelope (1 + A + M) C xsV.length
    (CompactTree.twig (Sum.inl (none, true)) : Tr h).size
  have hC2 : 0 ≤ C2 := compactRunEnvelope_nonneg (by positivity) hC _ _
  let C1 := compactRunEnvelope (1 + A + M) C2 xsL.length
    (CompactTree.twig (Sum.inl (none, false)) : Tr h).size
  have hC1 : 0 ≤ C1 := compactRunEnvelope_nonneg (by positivity) hC2 _ _
  have hb2 : ∀ U ρ L, ‖leftTest W v slot side P0 f xsV U ρ L‖ ≤ C2 := fun U ρ L =>
    CompactTree.run_bound W hw hC _ _ _ _ (fun V => hb _) _ le_rfl
  have hb1 : ∀ ρ U, ‖exteriorTest W v slot side P0 f xsL xsV ρ U‖ ≤ C1 := fun ρ U =>
    CompactTree.run_bound W hw hC2 _ _ _ _ (hb2 U ρ) _ le_rfl
  have hfix' : ∀ (s : List ClockLevel) (ρ ρ' : Times), (∀ y, y ∉ s → ρ' y = ρ y) →
      (∀ y ∈ s, y ≠ P0 ∧ ∀ i, y ≠ v i) →
      ρ' P0 = ρ P0 ∧ (fun i => ρ' (v i)) = (fun i => ρ (v i)) := by
    intro s ρ ρ' hρ hs
    refine ⟨hρ P0 (fun e => (hs P0 e).1 rfl), funext fun i => hρ (v i) (fun e => (hs _ e).2 i rfl)⟩
  have rightTest_eq : ∀ (U L : Tr h) (ρ ρ' : Times), ρ' P0 = ρ P0 → (fun i => ρ' (v i)) = (fun i => ρ (v i)) →
      rightTest v slot side P0 f U L ρ' = rightTest v slot side P0 f U L ρ := by
    intro U L ρ ρ' e1 e2
    funext V
    simp only [rightTest, e1, e2]
  have leftTest_eq : ∀ (U : Tr h) (ρ ρ' : Times), ρ' P0 = ρ P0 → (fun i => ρ' (v i)) = (fun i => ρ (v i)) →
      leftTest W v slot side P0 f xsV U ρ' = leftTest W v slot side P0 f xsV U ρ := by
    intro U ρ ρ' e1 e2
    funext L
    simp only [leftTest, e1, rightTest_eq U L ρ ρ' e1 e2]

  have L3 : ∀ (U L : Tr h) (ρ : Times), leftTest W v slot side P0 f xsV U ρ L =
      ((routes P0 lV (CompactTree.twig (Sum.inl (none, true)))).map (fun R3 => integrateSlots W.free
        (fun ρ'' => R3.factor W ρ'' * rightTest v slot side P0 f U L ρ'' (R3.tree.retimeClocks ρ''))
        R3.freeSlots ρ)).sum := by
    intro U L ρ
    have e := layer W hw hWL hWR (CompactTree.twig (Sum.inl (none, true))) P0 lV hUV ρ
      (rightTest v slot side P0 f U L)
      (rightTest_measurable v slot side P0 f hf (E := Unit) (CompactTree.ClockMeasurable.const U)
        (CompactTree.ClockMeasurable.const L) ρ) hC (fun _ => hb _) (fun ρ' hρ' => by
          obtain ⟨e1, e2⟩ := hfix' sV ρ ρ' hρ' (fun y hy => hfix y (Or.inr (Or.inr hy)))
          exact rightTest_eq U L ρ ρ' e1 e2)
    rw [CompactTree.retimeTwig] at e
    exact e

  have L2 : ∀ (U : Tr h) (ρ : Times), exteriorTest W v slot side P0 f xsL xsV ρ U =
      ((routes P0 lL (CompactTree.twig (Sum.inl (none, false)))).map (fun R2 => integrateSlots W.free
        (fun ρ' => R2.factor W ρ' * leftTest W v slot side P0 f xsV U ρ' (R2.tree.retimeClocks ρ'))
        R2.freeSlots ρ)).sum := by
    intro U ρ
    have e := layer W hw hWL hWR (CompactTree.twig (Sum.inl (none, false))) P0 lL hUL ρ
      (leftTest W v slot side P0 f xsV U)
      (leftTest_measurable W hWL hWR v slot side P0 f hf xsV (E := Unit) (CompactTree.ClockMeasurable.const U) ρ)
      hC2 (hb2 U ρ) (fun ρ' hρ' => by
          obtain ⟨e1, e2⟩ := hfix' sL ρ ρ' hρ' (fun y hy => hfix y (Or.inr (Or.inl hy)))
          exact leftTest_eq U ρ ρ' e1 e2)
    rw [CompactTree.retimeTwig] at e
    exact e

  have L1 := layer W hw hWL hWR (CompactTree.twig (Sum.inl (some slot, side))) (v slot) lU hUU σ
    (exteriorTest W v slot side P0 f xsL xsV) (exteriorTest_measurable W hWL hWR v slot side P0 f hf xsL xsV σ) hC1 (hb1 σ)
    (fun ρ' hρ' => by
      obtain ⟨e1, e2⟩ := hfix' sU σ ρ' hρ' (fun y hy => hfix y (Or.inl hy))
      funext U
      simp only [exteriorTest, e1, leftTest_eq U σ ρ' e1 e2])
  rw [CompactTree.retimeTwig] at L1
  rw [L1]
  apply sum_map_congr
  intro R1 hR1
  obtain ⟨hR1d, hR1t⟩ := twig_route_slots hR1
  let K : Route (Name (JointName h)) → Route (Name (JointName h)) → Times → ℝ := fun R2 R3 ρ =>
    ((R1.draws ++ (R2.draws ++ R3.draws)).map (Draw.gate W ρ)).prod *
      f ((comb v slot side P0 (List.finRange h) R1.tree R2.tree R3.tree).retimeClocks ρ)
  have hK : ∀ R2 R3, Regular (K R2 R3) := fun R2 R3 =>
    regular_mul (prod_regular W hw hWL hWR _) (tree_regular f hf hC hb _)
  have key : ∀ ρ, R1.factor W ρ * exteriorTest W v slot side P0 f xsL xsV ρ (R1.tree.retimeClocks ρ) =
      ((routes P0 lL (CompactTree.twig (Sum.inl (none, false)))).map (fun R2 =>
        ((routes P0 lV (CompactTree.twig (Sum.inl (none, true)))).map (fun R3 =>
          integrateSlots W.free (K R2 R3) (R2.freeSlots ++ R3.freeSlots) ρ)).sum)).sum := by
    intro ρ
    rw [L2, ← List.sum_map_mul_left]
    apply sum_map_congr
    intro R2 hR2
    obtain ⟨hR2d, hR2t⟩ := twig_route_slots hR2
    have hs2 : ∀ y ∈ R2.freeSlots, y ∈ sL := fun y hy => (freeSlots_sub hR2).subset hy
    rw [mulI W.free R2.freeSlots (R1.factor W) _ (fun y hy τ r => factor_update W R1 y (fun d hd hyd => by
        rcases hR1d d hd y hyd with e | e
        · exact (hfix y (Or.inr (Or.inl (hs2 y hy)))).2 slot e
        · exact (hd1 y e).1 (hs2 y hy)) τ r) ρ]
    simp only [integrateSlots_append]
    rw [← integrateSlots_sum W.free _ (fun R3 => integrateSlots W.free (K R2 R3) R3.freeSlots)
      (fun R3 _ => (hK R2 R3).integrateSlots W.free _) R2.freeSlots ρ]
    apply integrateSlots_congr'
    intro ρ' hρ'
    rw [L3, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply sum_map_congr
    intro R3 hR3
    have hs3 : ∀ y ∈ R3.freeSlots, y ∈ sV := fun y hy => (freeSlots_sub hR3).subset hy
    rw [mulI W.free R3.freeSlots (R2.factor W) _ (fun y hy τ r => factor_update W R2 y (fun d hd hyd => by
        rcases hR2d d hd y hyd with e | e
        · exact (hfix y (Or.inr (Or.inr (hs3 y hy)))).1 e
        · exact hd2 y e (hs3 y hy)) τ r) ρ',
      mulI W.free R3.freeSlots (R1.factor W) _ (fun y hy τ r => factor_update W R1 y (fun d hd hyd => by
        rcases hR1d d hd y hyd with e | e
        · exact (hfix y (Or.inr (Or.inr (hs3 y hy)))).2 slot e
        · exact (hd1 y e).2 (hs3 y hy)) τ r) ρ']
    apply integrateSlots_congr'
    intro ρ'' hρ''
    have e1 : R1.tree.retimeClocks ρ = R1.tree.retimeClocks ρ'' := by
      apply CompactTree.retime_congr_forkNodes
      intro y hy
      have hyU := hR1t y hy
      rw [hρ'' y (fun e => (hd1 y hyU).2 (hs3 y e)), hρ' y (fun e => (hd1 y hyU).1 (hs2 y e))]
    have e2 : R2.tree.retimeClocks ρ' = R2.tree.retimeClocks ρ'' := by
      apply CompactTree.retime_congr_forkNodes
      intro y hy
      rw [hρ'' y (fun e => hd2 y (hR2t y hy) (hs3 y e))]
    simp only [K, rightTest, Route.factor, List.map_append, List.prod_append, comb_retime, e1, e2]
    ring
  rw [show (fun ρ => R1.factor W ρ * exteriorTest W v slot side P0 f xsL xsV ρ (R1.tree.retimeClocks ρ)) =
    fun ρ => ((routes P0 lL (CompactTree.twig (Sum.inl (none, false)))).map (fun R2 =>
        ((routes P0 lV (CompactTree.twig (Sum.inl (none, true)))).map (fun R3 =>
          integrateSlots W.free (K R2 R3) (R2.freeSlots ++ R3.freeSlots) ρ)).sum)).sum from funext key]
  rw [integrateSlots_sum W.free _ (fun R2 ρ => ((routes P0 lV (CompactTree.twig (Sum.inl (none, true)))).map
      (fun R3 => integrateSlots W.free (K R2 R3) (R2.freeSlots ++ R3.freeSlots) ρ)).sum)
    (fun R2 _ => Regular.sum _ _ (fun R3 _ => (hK R2 R3).integrateSlots W.free _)) R1.freeSlots σ]
  apply sum_map_congr
  intro R2 _
  rw [integrateSlots_sum W.free _ (fun R3 => integrateSlots W.free (K R2 R3) (R2.freeSlots ++ R3.freeSlots))
    (fun R3 _ => (hK R2 R3).integrateSlots W.free _) R1.freeSlots σ]
  apply sum_map_congr
  intro R3 _
  rw [integrateSlots_append]

private theorem run_congr_ordered {X : Type} (w : CompactWeights) (lower : ClockLevel)
    (xs : List X) (T : CompactTree X) (f g : CompactTree X → ℝ) (hT : Deletion.Ordered lower T)
    (h : ∀ U, Deletion.Ordered lower U → f U = g U) : T.run w lower xs f = T.run w lower xs g := by
  induction xs generalizing T with
  | nil => exact h T hT
  | cons x xs ih =>
    simp only [CompactTree.run]
    exact Deletion.choice_order w x lower T hT _ _ (fun U hU => ih U hU)

private theorem productMoment_eq_endpoint {O : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (G : (O → QuantitativePaper.Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O))
    (hT : Deletion.Ordered 0 T) :
    Sites.productMoment D ht G A T = Sites.endpointProductMoment D ht id G A T := by
  have he : CompactShape.realize (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2 = T :=
    CompactShape.realize_shapeOf T
  have ho := Sites.forward 0 T hT
  have key : Sites.endpointProductMoment D ht id G A T = Sites.productMoment D ht G A T := by
    conv_lhs => rw [← he, Sites.endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho,
      CompactShape.mapClocks_id]
    conv_rhs => rw [← he, Sites.productMoment, CompactTree.namedEval_realize]
    rfl
  exact key.symm

private theorem comb_ordered {h : ℕ} (τ : Fin h → ClockLevel) (hmono : Monotone τ)
    (slot : Fin h) (side : Bool) (P : ClockLevel) (hP : ∀ i, τ i ≤ P) (U L V : Tr h)
    (hU : Deletion.Ordered (τ slot) U) (hL : Deletion.Ordered P L) (hV : Deletion.Ordered P V) :
    ∀ (ks : List (Fin h)), ks.Pairwise (· ≤ ·) → ∀ q : ClockLevel, q ≤ P → (∀ i ∈ ks, q ≤ τ i) →
      Deletion.Ordered q (comb τ slot side P ks U L V)
  | [], _, q, hqp, _ => ⟨hqp, hL, hV, trivial⟩
  | i :: ks, hpw, q, hqp, hq => by
    have ⟨hrel, hks⟩ := List.pairwise_cons.mp hpw
    have ih := comb_ordered τ hmono slot side P hP U L V hU hL hV ks hks (τ i) (hP i)
      (fun j hj => hmono (hrel j hj))
    have hc (b : Bool) : Deletion.Ordered (τ i) (sideChild slot side U i b) := by
      unfold sideChild
      split_ifs with hb
      · rw [hb.1]; exact hU
      · trivial
    exact ⟨hq i (List.mem_cons_self ..), hc false, hc true, ih, trivial⟩

mutual
  private theorem ordered_step {X : Type} (σ : Times) (x : X) (u q : ClockLevel)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u q T)
      (ha : s.draw.Allows σ) (ho : Deletion.Ordered (σ q) (T.retimeClocks σ)) :
      Deletion.Ordered (σ q) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork r cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨s', hs', rfl⟩ | rfl | rfl
      · exact ⟨ho.1, ordered_forest_step σ x u r cs hs' ha ho.2⟩
      · exact ⟨ho.1, trivial, ho.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, ho.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem ordered_forest_step {X : Type} (σ : Times) (x : X) (u q : ClockLevel)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u q cs)
      (ha : s.draw.Allows σ) (ho : Deletion.OrderedForest (σ q) (cs.retimeClocks σ)) :
      Deletion.OrderedForest (σ q) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
      · exact ⟨ordered_step σ x u q T hs' ha ho.1, ho.2⟩
      · exact ⟨ho.1, ordered_forest_step σ x u q cs hs' ha ho.2⟩
  termination_by structural cs
end

private theorem ordered_route {X : Type} (σ : Times) {a : ClockLevel}
    {l : List (X × ClockLevel)} {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (ha : R.allowed σ) (ho : Deletion.Ordered (σ a) (T.retimeClocks σ)) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[], T⟩ := by simpa only [routes, List.mem_singleton] using hR
    exact ho
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    simp only [routes, List.mem_flatMap, List.mem_map] at hR
    obtain ⟨s, hs, R', hR', rfl⟩ := hR
    exact ih (R := R') hR' (fun d hd => ha d (List.mem_cons_of_mem _ hd))
      (ordered_step σ x u a T hs (ha _ (List.mem_cons_self ..)) ho)

private theorem foldl_other {h : ℕ} (v t : Fin h → ClockLevel) :
    ∀ (l : List (Fin h)) (σ : Times) (y : ClockLevel), (∀ i ∈ l, v i ≠ y) →
    (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) y = σ y := by
  intro l
  induction l with
  | nil => intro σ y _; rfl
  | cons j l ih =>
    intro σ y hy
    simp only [List.foldl_cons]
    rw [ih _ y (fun i hi => hy i (List.mem_cons_of_mem _ hi)),
      Function.update_of_ne (hy j (List.mem_cons_self ..)).symm]

private theorem foldl_self {h : ℕ} (v t : Fin h → ClockLevel) (hv : Function.Injective v) :
    ∀ (l : List (Fin h)), l.Nodup → ∀ i ∈ l, ∀ (σ : Times),
    (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) (v i) = t i := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons j l ih =>
    intro hnd i hi σ
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [foldl_other v t l _ (v i) (fun k hk e => (List.nodup_cons.mp hnd).1 (by rw [← hv e]; exact hk)),
        Function.update_self]
    · exact ih (List.nodup_cons.mp hnd).2 i hi' _

private theorem foldl_comm {h : ℕ} (v t : Fin h → ClockLevel) :
    ∀ (l : List (Fin h)) (σ : Times) (y r : ClockLevel), (∀ i ∈ l, v i ≠ y) →
    l.foldl (fun τ i => Function.update τ (v i) (t i)) (Function.update σ y r) =
      Function.update (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) y r := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons j l ih =>
    intro σ y r hy
    simp only [List.foldl_cons]
    rw [Function.update_comm (hy j (List.mem_cons_self ..)).symm,
      ih _ y r (fun i hi => hy i (List.mem_cons_of_mem _ hi))]

private theorem panel_facts {h : ℕ} (c : ShortPanel h 2) :
    Function.Injective c.v ∧ (∀ i, c.v i < c.p) ∧ (∀ i, c.v i ≠ 0 ∧ c.v i ≠ 1) ∧ c.p ≠ 0 ∧ c.p ≠ 1 := by
  have ho := c.ordered
  rw [List.pairwise_append] at ho
  obtain ⟨h1, -, h3⟩ := ho
  rw [List.pairwise_ofFn] at h1
  have hint := c.interior
  have hvi : ∀ i, c.v i ∈ Ioo (0 : ClockLevel) 1 := fun i =>
    hint _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hp : c.p ∈ Ioo (0 : ClockLevel) 1 := hint _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨fun i j e => ?_, fun i => h3 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_singleton_self _),
    fun i => ⟨(hvi i).1.ne', (hvi i).2.ne⟩, hp.1.ne', hp.2.ne⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (h1 hl).ne e
  · exact (h1 hl).ne e.symm

private theorem clock_v {h : ℕ} (c : ShortPanel h 2) (t : JointTimes h) (σ : Times) (i : Fin h) :
    c.clock t σ (c.v i) = t.1 i := by
  obtain ⟨hv, hvp, hv01, -, -⟩ := panel_facts c
  unfold ShortPanel.clock
  rw [Function.update_of_ne (hv01 i).2, Function.update_of_ne (hv01 i).1,
    Function.update_of_ne (hvp i).ne, foldl_self c.v t.1 hv _ (List.nodup_finRange h) i (List.mem_finRange i)]

private theorem clock_p {h : ℕ} (c : ShortPanel h 2) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := by
  obtain ⟨-, -, -, hp0, hp1⟩ := panel_facts c
  unfold ShortPanel.clock
  rw [Function.update_of_ne hp1, Function.update_of_ne hp0, Function.update_self]

private theorem clock_zero {h : ℕ} (c : ShortPanel h 2) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne (zero_ne_one), Function.update_self]

private theorem clock_update {h : ℕ} (c : ShortPanel h 2) (t : JointTimes h) (σ : Times) (y r : ClockLevel)
    (hv : ∀ i, c.v i ≠ y) (hp : c.p ≠ y) (h0 : y ≠ 0) (h1 : y ≠ 1) :
    c.clock t (Function.update σ y r) = Function.update (c.clock t σ) y r := by
  unfold ShortPanel.clock
  simp only
  rw [foldl_comm c.v t.1 _ σ y r (fun i _ => hv i), Function.update_comm hp.symm,
    Function.update_comm h0, Function.update_comm h1]

private theorem integrateSlots_comp (ν : Measure ClockLevel) (κ : Times → Times) (F : Times → ℝ) :
    ∀ (s : List ClockLevel) (σ : Times),
    (∀ y ∈ s, ∀ σ' r, κ (Function.update σ' y r) = Function.update (κ σ') y r) →
    integrateSlots ν (fun σ' => F (κ σ')) s σ = integrateSlots ν F s (κ σ) := by
  intro s
  induction s with
  | nil => intro σ _; rfl
  | cons u s ih =>
    intro σ hκ
    simp only [integrateSlots]
    congr 1
    funext r
    rw [ih _ (fun y hy => hκ y (List.mem_cons_of_mem _ hy)), hκ u (List.mem_cons_self ..)]

private theorem jointTree_comb {h : ℕ} (v : Fin h → ClockLevel) (p : ClockLevel) (slot : Fin h) (side : Bool) :
    jointTree (v, p) = comb v slot side p (List.finRange h) (CompactTree.twig (Sum.inl (some slot, side)))
      (CompactTree.twig (Sum.inl (none, false))) (CompactTree.twig (Sum.inl (none, true))) := by
  unfold jointTree jointPast
  simp only
  rw [List.ofFn_eq_map]
  generalize List.finRange h = ks
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    rw [List.map_cons, comb_cons, ← ih]
    have hc : ∀ b, sideChild slot side (CompactTree.twig (Sum.inl (some slot, side))) i b =
        CompactTree.twig (Sum.inl (some i, b)) := by
      intro b
      unfold sideChild
      split_ifs with hb
      · obtain ⟨rfl, rfl⟩ := hb; rfl
      · rfl
    rw [hc, hc]
    rfl

private theorem cc_labels_inr {h : ℕ} (slot : Fin h) (side : Bool) (U : Tr h) (i : Fin h) (b : Bool)
    (k : ℕ × Bool) : (Sum.inr k : Name (JointName h)) ∈ (sideChild slot side U i b).labels ↔
      (i = slot ∧ b = side) ∧ (Sum.inr k : Name (JointName h)) ∈ U.labels := by
  unfold sideChild
  split_ifs with hb
  · simp [hb]
  · simp [hb, CompactTree.twig, CompactTree.labels]

private theorem comb_labels_inr {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool)
    (P0 : ClockLevel) (U L V : Tr h) (k : ℕ × Bool) :
    ∀ ks : List (Fin h), (Sum.inr k : Name (JointName h)) ∈ (comb v slot side P0 ks U L V).labels ↔
      (slot ∈ ks ∧ (Sum.inr k : Name (JointName h)) ∈ U.labels) ∨
        (Sum.inr k : Name (JointName h)) ∈ L.labels ∨ (Sum.inr k : Name (JointName h)) ∈ V.labels := by
  intro ks
  induction ks with
  | nil => simp [comb_nil, CompactTree.labels, CompactTree.forestLabels]
  | cons i ks ih =>
    rw [comb_cons]
    cases side <;> simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add,
      cc_labels_inr, ih, List.mem_cons, add_zero] <;> simp <;> tauto

private theorem comb_shared {h : ℕ} (v : Fin h → ClockLevel) (slot : Fin h) (side : Bool) (P0 : ClockLevel)
    (U L V : Tr h) (y1 y2 : ℕ × Bool)
    (H : ((Sum.inr y1 : Name (JointName h)) ∈ U.labels ∧ (Sum.inr y1 : Name (JointName h)) ∉ L.labels ∧
          (Sum.inr y1 : Name (JointName h)) ∉ V.labels ∧ (Sum.inr y2 : Name (JointName h)) ∉ U.labels ∧
          ((Sum.inr y2 : Name (JointName h)) ∈ L.labels ∨ (Sum.inr y2 : Name (JointName h)) ∈ V.labels)) ∨
      ((Sum.inr y2 : Name (JointName h)) ∈ U.labels ∧ (Sum.inr y2 : Name (JointName h)) ∉ L.labels ∧
          (Sum.inr y2 : Name (JointName h)) ∉ V.labels ∧ (Sum.inr y1 : Name (JointName h)) ∉ U.labels ∧
          ((Sum.inr y1 : Name (JointName h)) ∈ L.labels ∨ (Sum.inr y1 : Name (JointName h)) ∈ V.labels))) :
    ∀ ks : List (Fin h), ks.Nodup → slot ∈ ks →
      (comb v slot side P0 ks U L V).sharedLevel (Sum.inr y1) (Sum.inr y2) = v slot ∧
      ¬ (comb v slot side P0 ks U L V).shareLeaf (Sum.inr y1) (Sum.inr y2) := by
  have notboth_out : ∀ ks, slot ∉ ks →
      ¬ ((Sum.inr y1 : Name (JointName h)) ∈ (comb v slot side P0 ks U L V).labels ∧
        (Sum.inr y2 : Name (JointName h)) ∈ (comb v slot side P0 ks U L V).labels) := by
    intro ks hk ⟨h1, h2⟩
    rw [comb_labels_inr] at h1 h2
    rcases H with ⟨-, n1, n2, -, -⟩ | ⟨-, n1, n2, -, -⟩
    · rcases h1 with ⟨hk', -⟩ | e | e
      · exact hk hk'
      · exact n1 e
      · exact n2 e
    · rcases h2 with ⟨hk', -⟩ | e | e
      · exact hk hk'
      · exact n1 e
      · exact n2 e
  have both_in : ∀ ks, slot ∈ ks →
      (Sum.inr y1 : Name (JointName h)) ∈ (comb v slot side P0 ks U L V).labels ∧
        (Sum.inr y2 : Name (JointName h)) ∈ (comb v slot side P0 ks U L V).labels := by
    intro ks hk
    rw [comb_labels_inr, comb_labels_inr]
    rcases H with ⟨m1, -, -, -, m2⟩ | ⟨m1, -, -, -, m2⟩
    · exact ⟨Or.inl ⟨hk, m1⟩, Or.inr m2⟩
    · exact ⟨Or.inr m2, Or.inl ⟨hk, m1⟩⟩
  have notboth_cc : ∀ i b, ¬ ((Sum.inr y1 : Name (JointName h)) ∈ (sideChild slot side U i b).labels ∧
      (Sum.inr y2 : Name (JointName h)) ∈ (sideChild slot side U i b).labels) := by
    intro i b ⟨h1, h2⟩
    rw [cc_labels_inr] at h1 h2
    rcases H with ⟨-, -, -, n, -⟩ | ⟨-, -, -, n, -⟩
    · exact n h2.2
    · exact n h1.2
  have hsl1 : ∀ i b, ¬ (sideChild slot side U i b).shareLeaf (Sum.inr y1) (Sum.inr y2) := fun i b hs =>
    notboth_cc i b (SKSharp.Scalar.shareLeaf_mem_labels _ _ _ hs)
  intro ks
  induction ks with
  | nil => intro _ hs; simp at hs
  | cons i ks ih =>
    intro hnd hs
    rw [comb_cons]
    constructor
    · simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest]
      split_ifs with h1 h2 h3
      · exact absurd h1 (notboth_cc i false)
      · exact absurd h2 (notboth_cc i true)
      · have hk : slot ∈ ks := by
          by_contra hk
          exact notboth_out ks hk h3
        have hi : i ≠ slot := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hk)
        exact (ih (List.nodup_cons.mp hnd).2 hk).1
      · by_contra hne
        have hi : i ≠ slot := fun e => hne (e ▸ rfl)
        have hk : slot ∈ ks := (List.mem_cons.mp hs).resolve_left (Ne.symm hi)
        exact h3 (both_in ks hk)
    · simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest]
      rintro (hh | hh | hh | hh)
      · exact hsl1 _ _ hh
      · exact hsl1 _ _ hh
      · by_cases hk : slot ∈ ks
        · exact (ih (List.nodup_cons.mp hnd).2 hk).2 hh
        · exact notboth_out ks hk (SKSharp.Scalar.shareLeaf_mem_labels _ _ _ hh)
      · exact hh

private theorem names_facts {h : ℕ} (i j : ℕ) (hij : i ≠ j) (slot : Fin h) (side swap ex ey : Bool)
    (u1 u2 u3 u4 : ClockLevel) (tU tL tV : Multiset (Name (JointName h)))
    (tags : List (Name (JointName h) × ClockLevel))
    (htU : tU = Sum.inl (some slot, side) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (htL : tL = (if swap then mark j (!ey) else mark i (!ex)) ::ₘ Sum.inl (none, false) ::ₘ 0)
    (htV : tV = (if swap then mark i (!ex) else mark j (!ey)) ::ₘ Sum.inl (none, true) ::ₘ 0)
    (htags : tags = [(mark i false, u1), (mark i true, u2), (mark j false, u3), (mark j true, u4)]) :
    ((selectTags tU tags).map Prod.fst = [mark i ex, mark j ey]) ∧
    ((selectTags tL tags).map Prod.fst = [if swap then mark j (!ey) else mark i (!ex)]) ∧
    ((selectTags tV tags).map Prod.fst = [if swap then mark i (!ex) else mark j (!ey)]) ∧
    (∀ z ∈ tags, z.1 ∈ tU ∨ z.1 ∈ tL ∨ z.1 ∈ tV) ∧
    (∀ y, y ∈ tU → y ∉ tL) ∧ (∀ y, y ∈ tU → y ∉ tV) ∧ (∀ y, y ∈ tL → y ∉ tV) ∧
    (∀ m, m = i ∨ m = j →
      (((Sum.inr (m, false) : Name (JointName h)) ∈ tU ∧ (Sum.inr (m, false) : Name (JointName h)) ∉ tL ∧
          (Sum.inr (m, false) : Name (JointName h)) ∉ tV ∧ (Sum.inr (m, true) : Name (JointName h)) ∉ tU ∧
          ((Sum.inr (m, true) : Name (JointName h)) ∈ tL ∨ (Sum.inr (m, true) : Name (JointName h)) ∈ tV)) ∨
        ((Sum.inr (m, true) : Name (JointName h)) ∈ tU ∧ (Sum.inr (m, true) : Name (JointName h)) ∉ tL ∧
          (Sum.inr (m, true) : Name (JointName h)) ∉ tV ∧ (Sum.inr (m, false) : Name (JointName h)) ∉ tU ∧
          ((Sum.inr (m, false) : Name (JointName h)) ∈ tL ∨ (Sum.inr (m, false) : Name (JointName h)) ∈ tV)))) := by
  subst htU htL htV htags
  have hji : j ≠ i := Ne.symm hij
  cases swap <;> cases ex <;> cases ey <;>
    simp [selectTags, mark, hij, hji, or_imp, forall_and]

private theorem tags_four {h : ℕ} (c : ShortPanel h 2) (i j : ℕ)
    (ho : c.tags.map Prod.fst = marks i ++ marks j) :
    ∃ u1 u2 u3 u4 : ClockLevel, c.tags =
      [(mark i false, u1), (mark i true, u2), (mark j false, u3), (mark j true, u4)] := by
  simp only [marks, List.cons_append, List.nil_append] at ho
  rcases hct : c.tags with _ | ⟨⟨n1, u1⟩, _ | ⟨⟨n2, u2⟩, _ | ⟨⟨n3, u3⟩, _ | ⟨⟨n4, u4⟩, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    rw [hct] at ho <;> simp at ho
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
  exact ⟨u1, u2, u3, u4, rfl⟩

private theorem mem_map_snd_inj {α : Type} {l : List (α × ClockLevel)} (hn : (l.map Prod.snd).Nodup)
    {z1 z2 : α × ClockLevel} (h1 : z1 ∈ l) (h2 : z2 ∈ l) (he : z1.2 = z2.2) : z1 = z2 :=
  List.inj_on_of_nodup_map hn h1 h2 he

private theorem mem_selectTags {h : ℕ} {t : Multiset (Name (JointName h))}
    {l : List (Name (JointName h) × ClockLevel)} {z : Name (JointName h) × ClockLevel} :
    z ∈ selectTags t l ↔ z ∈ l ∧ z.1 ∈ t := by
  simp [selectTags]

private theorem selected_clocks_disjoint {h : ℕ} {l : List (Name (JointName h) × ClockLevel)}
    (hn : (l.map Prod.snd).Nodup) {A B : Multiset (Name (JointName h))}
    (hab : ∀ y ∈ A, y ∉ B) : ∀ q ∈ (selectTags A l).map Prod.snd, q ∉ (selectTags B l).map Prod.snd := by
  intro q hqa hqb
  obtain ⟨a, ha, ea⟩ := List.mem_map.mp hqa
  obtain ⟨b, hb, eb⟩ := List.mem_map.mp hqb
  obtain ⟨hal, haA⟩ := mem_selectTags.mp ha
  obtain ⟨hbl, hbB⟩ := mem_selectTags.mp hb
  obtain rfl := mem_map_snd_inj hn hal hbl (ea.trans eb.symm)
  exact hab a.1 haA hbB

private theorem selected_unused {h : ℕ} (l : List (Name (JointName h) × ClockLevel))
    (hn : (l.map Prod.snd).Nodup) (t : Multiset (Name (JointName h))) (q : ClockLevel)
    (x : Name (JointName h)) (hq : ∀ z ∈ l, z.2 ≠ q) :
    Unused q (CompactTree.twig x) (selectTags t l) := by
  have hsub : (selectTags t l).Sublist l := List.filter_sublist
  refine ⟨(hsub.map _).nodup hn, fun z hz => ⟨hq z (mem_selectTags.mp hz).1, ?_⟩⟩
  simp [twig_forkNodes]

private theorem disjoint_route_slots {X : Type} {a b c : ClockLevel}
    {xs ys zs : List (X × ClockLevel)} {U L V : CompactTree X} {r s t : Route X}
    (hu : Unused a U xs) (hl : Unused b L ys) (hv : Unused c V zs)
    (hr : r ∈ routes a xs U) (hs : s ∈ routes b ys L) (ht : t ∈ routes c zs V)
    (hxy : ∀ q ∈ xs.map Prod.snd, q ∉ ys.map Prod.snd)
    (hxz : ∀ q ∈ xs.map Prod.snd, q ∉ zs.map Prod.snd)
    (hyz : ∀ q ∈ ys.map Prod.snd, q ∉ zs.map Prod.snd) :
    (r.freeSlots ++ (s.freeSlots ++ t.freeSlots)).Nodup := by
  refine List.nodup_append'.mpr ⟨freeSlots_unique hu hr, ?_, ?_⟩
  · exact List.nodup_append'.mpr ⟨freeSlots_unique hl hs, freeSlots_unique hv ht,
      fun q hqs hqt => hyz q ((freeSlots_sub hs).subset hqs) ((freeSlots_sub ht).subset hqt)⟩
  · intro q hqr hq
    have hqx := (freeSlots_sub hr).subset hqr
    exact (List.mem_append.mp hq).elim
      (fun e => hxy q hqx ((freeSlots_sub hs).subset e))
      (fun e => hxz q hqx ((freeSlots_sub ht).subset e))

private def physicalPayoff {s : ShortScope} {n h : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (G : JointTest h x.D.N) (T : Tr h) : ℝ :=
  Sites.scalarFactor f.Q x.D.profile.val (Sites.pair (none, false) (none, true)) (Finset.range 2) T *
    Sites.productMoment x.D f.ht.1 G (Finset.range 2) T

private def exteriorChoices {h : ℕ} (W : CompactWeights) (A : Twig.Arm h)
    (τ : Fin h → ClockLevel) (P : ClockLevel) (payoff : Tr h → ℝ) : ℝ :=
  (CompactTree.twig A.old).run W (τ A.slot) [A.x, A.y] fun U =>
    (CompactTree.twig (Sum.inl (none, false))).choose W A.left P fun L =>
      (CompactTree.twig (Sum.inl (none, true))).choose W A.right P fun V =>
        payoff (comb τ A.slot A.side P (List.finRange h) U L V)

set_option maxHeartbeats 1000000 in
private theorem family_eq_exterior {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) {h : ℕ} (d : ShortShiftDiagram h) (l : ShortShiftFlags h)
    (τ : Fin h → ClockLevel) (P : ClockLevel) (G : JointTest h x.D.N)
    (hτ : Monotone τ) (hP : ∀ i, τ i ≤ P) :
    (d.c.rs.map fun R => if d.live R ∧ d.same l R then d.c.term f R (τ, P) G else 0).sum =
      exteriorChoices (CompactWeights.ofFree x.D.s (freeMeasure x.D)) (d.arm l) τ P
        (physicalPayoff f G) := by
  obtain ⟨slot, side, swap, ex, ey⟩ := l
  let A := d.arm (slot, side, swap, ex, ey)

  have hfin : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    exact QuantitativeFollowup.parisiFreeMeasure_finite x.D.profile.val x.D.s
  set W := CompactWeights.ofFree x.D.s (freeMeasure x.D) with hW
  have : IsFiniteMeasure W.free := hfin
  have hw := CompactWeights.ofFree_bounded x.D.s (freeMeasure x.D)
  have hWL := CompactWeights.ofFree_left_measurable x.D.s (freeMeasure x.D)
  have hWR := CompactWeights.ofFree_right_measurable x.D.s (freeMeasure x.D)

  set g' : Tr h → ℝ := Sites.endpointCubicTest x.D f.ht.1 f.Q id G
    (Sites.pair (none, false) (none, true)) (Finset.range 2) with hg'
  obtain ⟨CG, hCG, hGb⟩ := Sites.finite_bound G
  have hg'm : TreeTestMeasurable (fun _ : Unit => g') :=
    Sites.endpointCubicTest_measurable x.D f.ht.1 f.Q id measurable_id (fun _ : Unit => G)
      (fun _ => measurable_const) _ (fun z => (Sites.pair_abs _ _ z).le) _
  have hg'b : ∀ T, ‖g' T‖ ≤ Sites.cumulantBound (Finset.range 2) * (CG * 2 ^ (Finset.range 2).card) :=
    fun T => Sites.endpointCubicTest_bound x.D f.ht.1 f.Q id zero_le_two hCG (fun _ hh => hh) G hGb _
      (fun z => (Sites.pair_abs _ _ z).le) _ T
  have hCg : 0 ≤ Sites.cumulantBound (Finset.range 2) * (CG * 2 ^ (Finset.range 2).card) :=
    (norm_nonneg _).trans (hg'b (CompactTree.leaf 0))
  have hgg (T : Tr h) (hT : Deletion.Ordered 0 T) : physicalPayoff f G T = g' T := by
    unfold physicalPayoff g' Sites.endpointCubicTest
    rw [productMoment_eq_endpoint _ _ _ _ _ hT]
  have hRHS : exteriorChoices W A τ P (physicalPayoff f G) = exteriorChoices W A τ P g' := by
    unfold exteriorChoices
    apply run_congr_ordered W _ _ _ _ _ (by trivial)
    intro U hU
    apply Deletion.choice_order W _ P _ (by trivial)
    intro L hL
    apply Deletion.choice_order W _ P _ (by trivial)
    intro V hV
    exact hgg _ (comb_ordered τ hτ slot side P hP U L V hU hL hV (List.finRange h)
      ((List.pairwise_lt_finRange h).imp le_of_lt) 0 zero_le (fun _ _ => zero_le))
  change _ = exteriorChoices W A τ P (physicalPayoff f G)
  rw [hRHS]

  set c := d.c with hc
  obtain ⟨hvinj, hvp, hv01, hp0, hp1⟩ := panel_facts c
  obtain ⟨u1, u2, u3, u4, htags⟩ := tags_four c d.i d.j d.order
  have hij := d.distinct
  set tU : Multiset (Name (JointName h)) := Sum.inl (some slot, side) ::ₘ mark d.i ex ::ₘ mark d.j ey ::ₘ 0
    with htU
  set tL : Multiset (Name (JointName h)) :=
    (if swap then mark d.j (!ey) else mark d.i (!ex)) ::ₘ Sum.inl (none, false) ::ₘ 0 with htL
  set tV : Multiset (Name (JointName h)) :=
    (if swap then mark d.i (!ex) else mark d.j (!ey)) ::ₘ Sum.inl (none, true) ::ₘ 0 with htV
  obtain ⟨nU, nL, nV, ncov, dUL, dUV, dLV, nH⟩ :=
    names_facts d.i d.j hij slot side swap ex ey u1 u2 u3 u4 tU tL tV c.tags htU htL htV htags
  set T0 := comb c.v slot side c.p (List.finRange h) (CompactTree.twig (Sum.inl (some slot, side)))
    (CompactTree.twig (Sum.inl (none, false))) (CompactTree.twig (Sum.inl (none, true))) with hT0
  have hJ : jointTree (c.v, c.p) = T0 := jointTree_comb c.v c.p slot side
  have hfr : Unused 0 T0 c.tags := by rw [← hJ]; exact c.valid.fresh
  have hnode (y : ClockLevel) (hy : y ∈ List.ofFn c.v ++ [c.p]) : y ∈ T0.forkNodes := by
    rw [← hJ, jointTree, comb_forks, jointPast, List.map_ofFn]
    change y ∈ List.ofFn c.v ∨ y = c.p
    simpa only [List.mem_append, List.mem_singleton] using hy
  have hslot (z : Name (JointName h) × ClockLevel) (hz : z ∈ c.tags) :
      z.2 ≠ 0 ∧ z.2 ≠ 1 ∧ z.2 ≠ c.p ∧ ∀ i, z.2 ≠ c.v i := by
    obtain ⟨hz0, hzT⟩ := hfr.2 z hz
    exact ⟨hz0, c.valid.slots_top z hz,
      fun e => hzT (hnode _ (List.mem_append_right _ (List.mem_singleton.mpr e))),
      fun i e => hzT (hnode _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, e.symm⟩)))⟩
  have hmark : ∀ z ∈ c.tags, ∀ o, z.1 ≠ Sum.inl o := by
    rw [htags]
    intro z hz o
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [mark]
  set σs := c.clock (τ, P) id with hσs
  have hcv (σ : Times) : (fun i => c.clock (τ, P) σ (c.v i)) = τ :=
    funext fun i => clock_v c (τ, P) σ i
  have hcp (σ : Times) : c.clock (τ, P) σ c.p = P := clock_p c (τ, P) σ
  have hcz (σ : Times) : c.clock (τ, P) σ 0 = 0 := clock_zero c (τ, P) σ
  let Φ := integratedRoute W g' σs
  have hsames (R : ShortRoute h) :
      d.same (slot, side, swap, ex, ey) R ↔ FinalShape c.v slot side c.p tU tL tV R.tree := by
    change (∃ U L V : Tr h, U.labels = tU ∧ L.labels = tL ∧ V.labels = tV ∧
      R.tree = comb c.v slot side c.p (List.finRange h) U L V) ↔ _
    unfold FinalShape
    constructor <;> rintro ⟨U, L, V, h1, h2, h3, h4⟩
    · exact ⟨U, L, V, h4, h1, h2, h3⟩
    · exact ⟨U, L, V, h2, h3, h4, h1⟩
  have hoff (R : ShortRoute h) (hF : FinalShape c.v slot side c.p tU tL tV R.tree) :
      Sites.OffPair R.tree c.p (Finset.range 2) := by
    obtain ⟨U, L, V, htree, hU, hL, hV⟩ := hF
    intro m hm
    rw [d.pool] at hm
    have hm' : m = d.i ∨ m = d.j := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hn := nH m hm'
    rw [← hU, ← hL, ← hV] at hn
    obtain ⟨he, hleaf⟩ := comb_shared c.v slot side c.p U L V (m, false) (m, true)
      hn (List.finRange h) (List.nodup_finRange h) (List.mem_finRange slot)
    rw [htree]
    exact ⟨hleaf, he.trans_ne (hvp slot).ne⟩
  have hterm (R : ShortRoute h) (hR : R ∈ c.rs) : c.term f R (τ, P) G = Φ R.draws R.tree := by
    have hR' : R ∈ routes 0 c.tags T0 := by rw [← hJ]; exact hR
    have hinit (σ : Times) : Deletion.Ordered (c.clock (τ, P) σ 0) (T0.retimeClocks (c.clock (τ, P) σ)) := by
      rw [hT0, comb_retime, hcv, hcp, hcz]
      simp only [CompactTree.retimeTwig]
      exact comb_ordered τ hτ slot side P hP _ _ _ (by trivial) (by trivial) (by trivial)
        (List.finRange h) ((List.pairwise_lt_finRange h).imp le_of_lt) 0 zero_le (fun _ _ => zero_le)
    have hpoint (σ : Times) :
        c.coeff f R (τ, P) σ * c.phys f R (τ, P) G σ =
          R.factor W (c.clock (τ, P) σ) * g' (R.tree.retimeClocks (c.clock (τ, P) σ)) := by
      let ρ := c.clock (τ, P) σ
      change (R.factor W ρ * Sites.scalarFactor f.Q x.D.profile.val
        (Sites.pair (none, false) (none, true)) (Finset.range 2) (R.tree.retimeClocks ρ)) *
          Sites.productMoment x.D f.ht.1 G (Finset.range 2) (R.tree.retimeClocks ρ) = _
      by_cases ha : R.allowed ρ
      · have hord := ordered_route ρ hR' ha (hinit σ)
        change Deletion.Ordered (c.clock (τ, P) σ 0) (R.tree.retimeClocks ρ) at hord
        rw [hcz] at hord
        rw [mul_assoc]
        exact congrArg (R.factor W ρ * ·) (hgg _ hord)
      · rw [R.factor_eq W ρ, ite_f ha, zero_mul, zero_mul, zero_mul]
    have hupdate (y : ClockLevel) (hy : y ∈ R.freeSlots) (σ : Times) (r : ClockLevel) :
        c.clock (τ, P) (Function.update σ y r) = Function.update (c.clock (τ, P) σ) y r := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hy)
      obtain ⟨h0, h1, hp, hv⟩ := hslot z hz
      exact clock_update c (τ, P) σ z.2 r (fun i => (hv i).symm) hp.symm h0 h1
    unfold ShortPanel.term
    rw [funext hpoint]
    exact (integrateSlots_comp W.free (c.clock (τ, P))
      (fun ρ => R.factor W ρ * g' (R.tree.retimeClocks ρ)) _ id hupdate).trans
      (integratedRoute_eq W hw hWL hWR g' hg'm hCg hg'b σs R.draws R.tree R.freeSlots
        (freeSlots_unique hfr hR') (List.Perm.refl _)).symm
  have hsum :
      (c.rs.map (fun R => if d.live R ∧ d.same (slot, side, swap, ex, ey) R then c.term f R (τ, P) G else 0)).sum =
        ((routes 0 c.tags T0).map (fun R => if FinalShape c.v slot side c.p tU tL tV R.tree then
          Φ R.draws R.tree else 0)).sum := by
    rw [← hJ]
    apply sum_map_congr
    intro R hR
    rw [hsames]
    by_cases hF : FinalShape c.v slot side c.p tU tL tV R.tree
    · rw [ite_t hF, ite_t ⟨⟨hR, hoff R hF⟩, hF⟩, hterm R hR]
    · rw [ite_f hF, ite_f (fun ha => hF ha.2)]
  let old : Name (JointName h) := Sum.inl (some slot, side)
  let left : Name (JointName h) := Sum.inl (none, false)
  let right : Name (JointName h) := Sum.inl (none, true)
  let lU := selectTags tU c.tags
  let lL := selectTags tL c.tags
  let lV := selectTags tV c.tags
  have hgen : ((routes 0 c.tags T0).map (fun R => if FinalShape c.v slot side c.p tU tL tV R.tree then
        Φ R.draws R.tree else 0)).sum =
      sumChildRoutes c.v slot side c.p Φ lU lL lV (CompactTree.twig old) (CompactTree.twig left)
        (CompactTree.twig right) [] := by
    simpa only [List.nil_append] using
      (sum_assigned_routes c.v slot side c.p 0 tU tL tV
        (show old ∈ tU by simp [old, htU]) (show left ∈ tL by simp [left, htL])
        (show right ∈ tV by simp [right, htV]) dUL dUV dLV Φ
        (integratedRoute_perm W g' σs) c.tags (CompactTree.twig old) (CompactTree.twig left)
        (CompactTree.twig right) [] hmark ncov
        (by rw [nU, htU, twig_labels, Multiset.cons_add, zero_add]; rfl)
        (by rw [nL, htL, twig_labels, Multiset.cons_add, zero_add]
            exact Multiset.cons_swap left (if swap then mark d.j (!ey) else mark d.i (!ex)) 0)
        (by rw [nV, htV, twig_labels, Multiset.cons_add, zero_add]
            exact Multiset.cons_swap right (if swap then mark d.i (!ex) else mark d.j (!ey)) 0))
  rw [hsum, hgen]
  have hdUL := selected_clocks_disjoint hfr.1 dUL
  have hdUV := selected_clocks_disjoint hfr.1 dUV
  have hdLV := selected_clocks_disjoint hfr.1 dLV
  have huU : Unused (c.v slot) (CompactTree.twig old) lU :=
    selected_unused c.tags hfr.1 tU _ old (fun z hz => (hslot z hz).2.2.2 slot)
  have huL : Unused c.p (CompactTree.twig left) lL :=
    selected_unused c.tags hfr.1 tL _ left (fun z hz => (hslot z hz).2.2.1)
  have huV : Unused c.p (CompactTree.twig right) lV :=
    selected_unused c.tags hfr.1 tV _ right (fun z hz => (hslot z hz).2.2.1)
  have hfix (t : Multiset (Name (JointName h))) (y : ClockLevel) (hy : y ∈ (selectTags t c.tags).map Prod.snd) :
      y ≠ c.p ∧ ∀ i, y ≠ c.v i := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (hslot z (mem_selectTags.mp hz).1).2.2
  have hexpand := expand_child_runs W hw hWL hWR c.v slot side c.p g' hg'm hCg hg'b lU lL lV
    huU huL huV (fun q hq => ⟨hdUL q hq, hdUV q hq⟩) hdLV
    (fun q hq => hq.elim (hfix tU q) (fun e => e.elim (hfix tL q) (hfix tV q))) σs
  have hrun : (CompactTree.twig old).run W (σs (c.v slot)) (lU.map Prod.fst)
        (exteriorTest W c.v slot side c.p g' (lL.map Prod.fst) (lV.map Prod.fst) σs) =
      exteriorChoices W A τ P g' := by
    unfold exteriorChoices exteriorTest leftTest rightTest
    rw [show σs (c.v slot) = τ slot from clock_v c (τ, P) id slot,
      show σs c.p = P from hcp id, show (fun i => σs (c.v i)) = τ from hcv id]
    rw [show lU.map Prod.fst = _ from nU, show lL.map Prod.fst = _ from nL,
      show lV.map Prod.fst = _ from nV]
    rfl
  rw [← hrun, hexpand]
  unfold sumChildRoutes
  apply sum_map_congr
  intro r hr
  apply sum_map_congr
  intro s hs
  apply sum_map_congr
  intro t ht
  rw [List.nil_append]
  exact integratedRoute_eq W hw hWL hWR g' hg'm hCg hg'b σs _ _ _
    (disjoint_route_slots huU huL huV hr hs ht hdUL hdUV hdLV) (by
      simp only [Route.freeSlots, List.flatMap_append, List.Perm.refl])

public theorem ShortShiftExt : SKSharp.ShortShiftExtStatement := by
  intro Z _ s a
  refine Eventually.of_forall fun k => Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hLocal
  change u.ExteriorRows f w
  intro d l b
  obtain ⟨_, hStage, _⟩ := hLocal
  obtain ⟨_, _, hae⟩ := hStage
  filter_upwards [hae] with z hz
  have horder := (hz.2.2.2.2.2.2.2 b).1
  change (List.ofFn (u.past w z) ++ [u.p w.length b z]).Pairwise (· ≤ ·) at horder
  rw [List.pairwise_append, List.pairwise_ofFn] at horder
  apply family_eq_exterior f d l (u.past w z) (u.p w.length b z) (u.centered f w z)
  · intro i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact horder.1 hlt
    · exact le_rfl
  · intro i
    exact horder.2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_singleton_self _)

end
end SKSharp.Short.Proofs
