module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Multiset
open scoped Classical
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
  Scalar UpperFlank SKUpper QuantitativePaper QuantitativeFollowup

noncomputable section

set_option maxHeartbeats 800000

private def armsTree {X : Type} (q p : Level) (side : Bool) (T : Fin 4 → CompactTree X) :
    CompactTree X :=
  .fork q (.cons (T (if side then 1 else 0)) (.cons (T (if side then 0 else 1))
    (.cons (.fork p (.cons (T 2) (.cons (T 3) .nil))) .nil)))

mutual
  private def Fits {I X : Type} (D : Level → Level → Prop)
      (G : I → Multiset X → Prop) : CompactTree I → CompactTree X → Prop
    | .leaf A, T => ∃ i ∈ A, G i T.labels
    | .fork p A, .fork q T => D p q ∧ FitsForest D G A T
    | .fork _ _, .leaf _ => False
  private def FitsForest {I X : Type} (D : Level → Level → Prop)
      (G : I → Multiset X → Prop) : CompactForest I → CompactForest X → Prop
    | .nil, .nil => True
    | .cons A B, .cons T U => Fits D G A T ∧ FitsForest D G B U
    | _, _ => False
end

private abbrev patternTree (q p : Level) (side : Bool) :=
  armsTree q p side (fun i : Fin 4 => CompactTree.twig i)

private theorem fits_arms {X : Type} (D : Level → Level → Prop)
    (G : Fin 4 → Multiset X → Prop) (q p r s : Level) (b : Bool)
    (T : Fin 4 → CompactTree X) :
    Fits D G (patternTree q p b) (armsTree r s b T) ↔
      D q r ∧ D p s ∧ ∀ i, G i (T i).labels := by
  cases b <;> simp only [patternTree, armsTree, Bool.false_eq_true, ↓reduceIte,
    Fits, FitsForest, CompactTree.twig, Multiset.mem_cons, Multiset.notMem_zero, or_false,
    exists_eq_left, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true] <;> tauto

mutual
  private inductive Grows {X : Type} (x : X) : CompactTree X → CompactTree X → Prop
    | stay (A : Multiset X) : Grows x (.leaf A) (.leaf (x ::ₘ A))
    | join (p : Level) (cs : CompactForest X) : Grows x (.fork p cs) (.fork p (.cons (.twig x) cs))
    | birth (r : Level) (T : CompactTree X) : Grows x T (branchAt r x T)
    | fork (p : Level) {A B : CompactForest X} : GrowsForest x A B → Grows x (.fork p A) (.fork p B)
  private inductive GrowsForest {X : Type} (x : X) : CompactForest X → CompactForest X → Prop
    | head {T U : CompactTree X} (A : CompactForest X) : Grows x T U →
        GrowsForest x (.cons T A) (.cons U A)
    | tail (T : CompactTree X) {A B : CompactForest X} : GrowsForest x A B →
        GrowsForest x (.cons T A) (.cons T B)
end

mutual
  private theorem grows_labels {X : Type} {x : X} {T U : CompactTree X} (h : Grows x T U) :
      U.labels = x ::ₘ T.labels := by
    cases h with
    | stay => rfl
    | join => simp [labels, forestLabels, CompactTree.twig]
    | birth => simp [branchAt, labels, forestLabels, CompactTree.twig, add_comm]
    | fork _ h => exact growsForest_labels h
  termination_by structural T
  private theorem growsForest_labels {X : Type} {x : X} {T U : CompactForest X}
      (h : GrowsForest x T U) :
      forestLabels U = x ::ₘ forestLabels T := by
    cases h with
    | head _ h => simp only [forestLabels, grows_labels h, cons_add]
    | tail _ h => simp only [forestLabels, growsForest_labels h, add_cons]
  termination_by structural T
end

private theorem twig_rejects {I X : Type} {D : Level → Level → Prop}
    {G : I → Multiset X → Prop} {x : X} (h : ∀ i, ¬G i (x ::ₘ 0))
    (A : CompactTree I) : ¬Fits D G A (.twig x) := by
  cases A with
  | leaf B => exact fun ⟨i, _, hi⟩ => h i hi
  | fork => exact id

mutual
  private theorem fits_before {I X : Type} {G : I → Multiset X → Prop}
      {D : Level → Level → Prop} {x : X} (h₁ : ∀ i, ¬G i (x ::ₘ 0))
      (h₂ : ∀ i M, G i (x ::ₘ M) → G i M)
      {T U : CompactTree X} (h : Grows x T U) (A : CompactTree I)
      (hu : Fits (fun _ _ => True) G A U) :
      Fits D G A U ↔ Fits D G A T := by
    cases A with
    | leaf B =>
      simp only [Fits, grows_labels h] at hu ⊢
      obtain ⟨i, hi, hg⟩ := hu
      exact iff_of_true ⟨i, hi, hg⟩ ⟨i, hi, h₂ i _ hg⟩
    | fork p B =>
      cases h with
      | stay => exact False.elim hu
      | join q cs =>
        cases B with
        | nil => exact False.elim hu.2
        | cons A B => exact False.elim (twig_rejects h₁ A hu.2.1)
      | birth r T =>
        cases B with
        | nil => exact False.elim hu.2
        | cons A B =>
          cases B with
          | nil => exact False.elim hu.2.2
          | cons A B => exact False.elim (twig_rejects h₁ A hu.2.2.1)
      | fork q h =>
        exact and_congr_right' (fitsForest_before h₁ h₂ h B hu.2)
  termination_by structural A
  private theorem fitsForest_before {I X : Type} {G : I → Multiset X → Prop}
      {D : Level → Level → Prop} {x : X} (h₁ : ∀ i, ¬G i (x ::ₘ 0))
      (h₂ : ∀ i M, G i (x ::ₘ M) → G i M)
      {T U : CompactForest X} (h : GrowsForest x T U) (A : CompactForest I)
      (hu : FitsForest (fun _ _ => True) G A U) :
      FitsForest D G A U ↔ FitsForest D G A T := by
    cases h with
    | head B h =>
      cases A with
      | nil => exact False.elim hu
      | cons A As => exact and_congr_left' (fits_before h₁ h₂ h A hu.1)
    | tail T h =>
      cases A with
      | nil => exact False.elim hu
      | cons A As => exact and_congr_right' (fitsForest_before h₁ h₂ h As hu.2)
  termination_by structural A
end

mutual
  private theorem step_grows {X : Type} (x : X) (u a : Level) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T) : Grows x T s.result := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact .stay A
      · exact .birth u _
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · exact .fork p (forestStep_grows x u p cs hd)
      · exact .join p cs
      · exact .birth u _
  termination_by structural T
  private theorem forestStep_grows {X : Type} (x : X) (u a : Level) (T : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a T) : GrowsForest x T s.result := by
    cases T with
    | nil => simp [forestSteps] at hs
    | cons T Ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact .head Ts (step_grows x u a T hd)
      · exact .tail T (forestStep_grows x u a Ts hd)
  termination_by structural T
end

private theorem fits_route {I X : Type} {D : Level → Level → Prop} {G : I → Multiset X → Prop}
    (A : CompactTree I) (a : Level) (xs : List (X × Level)) (T : CompactTree X)
    (h₁ : ∀ z ∈ xs, ∀ i, ¬G i (z.1 ::ₘ 0))
    (h₂ : ∀ z ∈ xs, ∀ i M, G i (z.1 ::ₘ M) → G i M)
    {R : Route X} (hR : R ∈ routes a xs T)
    (h : Fits (fun _ _ => True) G A R.tree) :
    Fits D G A R.tree ↔ Fits D G A T := by
  induction xs generalizing T R D with
  | nil =>
    have he : R = ⟨[], T⟩ := by simpa only [routes, List.mem_singleton] using hR
    rw [he]
  | cons x xs ih =>
    rcases x with ⟨x, u⟩
    rw [routes] at hR
    obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hR
    obtain ⟨R, hRs, rfl⟩ := List.mem_map.mp hr
    have hi (D' : Level → Level → Prop) :
        Fits D' G A R.tree ↔ Fits D' G A s.result :=
      ih (D := D') s.result (fun z hz => h₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => h₂ z (List.mem_cons_of_mem _ hz)) hRs h
    exact (hi D).trans (fits_before (h₁ (x, u) (by simp)) (h₂ (x, u) (by simp))
      (step_grows x u a T hs) A ((hi _).mp h))

mutual
  private theorem fits_retime {I X : Type} {G : I → Multiset X → Prop}
      (A : CompactTree I) (T : CompactTree X) (σ : Times) :
      Fits (fun _ _ => True) G A (T.retimeClocks σ) ↔ Fits (fun _ _ => True) G A T := by
    cases A with
    | leaf B => simp only [Fits, CompactTree.retime_labels]
    | fork p B =>
      cases T with
      | leaf => rfl
      | fork q T =>
        simp only [CompactTree.retimeClocks, Fits, true_and, fitsForest_retime B T σ]
  termination_by structural A
  private theorem fitsForest_retime {I X : Type} {G : I → Multiset X → Prop}
      (A : CompactForest I) (T : CompactForest X) (σ : Times) :
      FitsForest (fun _ _ => True) G A (T.retimeClocks σ) ↔ FitsForest (fun _ _ => True) G A T := by
    cases A <;> cases T <;>
      simp only [CompactForest.retimeClocks, FitsForest, fits_retime, fitsForest_retime]
  termination_by structural A
end

private def gated {I X : Type} (G : I → Multiset X → Prop) (A : CompactTree I)
    (f : CompactTree X → ℝ) (T : CompactTree X) : ℝ :=
  if Fits (fun _ _ => True) G A T then f T else 0

mutual
  private theorem realize_retime_const {X : Type} (t : CompactShape X)
      (c d : clocks t) (q : Level) :
      (CompactShape.realize t c).retimeClocks (fun _ => q) = (CompactShape.realize t d).retimeClocks (fun _ => q) := by
    cases t with
    | leaf => rfl
    | fork ts =>
      simp only [CompactShape.realize, CompactTree.retimeClocks, realizeForest_retime_const ts c.2 d.2 q]
  termination_by structural t
  private theorem realizeForest_retime_const {X : Type} (ts : CompactForestShape X)
      (c d : forestClocks ts) (q : Level) :
      (realizeForest ts c).retimeClocks (fun _ => q) =
        (realizeForest ts d).retimeClocks (fun _ => q) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [realizeForest, CompactForest.retimeClocks,
        realize_retime_const t c.1 d.1 q, realizeForest_retime_const ts c.2 d.2 q]
  termination_by structural ts
end

private theorem gated_measurable {I X : Type} (G : I → Multiset X → Prop) (A : CompactTree I)
    {f : CompactTree X → ℝ} (hf : TreeTestMeasurable (fun _ : Unit => f)) :
    TreeTestMeasurable (fun _ : Unit => gated G A f) := by
  intro t
  by_cases h : ∃ c : clocks t, Fits (fun _ _ => True) G A (CompactShape.realize t c)
  · obtain ⟨c, hc⟩ := h
    have hall (d : clocks t) : Fits (fun _ _ => True) G A (CompactShape.realize t d) := by
      apply (fits_retime A (CompactShape.realize t d) (fun _ => 0)).mp
      rw [realize_retime_const t d c 0]
      exact (fits_retime A (CompactShape.realize t c) (fun _ => 0)).mpr hc
    simpa only [gated, hall, ite_true] using hf t
  · simpa only [gated, show ∀ c : clocks t, ¬Fits (fun _ _ => True) G A (CompactShape.realize t c) from
      fun c hc => h ⟨c, hc⟩, ite_false] using
        (measurable_const : Measurable (fun _ : Unit × clocks t => (0 : ℝ)))

mutual
  private theorem choose_congr_grows {X : Type} (w : CompactWeights) (x : X) (a : Level)
      (T : CompactTree X) (f g : CompactTree X → ℝ)
      (h : ∀ U, Grows x T U → (T.forward a → U.forward a) → f U = g U) :
      T.choose w x a f = T.choose w x a g := by
    cases T with
    | leaf A =>
      rw [CompactTree.choose, CompactTree.choose, h _ (.stay A) (fun _ => trivial)]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact h _ (.birth r _) (fun _ => ⟨hr.1.le, trivial, trivial, trivial⟩)
    | fork p cs =>
      rw [CompactTree.choose, CompactTree.choose,
        chooseForest_congr_grows w x p cs _ _ (fun U hU hF =>
          h _ (.fork p hU) (fun hT => ⟨hT.1, hF hT.2⟩)),
        h _ (.join p cs) (fun hT => ⟨hT.1, trivial, hT.2⟩)]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      exact h _ (.birth r _) (fun hT => ⟨hr.1.le, ⟨hr.2.le, hT.2⟩, trivial, trivial⟩)
  termination_by structural T
  private theorem chooseForest_congr_grows {X : Type} (w : CompactWeights) (x : X)
      (a : Level) (T : CompactForest X) (f g : CompactForest X → ℝ)
      (h : ∀ U, GrowsForest x T U → (T.forward a → U.forward a) → f U = g U) :
      chooseChildren w x a T f = chooseChildren w x a T g := by
    cases T with
    | nil => rfl
    | cons T Ts =>
      rw [chooseChildren, chooseChildren,
        choose_congr_grows w x a T _ _ (fun U hU hF =>
          h _ (.head Ts hU) (fun hT => ⟨hF hT.1, hT.2⟩)),
        chooseForest_congr_grows w x a Ts _ _ (fun Us hUs hF =>
          h _ (.tail T hUs) (fun hT => ⟨hT.1, hF hT.2⟩))]
  termination_by structural T
end

private theorem run_congr_forward {X : Type} (w : CompactWeights) (a : Level)
    (xs : List X) (T : CompactTree X) (hT : T.forward a) {f g : CompactTree X → ℝ}
    (h : ∀ U, U.forward a → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact h T hT
  | cons x xs ih =>
    rw [CompactTree.run, CompactTree.run]
    exact choose_congr_grows w x a T _ _ (fun U _ hU => ih U (hU hT))

private theorem choose_zero {X : Type} (w : CompactWeights) (x : X) (a : Level)
    (T : CompactTree X) : T.choose w x a (fun _ => 0) = 0 := by
  simpa only [zero_mul] using T.choose_mulConst w x a 0 (fun _ => 0)

private theorem run_rejects {I X : Type} (G : I → Multiset X → Prop) (A : CompactTree I)
    (w : CompactWeights) (a : Level) (xs : List X) (T : CompactTree X) (f : CompactTree X → ℝ)
    (h₁ : ∀ x ∈ xs, ∀ i, ¬G i (x ::ₘ 0))
    (h₂ : ∀ x ∈ xs, ∀ i M, G i (x ::ₘ M) → G i M)
    (hT : ¬Fits (fun _ _ => True) G A T) :
    T.run w a xs (gated G A f) = 0 := by
  induction xs generalizing T with
  | nil => simp [CompactTree.run, gated, hT]
  | cons x xs ih =>
    rw [CompactTree.run]
    have he : T.choose w x a (fun _ => 0) = 0 := choose_zero _ _ _ _
    rw [← he]
    apply choose_congr_grows
    intro U hU _
    apply ih U (fun y hy => h₁ y (by simp [hy])) (fun y hy => h₂ y (by simp [hy]))
    intro hu
    exact hT ((fits_before (h₁ x (by simp)) (h₂ x (by simp)) hU A hu).mp hu)

private abbrev armClock (q p : Level) (i : Fin 4) := if i.val < 2 then q else p

private def armRun {X : Type} (w : CompactWeights) (q p : Level) :
    List (Fin 4 × X) → (Fin 4 → CompactTree X) → ((Fin 4 → CompactTree X) → ℝ) → ℝ
  | [], T, f => f T
  | (i,x) :: xs, T, f =>
    (T i).choose w x (armClock q p i) (fun U => armRun w q p xs (Function.update T i U) f)

private theorem arms_choose {X : Type}
    (w : CompactWeights) (a q p q₀ p₀ : Level) (side : Bool) (x : X) (T : Fin 4 → CompactTree X)
    {G : Fin 4 → Multiset X → Prop} (hG : ∀ i, ¬G i (x ::ₘ 0))
    (f : CompactTree X → ℝ) (hF : ∀ U, ¬Fits (fun _ _ => True) G (patternTree q₀ p₀ side) U → f U = 0) :
    (armsTree q p side T).choose w x a f =
      ∑ i : Fin 4, (T i).choose w x (armClock q p i)
        (fun U => f (armsTree q p side (Function.update T i U))) := by
  let l := if side then (1 : Fin 4) else 0
  let r := if side then (0 : Fin 4) else 1
  let past (V : CompactTree X) := CompactForest.cons (T l) (.cons (T r) (.cons V .nil))
  let cs := CompactForest.cons (T 2) (.cons (T 3) .nil)
  let C := CompactTree.fork p cs
  have h₁ : f (.fork q (.cons (.twig x) (past C))) = 0 := by
    apply hF
    intro h
    exact twig_rejects hG _ h.2.1
  have h₂ (z : Level) : f (branchAt z x (.fork q (past C))) = 0 := by
    apply hF
    intro h
    exact twig_rejects hG _ h.2.2.1
  have h₃ : f (.fork q (past (.fork p (.cons (.twig x) cs)))) = 0 := by
    apply hF
    intro h
    exact twig_rejects hG _ h.2.2.2.1.2.1
  have h₄ (z : Level) : f (.fork q (past (branchAt z x (.fork p cs)))) = 0 := by
    apply hF
    intro h
    exact twig_rejects hG _ h.2.2.2.1.2.2.1
  change (CompactTree.fork q (past C)).choose w x a f = _
  rw [CompactTree.choose, h₁]
  simp only [h₂, integral_zero, mul_zero, add_zero, sub_zero, past, chooseChildren]
  change (T l).choose w x q _ + ((T r).choose w x q _ +
    C.choose w x q (fun U => f (.fork q (past U)))) = _
  rw [show C = .fork p cs from rfl, CompactTree.choose, h₃]
  simp only [h₄, integral_zero, mul_zero, add_zero, sub_zero, cs, chooseChildren]
  rw [Fin.sum_univ_four]
  cases side <;>
    simp [l, r, past, armsTree, armClock, Function.update_of_ne] <;> ring

private theorem run_arms {X : Type}
    (w : CompactWeights) (a q p q₀ p₀ : Level) (side : Bool) (xs : List X)
    (T : Fin 4 → CompactTree X) (f : CompactTree X → ℝ) (anchor : Fin 4 → X) (loc : X → Fin 4)
    (hxs : ∀ x ∈ xs, ∀ i, anchor i ≠ x)
    (hT : ∀ i, anchor i ∈ (T i).labels ∧ ∀ x ∈ (T i).labels, loc x = i) :
    (armsTree q p side T).run w a xs
        (gated (fun i M => anchor i ∈ M ∧ ∀ x ∈ M, loc x = i) (patternTree q₀ p₀ side) f) =
      armRun w q p (xs.map fun x => (loc x, x)) T (f ∘ armsTree q p side) := by
  let G (i : Fin 4) (M : Multiset X) := anchor i ∈ M ∧ ∀ x ∈ M, loc x = i
  have del (x : X) (hx : ∀ i, anchor i ≠ x) (i : Fin 4) (M : Multiset X) :
      G i (x ::ₘ M) → G i M := by
    rintro ⟨h₁,h₂⟩
    exact ⟨(Multiset.mem_cons.mp h₁).resolve_left (hx i),
      fun y hy => h₂ y (Multiset.mem_cons_of_mem hy)⟩
  have one (x : X) (hx : ∀ i, anchor i ≠ x) (i : Fin 4) : ¬G i (x ::ₘ 0) :=
    fun h => Multiset.notMem_zero _ ((del x hx i 0 h).1)
  change _ = armRun w q p _ T _
  induction xs generalizing T with
  | nil =>
    have hs : Fits (fun _ _ => True) G (patternTree q₀ p₀ side) (armsTree q p side T) :=
      (fits_arms _ G q₀ p₀ q p side T).mpr ⟨trivial, trivial, hT⟩
    change gated G (patternTree q₀ p₀ side) f (armsTree q p side T) = f (armsTree q p side T)
    exact ite_eq_left hs
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have htail (y : X) (hy : y ∈ xs) := hxs y (List.mem_cons_of_mem _ hy)
    rw [CompactTree.run, arms_choose w a q p q₀ p₀ side x T (one x hx) _ (fun U hu =>
      run_rejects G _ w a xs U f (fun y hy => one y (htail y hy))
        (fun y hy => del y (htail y hy)) hu), List.map_cons, armRun]
    rw [Finset.sum_eq_single (loc x)]
    · apply choose_congr_grows
      intro U hU _
      refine ih (Function.update T (loc x) U) htail (fun i => ?_)
      by_cases hi : i = loc x
      · subst i
        rw [Function.update_self, grows_labels hU]
        exact ⟨Multiset.mem_cons_of_mem (hT (loc x)).1, fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · rfl
          · exact (hT (loc x)).2 _ hy⟩
      · rw [Function.update_of_ne hi]
        exact hT i
    · intro i _ hi
      have he : (T i).choose w x (armClock q p i) (fun _ => 0) = 0 :=
        choose_zero _ _ _ _
      rw [← he]
      apply choose_congr_grows
      intro U hU _
      apply run_rejects G _ w a xs _ f (fun y hy => one y (htail y hy))
        (fun y hy => del y (htail y hy))
      intro hu
      have hg := ((fits_arms _ G q₀ p₀ q p side _).mp hu).2.2 i
      rw [Function.update_self, grows_labels hU] at hg
      exact hi ((hg.2 x (Multiset.mem_cons_self ..)).symm)
    · simp

private def Charted {X Z : Type} [MeasurableSpace Z] (F : Z → CompactTree X) : Prop :=
  ∃ (s : CompactShape X) (c : Z → clocks s), Measurable c ∧ ∀ z, F z = s.realize (c z)

private theorem charted_const {X Z : Type} [MeasurableSpace Z] (T : CompactTree X) :
    Charted (fun _ : Z => T) :=
  ⟨(shapeOf T).1, fun _ => (shapeOf T).2, measurable_const, fun _ => (realize_shapeOf T).symm⟩

private theorem charted_comp {X Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {T : Z → CompactTree X} (hT : Charted T) {p : Y → Z} (hp : Measurable p) :
    Charted (T ∘ p) := by
  obtain ⟨s, c, hc, h⟩ := hT
  exact ⟨s, c ∘ p, hc.comp hp, fun y => h _⟩

private theorem charted_update {X Z : Type} [MeasurableSpace Z]
    {T : Z → Fin 4 → CompactTree X} (hT : ∀ i, Charted (fun z => T z i))
    (i : Fin 4) {U : Z → CompactTree X} (hU : Charted U) (j : Fin 4) :
    Charted (fun z => Function.update (T z) i (U z) j) := by
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hU
  · simpa only [Function.update_of_ne h] using hT j

private theorem charted_arms {X Z : Type} [MeasurableSpace Z]
    {T : Z → Fin 4 → CompactTree X} (hT : ∀ i, Charted (fun z => T z i))
    (q p : Level) (side : Bool) : Charted (fun z => armsTree q p side (T z)) := by
  let l : Fin 4 := if side then 1 else 0
  let r : Fin 4 := if side then 0 else 1
  obtain ⟨sl, cl, hl, el⟩ := hT l
  obtain ⟨sr, cr, hr, er⟩ := hT r
  obtain ⟨sL, cL, hL, eL⟩ := hT 2
  obtain ⟨sR, cR, hR, eR⟩ := hT 3
  let s : CompactShape X := .fork (.cons sl (.cons sr (.cons (.fork (.cons sL (.cons sR .nil))) .nil)))
  refine ⟨s, fun z => (q, (cl z, (cr z, ((p, (cL z, (cR z, ()))), ())))), ?_, fun z => ?_⟩
  · exact measurable_const.prodMk (hl.prodMk (hr.prodMk
      ((measurable_const.prodMk (hL.prodMk (hR.prodMk measurable_const))).prodMk measurable_const)))
  · change armsTree q p side (T z) = _
    unfold armsTree
    change CompactTree.fork q (.cons (T z l) (.cons (T z r)
      (.cons (.fork p (.cons (T z 2) (.cons (T z 3) .nil))) .nil))) = _
    dsimp only at el er eL eR
    rw [el z, er z, eL z, eR z]
    rfl

private def ArmBorel {X : Type} (F : (Fin 4 → CompactTree X) → ℝ) : Prop :=
  ∀ {Z : Type} [MeasurableSpace Z] (T : Z → Fin 4 → CompactTree X),
    (∀ i, Charted (fun z => T z i)) → Measurable (fun z => F (T z))

private def ArmBound {X : Type} (F : (Fin 4 → CompactTree X) → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T, (∀ i, (T i).size ≤ n) → ‖F T‖ ≤ C

private theorem arms_borel {X : Type} {f : CompactTree X → ℝ}
    (hf : TreeTestMeasurable (fun _ : Unit => f)) (q p : Level) (side : Bool) :
    ArmBorel (f ∘ armsTree q p side) := by
  intro Z _ T hT
  obtain ⟨s,c,hc,he⟩ := charted_arms hT q p side
  simpa only [Function.comp_def, he] using (hf s).comp ((measurable_const (a := ())).prodMk hc)

private theorem armChoose_borel {X : Type} {F : (Fin 4 → CompactTree X) → ℝ}
    (hF : ArmBorel F) (w : CompactWeights) [IsFiniteMeasure w.free]
    (hwL : Measurable w.left) (hwR : Measurable w.right) (a : Level) (i : Fin 4) (x : X) :
    ArmBorel (fun T => (T i).choose w x a (fun U => F (Function.update T i U))) := by
  intro Z _ T hT
  have h : TreeTestMeasurable (fun (z : Z) (U : CompactTree X) => F (Function.update (T z) i U)) := by
    intro s
    exact hF _ (charted_update
      (T := fun z : Z × clocks s => T z.1) (fun j => charted_comp (hT j) measurable_fst) i
      ⟨s, Prod.snd, measurable_snd, fun _ => rfl⟩)
  obtain ⟨s,c,hc,he⟩ := hT i
  have h' := (h.run_each w hwL hwR a [x] s).comp (measurable_id.prodMk hc)
  change Measurable (fun z => (T z i).choose w x a (fun U => F (Function.update (T z) i U)))
  simpa only [Function.comp_def, id_eq, he, CompactTree.run] using h'

private theorem armChoose_bound {X : Type} {F : (Fin 4 → CompactTree X) → ℝ}
    (hF : ArmBound F) (w : CompactWeights) [IsFiniteMeasure w.free] {B M : ℝ}
    (hw : w.Bounded B M) (a : Level) (i : Fin 4) (x : X) :
    ArmBound (fun T => (T i).choose w x a (fun U => F (Function.update T i U))) := by
  intro n
  obtain ⟨C, hC, hb⟩ := hF (n+2)
  have hK := hw.b_nonneg
  have hM := hw.m_nonneg
  refine ⟨(1+B+M)*(n:ℝ)^2*C, by positivity, fun T hT => ?_⟩
  have he : ∀ U, U.size ≤ (T i).size+2 → ‖F (Function.update T i U)‖ ≤ C := by
    intro U hu
    apply hb
    intro j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact hu.trans (Nat.add_le_add_right (hT i) 2)
    · rw [Function.update_of_ne h]
      exact (hT j).trans (Nat.le_add_right ..)
  refine ((T i).choose_bound w hw hC x a _ he).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr (hT i)) 2) (by positivity)) hC

private theorem armRun_test {X : Type} {F : (Fin 4 → CompactTree X) → ℝ}
    (hF : ArmBorel F) (hB : ArmBound F) (w : CompactWeights) [IsFiniteMeasure w.free]
    {B M : ℝ} (hw : w.Bounded B M) (hwL : Measurable w.left) (hwR : Measurable w.right)
    (q p : Level) (xs : List (Fin 4 × X)) :
    ArmBorel (fun T => armRun w q p xs T F) ∧ ArmBound (fun T => armRun w q p xs T F) := by
  induction xs with
  | nil => exact ⟨hF, hB⟩
  | cons h xs ih =>
    rcases h with ⟨i,x⟩
    refine ⟨?_, armChoose_bound ih.2 w hw _ i x⟩
    intro Z _ T hT
    exact armChoose_borel (F := fun U => armRun w q p xs U F) ih.1 w hwL hwR
      (armClock q p i) i x T hT

private theorem choose_commute {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B M : ℝ} (hw : w.Bounded B M) (hwL : Measurable w.left) (hwR : Measurable w.right)
    (a b : Level) (X₀ Y₀ : CompactTree X) (x y : X) {F : CompactTree X → CompactTree X → ℝ}
    (hF : TwoArmTestMeasurable F) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ U V, U.size ≤ X₀.size+2 → V.size ≤ Y₀.size+2 → ‖F U V‖ ≤ C) :
    X₀.choose w x a (fun U => Y₀.choose w y b (F U)) =
      Y₀.choose w y b (fun V => X₀.choose w x a (fun U => F U V)) := by
  let F₀ (U V : CompactTree X) :=
    if U.size ≤ X₀.size+2 ∧ V.size ≤ Y₀.size+2 then F U V else 0
  have hm : TwoArmTestMeasurable F₀ := by
    intro S T
    by_cases h : S.size ≤ X₀.size+2 ∧ T.size ≤ Y₀.size+2
    · simpa [F₀, size_realize, h] using hF S T
    · simp [F₀, size_realize, h]
  have hb (U V : CompactTree X) : ‖F₀ U V‖ ≤ C := by
    unfold F₀
    split
    · exact hB _ _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
    · simpa only [norm_zero] using hC
  let _ : Infinite Level := Set.Icc.infinite (show (0:ℝ) < 1 by norm_num)
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset (insert a X₀.forkNodes)
  have hUnused : Unused a X₀ [(x,u)] := by
    simpa [Unused, not_or] using hu
  have hid : X₀.retimeClocks id = X₀ := CompactTree.retime_eq_of_fixed id X₀ (fun _ _ => rfl)
  have he := independent_child_runs_commute w w hw hw hwL hwR hwL hwR
    a b X₀ Y₀ [(x,u)] [y] hUnused id hm hC hb
  simp only [List.map_cons, List.map_nil, CompactTree.run, hid, id_eq] at he
  have h₁ : X₀.choose w x a (fun U => Y₀.choose w y b (F U)) =
      X₀.choose w x a (fun U => Y₀.choose w y b (F₀ U)) := by
    apply X₀.choose_congr_on_size
    intro U hu
    exact Y₀.choose_congr_on_size w y b _ _ (fun V hv => (ite_eq_left ⟨hu, hv⟩).symm)
  have h₂ : Y₀.choose w y b (fun V => X₀.choose w x a (fun U => F₀ U V)) =
      Y₀.choose w y b (fun V => X₀.choose w x a (fun U => F U V)) := by
    apply Y₀.choose_congr_on_size
    intro V hv
    exact X₀.choose_congr_on_size w x a _ _ (fun U hu => ite_eq_left ⟨hu, hv⟩)
  exact h₁.trans (he.trans h₂)

private theorem armRun_swap {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B M : ℝ} (hw : w.Bounded B M) (hwL : Measurable w.left) (hwR : Measurable w.right)
    (q p : Level) (u v : Fin 4 × X) (hij : u.1 ≠ v.1) (xs : List (Fin 4 × X))
    (T : Fin 4 → CompactTree X) {F : (Fin 4 → CompactTree X) → ℝ}
    (hF : ArmBorel F) (hB : ArmBound F) :
    armRun w q p (u :: v :: xs) T F = armRun w q p (v :: u :: xs) T F := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  let E T := armRun w q p xs T F
  let K U V := E (Function.update (Function.update T i U) j V)
  have hp := armRun_test hF hB w hw hwL hwR q p xs
  have hK : TwoArmTestMeasurable K := by
    intro S T'
    exact hp.1 _ (charted_update (charted_update (T := fun _ : clocks S × clocks T' => T)
      (fun j => charted_const (T j)) i ⟨S, Prod.fst, measurable_fst, fun _ => rfl⟩)
      j ⟨T', Prod.snd, measurable_snd, fun _ => rfl⟩)
  let n := (∑ k, (T k).size) + 2
  obtain ⟨C,hC,hCn⟩ := hp.2 n
  have hM (k : Fin 4) : (T k).size+2 ≤ n :=
    Nat.add_le_add_right (Finset.single_le_sum (f := fun k => (T k).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) 2
  have hk (U V : CompactTree X) (hu : U.size ≤ (T i).size+2) (hv : V.size ≤ (T j).size+2) :
      ‖K U V‖ ≤ C := by
    apply hCn
    intro k
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self]
      exact hv.trans (hM j)
    rw [Function.update_of_ne hkj]
    by_cases hki : k = i
    · subst k
      rw [Function.update_self]
      exact hu.trans (hM i)
    rw [Function.update_of_ne hki]
    exact (Nat.le_add_right ..).trans (hM k)
  simp only [armRun, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
  have hUpd (U V : CompactTree X) :
      Function.update (Function.update T j V) i U =
        Function.update (Function.update T i U) j V := (Function.update_comm hij U V T).symm
  simp only [hUpd]
  exact choose_commute w hw hwL hwR _ _ _ _ _ _ hK hC hk

private theorem armRun_append {X : Type} (w : CompactWeights) (q p : Level)
    (xs ys : List (Fin 4 × X)) (T : Fin 4 → CompactTree X)
    (F : (Fin 4 → CompactTree X) → ℝ) :
    armRun w q p (xs ++ ys) T F =
      armRun w q p xs T (fun U => armRun w q p ys U F) := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,x⟩
    simp only [List.cons_append, armRun, ih]

private theorem armRun_group {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B M : ℝ} (hw : w.Bounded B M) (hwL : Measurable w.left) (hwR : Measurable w.right)
    (q p : Level) (i : Fin 4) (xs : List (Fin 4 × X)) (T : Fin 4 → CompactTree X)
    {F : (Fin 4 → CompactTree X) → ℝ} (hF : ArmBorel F) (hB : ArmBound F) :
    armRun w q p xs T F =
      armRun w q p (xs.filter (fun u => u.1 = i) ++ xs.filter (fun u => u.1 ≠ i)) T F := by
  have move (u : Fin 4 × X) (as bs : List (Fin 4 × X)) (hu : u.1 ≠ i)
      (hs : ∀ v ∈ as, v.1 = i) (T : Fin 4 → CompactTree X) :
      armRun w q p (u :: (as ++ bs)) T F = armRun w q p (as ++ u :: bs) T F := by
    induction as generalizing T with
    | nil => rfl
    | cons v as ih =>
      have hv := hs v List.mem_cons_self
      rw [List.cons_append, armRun_swap w hw hwL hwR q p u v (hv ▸ hu) _ T hF hB]
      rcases v with ⟨j,v⟩
      rw [List.cons_append, armRun, armRun]
      exact congrArg ((T j).choose w v (armClock q p j))
        (funext (fun U => ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) _))
  induction xs generalizing T with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨j,x⟩ := u
    have he : armRun w q p ((j,x) :: xs) T F =
        armRun w q p ((j,x) :: (xs.filter (fun u => u.1 = i) ++ xs.filter (fun u => u.1 ≠ i))) T F := by
      simp only [armRun, ih]
    by_cases h : j = i
    · simpa [List.filter_cons, h] using he
    · simpa [List.filter_cons, h] using he.trans
        (move (j,x) _ _ h (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2) T)

open ShortOrderedFour

private def anchorName (side : Bool) : Fin 4 → ShortOrderedFour.X :=
  ![.inl (some 0, side), .inl (some 0, !side), .inl a, .inl b]

private def receivingArm (e : ShortOrderedFour) (l : args) (x : ShortOrderedFour.X) : Fin 4 :=
  let A := e.arm l
  if x = A.old ∨ x = A.x ∨ x = A.y then 0
  else if x = .inl a ∨ x = A.left then 2
  else if x = .inl b ∨ x = A.right then 3 else 1

private def armLabels (e : ShortOrderedFour) (l : args) : Fin 4 → Multiset ShortOrderedFour.X :=
  let A := e.arm l
  ![A.old ::ₘ A.x ::ₘ A.y ::ₘ 0, anchorName l.1 1 ::ₘ 0,
    A.left ::ₘ Sum.inl a ::ₘ 0, A.right ::ₘ Sum.inl b ::ₘ 0]

private abbrev armNames (e : ShortOrderedFour) (l : args) (i : Fin 4)
    (M : Multiset ShortOrderedFour.X) :=
  anchorName l.1 i ∈ M ∧ ∀ x ∈ M, receivingArm e l x = i

private theorem armLabels_names (e : ShortOrderedFour) (l : args) (i : Fin 4) :
    armNames e l i (armLabels e l i) := by
  rcases l with ⟨side, swap, ex, ey⟩
  fin_cases i <;> cases side <;> cases swap <;> cases ex <;> cases ey <;>
    simp [armNames, armLabels, anchorName, receivingArm, Twig.Arm.old,
      Twig.Arm.x, Twig.Arm.y, Twig.Arm.left, Twig.Arm.right, mark, e.neq, Ne.symm e.neq]

private theorem anchor_location (e : ShortOrderedFour) (l : args) (i : Fin 4) :
    receivingArm e l (anchorName l.1 i) = i :=
  (armLabels_names e l i).2 _ (armLabels_names e l i).1

private theorem mark_location (e : ShortOrderedFour) (l : args) :
    let A := e.arm l
    receivingArm e l A.x = 0 ∧ receivingArm e l A.y = 0 ∧
    receivingArm e l A.left = 2 ∧ receivingArm e l A.right = 3 := by
  dsimp only
  exact ⟨(armLabels_names e l 0).2 _ (by simp [armLabels]),
    (armLabels_names e l 0).2 _ (by simp [armLabels]),
    (armLabels_names e l 2).2 _ (by simp [armLabels]),
    (armLabels_names e l 3).2 _ (by simp [armLabels])⟩

private theorem anchor_not_inserted (e : ShortOrderedFour) (l : args) (x : ShortOrderedFour.X)
    (hx : x ∈ e.c.slots.map Prod.fst) (k : Fin 4) : anchorName l.1 k ≠ x := by
  rw [e.order] at hx
  simp only [marks, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> fin_cases k <;> simp [anchorName, mark]

private theorem armNames_before (e : ShortOrderedFour) (l : args) (x : ShortOrderedFour.X)
    (hx : x ∈ e.c.slots.map Prod.fst) (k : Fin 4) (M : Multiset ShortOrderedFour.X)
    (h : armNames e l k (x ::ₘ M)) : armNames e l k M :=
  ⟨(Multiset.mem_cons.mp h.1).resolve_left (anchor_not_inserted e l x hx k),
    fun y hy => h.2 y (Multiset.mem_cons_of_mem hy)⟩

private theorem initial_arms (q p : Level) (side : Bool) :
    jointTree (![q],p) = armsTree q p side (fun i => twig (anchorName side i)) := by
  cases side <;> rfl

private theorem twig_arms (q p : Level) (e : ShortOrderedFour) (l : args)
    (U L R : ShortOrderedFour.Tree) :
    shortTwigTree (fun _ => q) 0 (e.arm l).side U p L R =
      armsTree q p l.1 ![U, twig (anchorName l.1 1), L, R] := by
  rcases l with ⟨side,swap,ex,ey⟩
  cases side <;> rfl

private theorem arms_extract {X : Type} {G : Fin 4 → Multiset X → Prop}
    (q p : Level) (side : Bool) (V : CompactTree X) (h : Fits Eq G (patternTree q p side) V) :
    ∃ T : Fin 4 → CompactTree X, V = armsTree q p side T ∧ ∀ i, G i (T i).labels := by
  cases V with
  | leaf => exact False.elim h
  | fork q' fs =>
    have hq : q = q' := h.1
    subst q'
    cases fs with
    | nil => exact False.elim h.2
    | cons U fs =>
      cases fs with
      | nil => exact False.elim h.2.2
      | cons V fs =>
        cases fs with
        | nil => exact False.elim h.2.2.2
        | cons C fs =>
          cases fs with
          | cons W fs => exact False.elim h.2.2.2.2
          | nil =>
            cases C with
            | leaf => exact False.elim h.2.2.2.1
            | fork p' cs =>
              have hp : p = p' := h.2.2.2.1.1
              subst p'
              cases cs with
              | nil => exact False.elim h.2.2.2.1.2
              | cons L cs =>
                cases cs with
                | nil => exact False.elim h.2.2.2.1.2.2
                | cons R cs =>
                  cases cs with
                  | cons W cs => exact False.elim h.2.2.2.1.2.2.2
                  | nil =>
                    cases side
                    · exact ⟨![U,V,L,R], rfl, ((fits_arms Eq G q p q p false ![U,V,L,R]).mp h).2.2⟩
                    · exact ⟨![V,U,L,R], rfl, ((fits_arms Eq G q p q p true ![V,U,L,R]).mp h).2.2⟩

private theorem arms_labels {X : Type} (q p : Level) (side : Bool) (T : Fin 4 → CompactTree X) :
    (armsTree q p side T).labels = ∑ i, (T i).labels := by
  rw [Fin.sum_univ_four]
  cases side <;> simp [armsTree, labels, forestLabels] <;> ac_rfl

private theorem arms_filter {X : Type} (q p : Level) (side : Bool) (T : Fin 4 → CompactTree X)
    (loc : X → Fin 4) (h : ∀ i x, x ∈ (T i).labels → loc x = i) (i : Fin 4) :
    (armsTree q p side T).labels.filter (fun x => loc x = i) = (T i).labels := by
  rw [arms_labels, Fin.sum_univ_four]
  simp only [Multiset.filter_add]
  have he (j : Fin 4) : (T j).labels.filter (fun x => loc x = i) =
      if j = i then (T j).labels else 0 := by
    split_ifs with hji
    · exact Multiset.filter_eq_self.mpr fun x hx => (h j x hx).trans hji
    · exact Multiset.filter_eq_nil.mpr fun x hx => (h j x hx) ▸ hji
  rw [he 0, he 1, he 2, he 3]
  fin_cases i <;> simp

mutual
  private theorem grows_reduced {X : Type} {x : X} {T U : CompactTree X} (h : Grows x T U)
      (hT : T.Reduced) : U.Reduced := by
    cases h with
    | stay => simp [Reduced]
    | join p cs =>
      exact ⟨by have hn := hT.1; simp only [CompactForest.length]; omega,
        by simp [ReducedForest, Reduced, twig, hT.2]⟩
    | birth r T => simp [branchAt, CompactForest.length, ReducedForest, Reduced, twig, hT]
    | fork p h =>
      have h' := growsForest_reduced h hT.2
      exact ⟨h'.1 ▸ hT.1, h'.2⟩
  termination_by structural T
  private theorem growsForest_reduced {X : Type} {x : X} {T U : CompactForest X} (h : GrowsForest x T U)
      (hT : ReducedForest T) : T.length = U.length ∧ ReducedForest U := by
    cases h with
    | head A h => exact ⟨rfl, grows_reduced h hT.1, hT.2⟩
    | tail T h =>
      obtain ⟨hl, hr⟩ := growsForest_reduced h hT.2
      exact ⟨congrArg (Nat.add 1) hl, hT.1, hr⟩
  termination_by structural T
end

private theorem route_reduced {X : Type} (a : Level) (xs : List (X × Level))
    (T : CompactTree X) (hT : T.Reduced) {R : Route X} (hR : R ∈ routes a xs T) :
    R.tree.Reduced := by
  induction xs generalizing T R with
  | nil =>
    have h : R = ⟨[], T⟩ := by simpa only [routes, List.mem_singleton] using hR
    exact h ▸ hT
  | cons z xs ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    exact ih (R := r) s.result (grows_reduced (step_grows x u a T hs) hT) hr'

private theorem exact_route_labels (e : ShortOrderedFour) (l : args) (R : ShortOrderedRoute)
    (hR : R ∈ e.c.panels) :
    R.tree.labels = (armsTree e.c.q e.c.p l.1 (fun i => .leaf (armLabels e l i))).labels := by
  rw [route_names hR, e.order, initial_arms e.c.q e.c.p l.1, arms_labels, arms_labels,
    Fin.sum_univ_four, Fin.sum_univ_four]
  rcases l with ⟨side,swap,ex,ey⟩
  cases swap <;> cases ex <;> cases ey <;>
    simp only [marks, armLabels, anchorName, CompactTree.twig, labels,
      Twig.Arm.old, Twig.Arm.x, Twig.Arm.y, Twig.Arm.left, Twig.Arm.right, List.cons_append,
      List.nil_append, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false, ← Multiset.cons_coe, Multiset.coe_nil,
      ← Multiset.singleton_add, add_zero]
  all_goals
    ext x
    simp only [Multiset.count_add, Multiset.count_singleton]
    omega

private theorem overlap_arms {X : Type} (q p : Level) (side : Bool) (T : Fin 4 → CompactTree X)
    (loc : X → Fin 4) (h : ∀ i z, z ∈ (T i).labels → loc z = i)
    {x y : X} (hx : loc x = 0) (hy : loc y ≠ 0) :
    ¬(armsTree q p side T).shareLeaf x y ∧ (armsTree q p side T).sharedLevel x y = q := by
  have hx1 : x ∉ (T 1).labels := fun v => (by decide : (0 : Fin 4) ≠ 1) (hx.symm.trans (h 1 x v))
  have hx2 : x ∉ (T 2).labels := fun v => (by decide : (0 : Fin 4) ≠ 2) (hx.symm.trans (h 2 x v))
  have hx3 : x ∉ (T 3).labels := fun v => (by decide : (0 : Fin 4) ≠ 3) (hx.symm.trans (h 3 x v))
  have hy0 : y ∉ (T 0).labels := fun v => hy (h 0 y v)
  have hs0 : ¬(T 0).shareLeaf x y := fun v => hy0 (shareLeaf_mem_labels _ _ _ v).2
  have hs1 : ¬(T 1).shareLeaf x y := fun v => hx1 (shareLeaf_mem_labels _ _ _ v).1
  have hs2 : ¬(T 2).shareLeaf x y := fun v => hx2 (shareLeaf_mem_labels _ _ _ v).1
  have hs3 : ¬(T 3).shareLeaf x y := fun v => hx3 (shareLeaf_mem_labels _ _ _ v).1
  cases side <;> simp [armsTree, shareLeaf, shareLeafForest, sharedLevel, sharedLevelForest,
    labels, forestLabels, hs0, hs1, hs2, hs3, hx1, hx2, hx3, hy0]

private theorem active_arms (e : ShortOrderedFour) (l : args) (T : Fin 4 → ShortOrderedFour.Tree)
    (h : ∀ i, armNames e l i (T i).labels) :
    OffPair (armsTree e.c.q e.c.p l.1 T) e.c.p (Finset.range 2) := by
  have hord (i : ℕ) (b : Bool) (hx : receivingArm e l (mark i b) = 0)
      (hy : receivingArm e l (mark i (!b)) ≠ 0) :
      ¬(armsTree e.c.q e.c.p l.1 T).shareLeaf (markLeft i) (markRight i) ∧
      (armsTree e.c.q e.c.p l.1 T).sharedLevel (markLeft i) (markRight i) ≠ e.c.p := by
    have hh := overlap_arms e.c.q e.c.p l.1 T (receivingArm e l) (fun k => (h k).2) hx hy
    cases b
    · exact ⟨hh.1, fun he => e.c.hp.ne (hh.2.symm.trans he)⟩
    · exact ⟨fun he => hh.1 ((shareLeaf_comm ..).mp he),
        fun he => e.c.hp.ne (hh.2.symm.trans ((sharedLevel_comm ..).trans he))⟩
  obtain ⟨hx,hy,hl,hr⟩ := mark_location e l
  intro k hk
  rw [e.pool, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · refine hord e.i (e.arm l).ex hx ?_
    by_cases h : l.2.1
    · have he : (e.arm l).right = mark e.i (!(e.arm l).ex) := by simp [Twig.Arm.right, h]
      rw [← he, hr]
      decide
    · have he : (e.arm l).left = mark e.i (!(e.arm l).ex) := by simp [Twig.Arm.left, h]
      rw [← he, hl]
      decide
  · refine hord e.j (e.arm l).ey hy ?_
    by_cases h : l.2.1
    · have he : (e.arm l).left = mark e.j (!(e.arm l).ey) := by simp [Twig.Arm.left, h]
      rw [← he, hl]
      decide
    · have he : (e.arm l).right = mark e.j (!(e.arm l).ey) := by simp [Twig.Arm.right, h]
      rw [← he, hr]
      decide

private theorem route_fits_iff (e : ShortOrderedFour) (l : args) (R : ShortOrderedRoute)
    (hR : R ∈ e.c.panels) :
    (e.c.active R (Finset.range 2) ∧ e.same l R.tree) ↔
      Fits (fun _ _ => True) (armNames e l) (patternTree e.c.q e.c.p l.1) R.tree := by
  constructor
  · rintro ⟨_, U,L,V,hU,hL,hV,h⟩
    rw [h, twig_arms]
    apply (fits_arms _ _ _ _ _ _ _ _).mpr
    refine ⟨trivial, trivial, fun i => ?_⟩
    have he : ( (![U,twig (anchorName l.1 1),L,V] i : ShortOrderedFour.Tree)).labels =
        armLabels e l i := by
      fin_cases i
      · exact hU
      · rfl
      · exact hL
      · exact hV
    rw [he]
    exact armLabels_names e l i
  · intro h
    have hstamp : Fits Eq (armNames e l) (patternTree e.c.q e.c.p l.1) R.tree := by
      apply (fits_route (patternTree e.c.q e.c.p l.1) 0 e.c.slots
        (jointTree (![e.c.q], e.c.p)) (D := Eq) ?_ ?_ hR h).mpr
      · rw [initial_arms _ _ l.1]
        exact (fits_arms Eq _ _ _ _ _ _ _).mpr ⟨rfl, rfl, fun i =>
          ⟨by simp [twig, labels], fun x hx => by
            have he : x = anchorName l.1 i := by simpa [twig, labels] using hx
            rw [he, anchor_location]⟩⟩
      · intro z hz i hh
        have he := armNames_before e l z.1 (List.mem_map_of_mem hz) i 0 hh
        exact Multiset.notMem_zero _ he.1
      · intro z hz
        exact armNames_before e l z.1 (List.mem_map_of_mem hz)
    obtain ⟨T,hT,hG⟩ := arms_extract _ _ _ _ hstamp
    have hLab (i : Fin 4) : (T i).labels = armLabels e l i := by
      have he := exact_route_labels e l R hR
      rw [hT] at he
      have he' := congrArg (Multiset.filter (fun x => receivingArm e l x = i)) he
      rw [arms_filter _ _ _ _ _ (fun j => (hG j).2),
        arms_filter _ _ _ _ _ (fun j => (armLabels_names e l j).2)] at he'
      exact he'
    have hRed : R.tree.Reduced :=
      route_reduced 0 _ _ (comb_reduced _ _ _ _) hR
    have h1 : (T 1).Reduced := by
      rw [hT] at hRed
      cases hside : l.1
      · simpa only [hside, Bool.false_eq_true, ite_false] using hRed.2.2.1
      · simpa only [hside, ite_true] using hRed.2.1
    have h1' : T 1 = twig (anchorName l.1 1) := reduced_singleton h1 _ (hLab 1)
    have hA : e.c.active R (Finset.range 2) := by
      change OffPair R.tree e.c.p (Finset.range 2)
      rw [hT]
      exact active_arms e l T hG
    refine ⟨hA, T 0,T 2,T 3,hLab 0,hLab 2,hLab 3,?_⟩
    rw [hT, twig_arms]
    have he : T = ![T 0, twig (anchorName l.1 1), T 2, T 3] := by
      funext i
      fin_cases i
      · rfl
      · exact h1'
      · rfl
      · rfl
    rw [← he]

private def grouped {X : Type} (xs : List (Fin 4 × X)) :=
  let rem := xs.filter (fun u => u.1 ≠ 0)
  xs.filter (fun u => u.1 = 0) ++ (rem.filter (fun u => u.1 = 2) ++ rem.filter (fun u => u.1 ≠ 2))

private theorem armRun_grouped {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B M : ℝ} (hw : w.Bounded B M) (hwL : Measurable w.left) (hwR : Measurable w.right)
    (q p : Level) (xs : List (Fin 4 × X)) (T : Fin 4 → CompactTree X)
    {F : (Fin 4 → CompactTree X) → ℝ} (hF : ArmBorel F) (hB : ArmBound F) :
    armRun w q p xs T F = armRun w q p (grouped xs) T F := by
  rw [armRun_group w hw hwL hwR q p 0 xs T hF hB, grouped, armRun_append, armRun_append]
  exact congrArg (fun F' => armRun w q p _ T F') (funext fun U =>
    armRun_group w hw hwL hwR q p 2 _ U hF hB)

private theorem grouped_tags (e : ShortOrderedFour) (l : args) :
    grouped ((e.c.slots.map Prod.fst).map (fun x => (receivingArm e l x, x))) =
      let A := e.arm l
      [(0,A.x),(0,A.y),(2,A.left),(3,A.right)] := by
  rw [e.order]
  rcases l with ⟨side,swap,ex,ey⟩
  cases swap <;> cases ex <;> cases ey <;>
    simp [grouped, marks, receivingArm, Twig.Arm.old, Twig.Arm.x,
      Twig.Arm.y, Twig.Arm.left, Twig.Arm.right, mark, e.neq, Ne.symm e.neq]

private theorem grouped_run_eq {X : Type} (w : CompactWeights) (q p : Level) (side : Bool)
    (x y l r : X) (T : Fin 4 → CompactTree X) (F : CompactTree X → ℝ) :
    armRun w q p [(0,x),(0,y),(2,l),(3,r)] T (F ∘ armsTree q p side) =
      (T 0).run w q [x,y] (fun U => (T 2).choose w l p (fun L => (T 3).choose w r p (fun R =>
        F (armsTree q p side ![U, T 1, L, R])))) := by
  simp only [armRun, CompactTree.run, Function.comp_apply]
  have he (U L R : CompactTree X) :
      Function.update (Function.update (Function.update T 0 U) 2 L) 3 R =
        ![U,T 1,L,R] := by
    funext j
    fin_cases j <;> simp [Function.update_of_ne]
  simp [he, armClock, Function.update_of_ne]

private theorem integrate_set {a : ℕ} (c : ShortOrderedChart a) (ν : Measure Level)
    (q p : Level) (F : Times → ℝ) (xs : List Level) (σ : Times)
    (h : ∀ u ∈ xs, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p) :
    integrateSlots ν (fun τ => F (c.set q p τ)) xs σ =
      integrateSlots ν F xs (c.set q p σ) := by
  induction xs generalizing σ with
  | nil => rfl
  | cons u xs ih =>
    rw [integrateSlots, integrateSlots]
    apply integral_congr_ae (.of_forall fun r => ?_)
    rw [ih _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    obtain ⟨h₀,h₁,hq,hp⟩ := h u List.mem_cons_self
    simp only [ShortOrderedChart.set, Function.update_comm h₀ r 0 σ,
      Function.update_comm h₁ r 1 (Function.update σ 0 0),
      Function.update_comm hq r q (Function.update (Function.update σ 0 0) 1 1),
      Function.update_comm hp r p (Function.update (Function.update (Function.update σ 0 0) 1 1) c.q q)]

private theorem free_stamps (e : ShortOrderedFour) (R : ShortOrderedRoute) (hR : R ∈ e.c.panels)
    (u : Level) (hu : u ∈ R.freeSlots) : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ e.c.q ∧ u ≠ e.c.p := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hu)
  have hf := e.c.panel.fresh.2 z hz
  have hq : e.c.q ∈ (jointTree (![e.c.q],e.c.p)).forkNodes := by
    rw [initial_arms _ _ false]
    simp [armsTree, forkNodes]
  have hp : e.c.p ∈ (jointTree (![e.c.q],e.c.p)).forkNodes := by
    rw [initial_arms _ _ false]
    simp [armsTree, forkNodes, forestForkNodes]
  exact ⟨hf.1, e.c.panel.slots_top z hz, fun h => hf.2 (h ▸ hq), fun h => hf.2 (h ▸ hp)⟩

private abbrev rowPayoff {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (z : ShortOrderedZ) :=
  endpointCubicTest d.D d.f.ht.1 d.Q id (d.G z) (Heat.Sites.pair a b) (Finset.range 2)

private theorem rowPayoff_borel {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (z : ShortOrderedZ) :
    TreeTestMeasurable (fun _ : Unit => rowPayoff d z) :=
  endpointCubicTest_measurable d.D d.f.ht.1 d.Q id measurable_id
    (fun _ : Unit => d.G z) (fun _ => measurable_const)
    (Heat.Sites.pair a b) (fun w => (pair_abs a b w).le) (Finset.range 2)

private theorem rowPayoff_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (z : ShortOrderedZ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, ‖rowPayoff d z T‖ ≤ C := by
  let G := ∑ w : JointName 1 → Configuration d.D.N, |d.G z w|
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB (w : JointName 1 → Configuration d.D.N) : |d.G z w| ≤ G :=
    Finset.single_le_sum (f := fun w => |d.G z w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  exact ⟨_, by unfold cumulantBound; positivity, fun T => endpointCubicTest_bound d.D d.f.ht.1
    d.Q id (B := 2) zero_le_two hG (fun _ h => h) (d.G z) hB (Heat.Sites.pair a b)
    (fun w => (pair_abs a b w).le) (Finset.range 2) T⟩

private theorem rowPayoff_forward {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (z : ShortOrderedZ)
    (T : ShortOrderedFour.Tree) (hT : T.forward 0) :
    rowPayoff d z T = scalarFactor d.Q d.D.profile.val (Heat.Sites.pair a b) (Finset.range 2) T *
      productMoment d.D d.f.ht.1 (d.G z) (Finset.range 2) T := by
  let S := (shapeOf T).1
  let c := (shapeOf T).2
  have he : S.realize c = T := realize_shapeOf T
  have ho : clockOrdered 0 S c := hT
  have hp : endpointProductMoment d.D d.f.ht.1 id (d.G z) (Finset.range 2) T =
      productMoment d.D d.f.ht.1 (d.G z) (Finset.range 2) T := by
    conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho, mapClocks_id]
    conv_rhs => rw [← he, productMoment, CompactTree.namedEval_realize]
    rfl
  unfold rowPayoff endpointCubicTest
  rw [hp]

private theorem fiber_run {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (l : args) (b : Bool) (z : ShortOrderedZ) :
    d.fiber e l b z =
      (armsTree z.2 (shortOrderedEnd b z) l.1 (fun i => twig (anchorName l.1 i))).run
        d.weights 0 (e.c.slots.map Prod.fst)
          (gated (armNames e l) (patternTree e.c.q e.c.p l.1) (rowPayoff d z)) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let _ : IsFiniteMeasure d.weights.free := by change IsFiniteMeasure d.ν; infer_instance
  let p := shortOrderedEnd b z
  let σ := e.c.set z.2 p id
  let F := gated (armNames e l) (patternTree e.c.q e.c.p l.1) (rowPayoff d z)
  have hq0 := e.c.hq.ne'
  have hp0 := (e.c.hq.trans e.c.hp).ne'
  have hqp := e.c.hp.ne
  have σ₀ : σ 0 = 0 := by simp [σ, ShortOrderedChart.set, Function.update_of_ne, Ne.symm hq0, Ne.symm hp0]
  have σq : σ e.c.q = z.2 := by simp [σ, ShortOrderedChart.set, Function.update_of_ne, hqp]
  have σp : σ e.c.p = p := by simp [σ, ShortOrderedChart.set]
  have hRet : (jointTree (![e.c.q], e.c.p)).retimeClocks σ =
      armsTree z.2 p l.1 (fun i => twig (anchorName l.1 i)) := by
    rw [initial_arms _ _ l.1]
    simp only [armsTree, CompactTree.retimeClocks, CompactForest.retimeClocks, σq, σp, twig]
  have hRun : ((jointTree (![e.c.q], e.c.p)).retimeClocks σ).run d.weights (σ 0)
      (e.c.slots.map Prod.fst) F =
      (e.c.panels.map (fun R => integrateSlots d.ν (R.panel d.weights F) R.freeSlots σ)).sum := by
    obtain ⟨C,hC,hB⟩ := rowPayoff_bound d z
    refine run_panels (w := d.weights) (CompactWeights.ofFree_bounded d.D.s d.ν)
      (CompactWeights.ofFree_left_measurable d.D.s d.ν)
      (CompactWeights.ofFree_right_measurable d.D.s d.ν)
      (gated_measurable _ _ (rowPayoff_borel d z)) hC (fun T => ?_) e.c.panel.fresh σ
    unfold gated
    split
    · exact hB _
    · simpa using hC
  rw [hRet, σ₀] at hRun
  rw [hRun, ShortOrderedData.fiber]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  have htest (τ : Times) : Fits (fun _ _ => True) (armNames e l)
        (patternTree e.c.q e.c.p l.1) (R.tree.retimeClocks τ) ↔
      e.c.active R (Finset.range 2) ∧ e.same l R.tree :=
    (fits_retime _ _ _).trans (route_fits_iff e l R hR).symm
  rw [← integrate_set e.c d.ν z.2 p (R.panel d.weights F) R.freeSlots id (free_stamps e R hR)]
  by_cases h : e.c.active R (Finset.range 2) ∧ e.same l R.tree
  · rw [ite_eq_left h]
    unfold ShortOrderedData.panel
    congr 1
    funext τ
    unfold F Route.panel gated
    simp only [htest, h, and_self, ite_true, rowPayoff, endpointCubicTest, ShortOrderedData.coeff,
      ShortOrderedData.phys, ShortOrderedData.G, mul_assoc, p, a, ShortOrderedFour.b]
  · rw [ite_eq_right h]
    have he : (fun τ : Times => R.panel d.weights F (e.c.set z.2 p τ)) = fun _ => 0 := by
      funext τ
      simp only [Route.panel, F, gated, htest, h, ite_false, mul_zero]
    rw [he, integrateSlots_zero]

private theorem placed_at {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (l : args) (b : Bool) (z : ShortOrderedZ)
    (hqp : z.2 ≤ shortOrderedEnd b z) : d.fiber e l b z = d.placed e l b z := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let _ : IsFiniteMeasure d.weights.free := by change IsFiniteMeasure d.ν; infer_instance
  let q := z.2
  let p := shortOrderedEnd b z
  let T := fun i => twig (anchorName l.1 i)
  let F := rowPayoff d z
  let A := e.arm l
  have h₁ : ∀ i, armNames e l i (T i).labels := fun i =>
    ⟨by simp [T, twig, labels], fun x hx => by
      have he : x = anchorName l.1 i := by simpa [T, twig, labels] using hx
      rw [he, anchor_location]⟩
  have he := run_arms d.weights 0 q p e.c.q e.c.p l.1 (e.c.slots.map Prod.fst) T F (anchorName l.1)
    (receivingArm e l) (anchor_not_inserted e l) h₁
  rw [fiber_run]
  change (armsTree q p l.1 T).run d.weights 0 (e.c.slots.map Prod.fst)
    (gated (armNames e l) (patternTree e.c.q e.c.p l.1) F) = _
  rw [he]
  have hF : ArmBorel (F ∘ armsTree q p l.1) := arms_borel (rowPayoff_borel d z) q p l.1
  have hB : ArmBound (F ∘ armsTree q p l.1) := by
    obtain ⟨C,hC,hb⟩ := rowPayoff_bound d z
    exact fun _ => ⟨C, hC, fun U _ => hb _⟩
  rw [armRun_grouped d.weights (CompactWeights.ofFree_bounded d.D.s d.ν)
    (CompactWeights.ofFree_left_measurable d.D.s d.ν)
    (CompactWeights.ofFree_right_measurable d.D.s d.ν) q p _ T hF hB,
    grouped_tags, grouped_run_eq]
  let clipped (U L R : ShortOrderedFour.Tree) := F (armsTree q p l.1 ![U, T 1, L, R])
  let physical (U L R : ShortOrderedFour.Tree) :=
    let C := shortTwigTree (fun _ => q) 0 A.side U p L R
    scalarFactor d.Q d.D.profile.val (Heat.Sites.pair a ShortOrderedFour.b) (Finset.range 2) C *
      productMoment d.D d.f.ht.1 (d.G z) (Finset.range 2) C
  have samePayoff (U L R : ShortOrderedFour.Tree) (hU : U.forward q)
      (hL : L.forward p) (hR : R.forward p) : clipped U L R = physical U L R := by
    change F (armsTree q p l.1 ![U, T 1, L, R]) = physical U L R
    rw [← twig_arms q p e l U L R]
    apply rowPayoff_forward
    rw [twig_arms q p e l U L R]
    rcases l with ⟨side,swap,ex,ey⟩
    cases side
    · exact ⟨bot_le, hU, trivial, ⟨hqp, hL, hR, trivial⟩, trivial⟩
    · exact ⟨bot_le, trivial, hU, ⟨hqp, hL, hR, trivial⟩, trivial⟩
  let rightRun (payoff : ShortOrderedFour.Tree → ShortOrderedFour.Tree → ShortOrderedFour.Tree → ℝ)
      (U L : ShortOrderedFour.Tree) :=
    (twig (.inl ShortOrderedFour.b)).run d.weights p [A.right] (payoff U L)
  let leftRun (payoff : ShortOrderedFour.Tree → ShortOrderedFour.Tree → ShortOrderedFour.Tree → ℝ)
      (U : ShortOrderedFour.Tree) :=
    (twig (.inl a)).run d.weights p [A.left] (rightRun payoff U)
  change (twig A.old).run d.weights q [A.x,A.y] (leftRun clipped) =
    (twig A.old).run d.weights q [A.x,A.y] (leftRun physical)
  exact run_congr_forward d.weights q _ _ (by trivial) (fun U hU =>
    run_congr_forward d.weights p [A.left] _ (by trivial) (fun L hL =>
      run_congr_forward d.weights p [A.right] _ (by trivial) (fun R hR => samePayoff U L R hU hL hR)))

public theorem ShortOrderedPlacedRows : SKSharp.ShortOrderedPlacedRowsStatement := by
  intro _ s n d k _ e l b
  have ho : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    (d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)).mono (fun _ hz => hz.1)
  filter_upwards [ho] with z hz
  apply placed_at
  cases b
  · exact le_rfl
  · exact hz.le

end
end SKSharp.Short.Proofs
