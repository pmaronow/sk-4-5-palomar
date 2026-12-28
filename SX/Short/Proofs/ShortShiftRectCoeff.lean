module
public import SX.Short.Statements.ShiftWindows
import HeatTwoCoefficient
import HeatTwoCap
import HeatTwoBoxes

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat.CompactShape Heat.CompactTree Heat.Placement SKSharp.Scalar
open Heat.Sites Heat.MarkedNames Heat.Cubic
open SKSharp.Moving (cumulantRectangleCap cumulantRectangleCap_nonneg clampLevel clampLevel_eq)
open scoped Classical Topology

noncomputable section

private theorem rectangle_swap {L : StieltjesFunction Level} {B : ℝ}
    {A : Level → Level → ℝ}
    (h : Moving.Rectangle L L B A) :
    Moving.Rectangle L L B (fun x y => A y x) := by
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨(h.slice y).pos, ?_, ?_⟩
    · intro x
      exact (h.slice x).size y
    · intro x z hxz
      exact (h.increment x z hxz).size y
  · intro y z hyz
    refine ⟨mul_nonneg (h.slice y).pos (sub_nonneg.mpr (L.mono hyz)), ?_, ?_⟩
    · intro x
      exact (h.slice x).inc y z hyz
    · intro x x' hxx'
      have hh := (h.increment x x' hxx').inc y z hyz
      have heq : (A z x' - A y x') - (A z x - A y x) =
          (A z x' - A z x) - (A y x' - A y x) := by ring
      rw [heq]
      calc
        |(A z x' - A z x) - (A y x' - A y x)| ≤
            B * (L x' - L x) * (L z - L y) := hh
        _ = (B * (L z - L y)) * (L x' - L x) := by ring

private theorem change_mono {L : StieltjesFunction Level} {B B' : ℝ}
    {a : Level → ℝ} (h : Moving.Change L B a) (hB : B ≤ B') :
    Moving.Change L B' a :=
  ⟨le_trans h.pos hB, fun x => (h.size x).trans hB,
    fun x y hxy => (h.inc x y hxy).trans
      (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr (L.mono hxy)))⟩

private theorem price_mono (d : ℕ) {a k : ℕ} (hk : a ≤ k) :
    Sides.price d a ≤ Sides.price d k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

private theorem comb_retime {X : Type} (σ : Heat.Placement.Times)
    (x y : X) (p : Level) (b : Heat.Placement.Observations X) :
    (Heat.Placement.combTree x y p b).retimeClocks σ =
      Heat.Placement.combTree x y (σ p) (b.map fun z => (σ z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [Heat.Placement.comb_cons, List.map_cons, Heat.CompactTree.retimeClocks,
      Heat.CompactForest.retimeClocks, Heat.CompactTree.twig, ih]

private theorem short_comb_ordered_weak {X : Type} (x y : X) (p : Level) :
    ∀ (b : Heat.Placement.Observations X) (a : Level),
      List.Pairwise (· ≤ ·) (a :: (b.map Prod.fst ++ [p])) →
      Heat.Deletion.Ordered a (Heat.Placement.combTree x y p b) := by
  intro b
  induction b with
  | nil =>
    intro a h
    have hap : a ≤ p := by simpa using h
    rw [Heat.Placement.comb_empty]
    simp [SKSharp.Scalar.scalarPairTree, Heat.CompactTree.twig,
      Heat.Deletion.Ordered, Heat.Deletion.OrderedForest, hap]
  | cons z b ih =>
    obtain ⟨q,c,d⟩ := z
    intro a h
    have haq : a ≤ q := (List.pairwise_cons.mp h).1 q (by simp)
    have h1 : List.Pairwise (· ≤ ·) (q :: (b.map Prod.fst ++ [p])) :=
      (List.pairwise_cons.mp h).2
    rw [Heat.Placement.comb_cons]
    simp only [Heat.Deletion.Ordered, Heat.Deletion.OrderedForest,
      Heat.CompactTree.twig, true_and, and_true]
    exact ⟨haq, ih q h1⟩

private theorem jointTree_weak_ordered {j : ℕ} (x : JointTimes j)
    (hw : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], (0 : Level) ≤ p) :
    Heat.Deletion.Ordered (0 : Level) (jointTree x) := by
  have hmap : (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    simp [jointPast, List.map_ofFn, Function.comp_def]
  unfold jointTree
  apply short_comb_ordered_weak _ _ _
  rw [hmap]
  exact List.pairwise_cons.mpr ⟨fun y hy => hpos y hy, hw⟩

private def shortDrawCuts : Heat.Placement.Draw → List (Level × Level)
  | .birth u a none => [(a,u)]
  | .birth u a (some b) => [(a,u),(u,b)]
  | _ => []

private theorem shortAllows_cuts (σ : Heat.Placement.Times) (e : Heat.Placement.Draw) :
    e.Allows σ ↔ ∀ v ∈ shortDrawCuts e, σ v.1 < σ v.2 := by
  cases e with
  | stay | join => simp [Heat.Placement.Draw.Allows, shortDrawCuts]
  | birth u a b =>
    cases b <;> simp [Heat.Placement.Draw.Allows, Heat.Placement.Draw.domain, shortDrawCuts,
      show σ u ≤ (1 : Level) from (σ u).property.2]

private theorem shortRoute_allows_cuts {X : Type} (r : Heat.Placement.Route X) (σ : Heat.Placement.Times) :
    r.allowed σ ↔ ∀ v ∈ r.draws.flatMap shortDrawCuts, σ v.1 < σ v.2 := by
  simp only [Heat.Placement.Route.allowed, shortAllows_cuts, List.mem_flatMap]
  aesop

mutual
  private theorem short_weak_step {X : Type} (σ : Heat.Placement.Times) (x : X)
      (u a : Level) (T : Heat.CompactTree X)
      {s : Heat.Placement.Step (Heat.CompactTree X)} (hs : s ∈ Heat.Placement.steps x u a T)
      (hT : Heat.Deletion.Ordered (σ a) (T.retimeClocks σ))
      (hc : ∀ v ∈ shortDrawCuts s.draw, σ v.1 ≤ σ v.2) :
      Heat.Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [Heat.Placement.steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨hc (a,u) (by simp [shortDrawCuts]), trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [Heat.Placement.steps, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨s,hs,rfl⟩ | rfl | rfl
      · exact ⟨hT.1, short_weak_forest_step σ x u p cs hs hT.2 hc⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨hc (a,u) (by simp [shortDrawCuts]),
          ⟨hc (u,p) (by simp [shortDrawCuts]), hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem short_weak_forest_step {X : Type} (σ : Heat.Placement.Times) (x : X)
      (u a : Level) (cs : Heat.CompactForest X)
      {s : Heat.Placement.Step (Heat.CompactForest X)} (hs : s ∈ Heat.Placement.forestSteps x u a cs)
      (hT : Heat.Deletion.OrderedForest (σ a) (cs.retimeClocks σ))
      (hc : ∀ v ∈ shortDrawCuts s.draw, σ v.1 ≤ σ v.2) :
      Heat.Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [Heat.Placement.forestSteps] at hs
    | cons T cs =>
      simp only [Heat.Placement.forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
      · exact ⟨short_weak_step σ x u a T hs hT.1 hc, hT.2⟩
      · exact ⟨hT.1, short_weak_forest_step σ x u a cs hs hT.2 hc⟩
  termination_by structural cs
end

private theorem short_weak_route {X : Type} (σ : Heat.Placement.Times) {a : Level}
    {l : List (X × Level)} {T : Heat.CompactTree X} {r : Heat.Placement.Route X}
    (hr : r ∈ Heat.Placement.routes a l T)
    (hT : Heat.Deletion.Ordered (σ a) (T.retimeClocks σ))
    (hc : ∀ v ∈ r.draws.flatMap shortDrawCuts, σ v.1 ≤ σ v.2) :
    Heat.Deletion.Ordered (σ a) (r.tree.retimeClocks σ) := by
  induction l generalizing T r with
  | nil =>
    obtain rfl : r = ⟨[],T⟩ := by simpa [Heat.Placement.routes] using hr
    exact hT
  | cons e l ih =>
    obtain ⟨x,u⟩ := e
    rw [Heat.Placement.routes] at hr
    obtain ⟨s,hs,hsR⟩ := List.mem_flatMap.mp hr
    obtain ⟨r',hr',he⟩ := List.mem_map.mp hsR
    subst r
    refine ih (r := r') hr' (short_weak_step σ x u a T hs hT (fun v hv => hc v ?_))
      (fun v hv => hc v ?_)
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ hv

private theorem rectangle_mono {L R : StieltjesFunction Level} {B B' : ℝ}
    {A : Level → Level → ℝ} (h : Moving.Rectangle L R B A) (hB : B ≤ B') :
    Moving.Rectangle L R B' A :=
  ⟨fun y => change_mono (h.slice y) hB,
   fun y z hyz => change_mono (h.increment y z hyz)
     (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr (R.mono hyz)))⟩

private theorem fold_update_comm {h : ℕ} (v U : Fin h → Level) {a : Level} (x : Level)
    (L : List (Fin h)) (hL : ∀ i, v i ≠ a) (τ : Heat.Placement.Times) :
    L.foldl (fun τ i => Function.update τ (v i) (U i)) (Function.update τ a x) =
      Function.update (L.foldl (fun τ i => Function.update τ (v i) (U i)) τ) a x := by
  induction L generalizing τ with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [Function.update_comm (hL i).symm, ih]

private theorem fold_value {h : ℕ} (v U : Fin h → Level) (hv : Function.Injective v)
    (L : List (Fin h)) (hL : L.Nodup) (i : Fin h) (hi : i ∈ L) (τ : Heat.Placement.Times) :
    L.foldl (fun τ i => Function.update τ (v i) (U i)) τ (v i) = U i := by
  induction L generalizing τ with
  | nil => simp at hi
  | cons j L ih =>
    simp only [List.foldl_cons]
    obtain ⟨hj, hL'⟩ := List.nodup_cons.mp hL
    by_cases hij : i = j
    · subst hij
      have hne : ∀ k, k ∈ L → v k ≠ v i := fun k hk he => hj ((hv he) ▸ hk)
      have key : ∀ (M : List (Fin h)) (τ' : Heat.Placement.Times), (∀ k ∈ M, v k ≠ v i) →
          M.foldl (fun τ i => Function.update τ (v i) (U i)) (Function.update τ' (v i) (U i)) =
            Function.update (M.foldl (fun τ i => Function.update τ (v i) (U i)) τ') (v i) (U i) := by
        intro M
        induction M with
        | nil => intro _ _; rfl
        | cons k M ihM =>
          intro τ' hM
          simp only [List.foldl_cons]
          rw [Function.update_comm (hM k (by simp)).symm,
            ihM _ (fun k' hk' => hM k' (by simp [hk']))]
      rw [key L τ hne, Function.update_self]
    · exact ih hL' (by simpa [hij] using hi) _

private theorem panel_facts {h a : ℕ} (c : ShortPanel h a) :
    Function.Injective c.v ∧ (∀ i, c.v i ≠ c.p) ∧ (∀ i, c.v i ≠ 0 ∧ c.v i ≠ 1) ∧
      c.p ≠ 0 ∧ c.p ≠ 1 := by
  have ho := List.pairwise_append.mp c.ordered
  have hmono : StrictMono c.v := fun i j hij => List.pairwise_ofFn.mp ho.1 hij
  have hint (q : Level) (hq : q ∈ List.ofFn c.v ++ [c.p]) := c.interior q hq
  have hpm : c.p ∈ List.ofFn c.v ++ [c.p] := by simp
  have hvm (i : Fin h) : c.v i ∈ List.ofFn c.v ++ [c.p] := by simp
  refine ⟨hmono.injective, fun i => (ho.2.2 (c.v i) (by simp) c.p (by simp)).ne,
    fun i => ⟨(hint _ (hvm i)).1.ne', (hint _ (hvm i)).2.ne⟩,
    (hint _ hpm).1.ne', (hint _ hpm).2.ne⟩

private theorem clock_v {h a : ℕ} (c : ShortPanel h a) (U : JointTimes h)
    (τ : Heat.Placement.Times) (i : Fin h) : c.clock U τ (c.v i) = U.1 i := by
  obtain ⟨hinj, hvp, hv01, -, -⟩ := panel_facts c
  dsimp only [ShortPanel.clock]
  rw [Function.update_of_ne (hv01 i).2, Function.update_of_ne (hv01 i).1,
    Function.update_of_ne (hvp i)]
  exact fold_value c.v U.1 hinj _ (List.nodup_finRange h) i (List.mem_finRange i) τ

private theorem clock_p {h a : ℕ} (c : ShortPanel h a) (U : JointTimes h)
    (τ : Heat.Placement.Times) : c.clock U τ c.p = U.2 := by
  obtain ⟨-, -, -, hp0, hp1⟩ := panel_facts c
  dsimp only [ShortPanel.clock]
  rw [Function.update_of_ne hp1, Function.update_of_ne hp0, Function.update_self]

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (U : JointTimes h)
    (τ : Heat.Placement.Times) : c.clock U τ 0 = 0 := by
  dsimp only [ShortPanel.clock]
  rw [Function.update_of_ne (zero_ne_one), Function.update_self]

private theorem clock_pair {h a : ℕ} (c : ShortPanel h a) (U : JointTimes h)
    (σ : Heat.Placement.Times) {t v : Level}
    (ht : (∀ i, c.v i ≠ t) ∧ t ≠ c.p ∧ t ≠ 0 ∧ t ≠ 1)
    (hv : (∀ i, c.v i ≠ v) ∧ v ≠ c.p ∧ v ≠ 0 ∧ v ≠ 1) (x y : Level) :
    c.clock U (pairTimes σ t v x y) = pairTimes (c.clock U σ) t v x y := by
  dsimp only [ShortPanel.clock, pairTimes]
  rw [fold_update_comm c.v U.1 y _ hv.1, fold_update_comm c.v U.1 x _ ht.1]
  rw [Function.update_comm hv.2.1, Function.update_comm hv.2.2.1,
    Function.update_comm hv.2.2.2, Function.update_comm ht.2.1,
    Function.update_comm ht.2.2.1, Function.update_comm ht.2.2.2]

private theorem free_slot {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs)
    {t : Level} (ht : t ∈ R.freeSlots) : (∀ i, c.v i ≠ t) ∧ t ≠ c.p ∧ t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset ht)
  have h1 := c.valid.fresh.2 z hz
  have h2 := c.valid.slots_top z hz
  have h3 : z.2 ∉ (combTree (.inl ((none, false) : JointName h)) (.inl (none, true)) c.p
      (jointPast c.v)).forkNodes := h1.2
  rw [comb_forks] at h3
  refine ⟨fun i he => h3 (Or.inl ?_), fun he => h3 (Or.inr he), h1.1, h2⟩
  rw [← he]
  simp [jointPast, List.map_ofFn, Function.comp_def]

private theorem joint_retime {h a : ℕ} (c : ShortPanel h a) (U : JointTimes h)
    (τ : Heat.Placement.Times) :
    (jointTree (c.v, c.p)).retimeClocks (c.clock U τ) = jointTree U := by
  unfold jointTree
  rw [comb_retime]
  simp only [jointPast, List.map_ofFn, Function.comp_def, clock_v, clock_p]

private theorem open_ordered {h : ℕ} (c : ShortPanel h 2) {R : ShortRoute h} (hR : R ∈ c.rs)
    (U : JointTimes h) (hU : (List.ofFn U.1 ++ [U.2]).Pairwise (· ≤ ·))
    (hU0 : ∀ p ∈ List.ofFn U.1 ++ [U.2], (0 : Level) ≤ p)
    (τ : Heat.Placement.Times) (hl : c.legal R U τ) :
    Heat.Deletion.Ordered 0 (R.tree.retimeClocks (c.clock U τ)) := by
  have h0 : c.clock U τ 0 = 0 := clock_zero c U τ
  have hT : Heat.Deletion.Ordered (c.clock U τ 0)
      ((jointTree (c.v, c.p)).retimeClocks (c.clock U τ)) := by
    rw [h0, joint_retime]
    exact jointTree_weak_ordered U hU hU0
  have hcut := (shortRoute_allows_cuts R (c.clock U τ)).mp hl
  have := short_weak_route (c.clock U τ) hR hT (fun v hv => le_of_lt (hcut v hv))
  rwa [h0] at this

private theorem closure_ordered {X : Type} (σ : Heat.Placement.Times) (u v : Level)
    (T : Heat.CompactTree X) {E F : Set Level}
    (ho : ∀ x ∈ E, ∀ y ∈ F, Heat.Deletion.Ordered 0 (T.retimeClocks (pairTimes σ u v x y))) :
    ∀ x ∈ closure E, ∀ y ∈ closure F,
      Heat.Deletion.Ordered 0 (T.retimeClocks (pairTimes σ u v x y)) := by
  intro x hx y hy
  have h₁ (r : Level) : Continuous (fun s => pairTimes σ u v r s) :=
    continuous_const.update v continuous_id
  have hc : Continuous (fun r => Function.update σ u r) := continuous_const.update u continuous_id
  have h₂ : Continuous (fun r => pairTimes σ u v r y) := hc.update v continuous_const
  refine closure_minimal (t := {r | Heat.Deletion.Ordered 0
    (T.retimeClocks (pairTimes σ u v r y))}) ?_ (closed_ordered T _ _ h₂ continuous_const) hx
  intro r hr
  exact closure_minimal (fun s hs => ho r hr s hs)
    (closed_ordered T _ (fun _ => 0) (h₁ r) continuous_const) hy

private theorem pair_swap (σ : Heat.Placement.Times) {t v : Level} (htv : t ≠ v) (x y : Level) :
    pairTimes σ v t y x = pairTimes σ t v x y := by
  unfold pairTimes
  exact Function.update_comm htv.symm y x σ

private theorem rect_ordered {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (d : ShortShiftDiagram h) {R : ShortRoute h} (hR : R ∈ d.c.rs) (e : d.Fork R)
    {r' s' : Fin e.m} (hrs : r' < s') {t v : Level}
    (ht : t ∈ (e.T r').forkNodes) (hv : v ∈ (e.T s').forkNodes)
    (σ₀ : Heat.Placement.Times) {i b j l : Level} (hib : i ≤ b) (hjl : j ≤ l)
    (hOrd : ∀ x ∈ Icc i b, ∀ y ∈ Icc j l,
      Heat.Deletion.Ordered 0 (R.tree.retimeClocks (pairTimes σ₀ t v x y))) :
    Moving.Rectangle (placementClock x.D f.hc x.geometry.2.2.1)
      (placementClock x.D f.hc x.geometry.2.2.1)
      (routePairCap (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc)
        ((jointTree (d.c.v, d.c.p)).size + 2 * d.c.tags.length) d.c.tags.length
        (Finset.range 2).card)
      (fun a c => panelCoefficient x.D (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc)
        ((none, false) : JointName h) (none, true) (Finset.range 2) R
        (pairTimes σ₀ t v (clampLevel i b a) (clampLevel j l c))) := by
  obtain ⟨E, F, G, he, hs⟩ := e.frame.separate hrs ht hv
  have hNames : R.tree.labels = (active (Finset.range 2)).val := d.c.valid.route_labels hR
  have hrect := panelCoefficient_rectangle x.D f.hm f.ht f.hc x.geometry.2.2.1
    ((none, false) : JointName h) (none, true) (by simp) (Finset.range 2) R σ₀ he hs hNames
    hib hjl hOrd
  exact rectangle_mono hrect (panelCap_le _ (Finset.range 2) hR e.frame r' s')

private theorem coeff_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (c : ShortPanel h 2) (R : ShortRoute h) (U : JointTimes h)
    (τ : Heat.Placement.Times) (hl : c.legal R U τ) :
    c.coeff f R U τ = panelCoefficient x.D (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc)
      ((none, false) : JointName h) (none, true) (Finset.range 2) R (c.clock U τ) := by
  unfold ShortPanel.coeff panelCoefficient ShortPanel.tree
  rw [Route.factor_eq, ite_eq_left (show R.allowed (c.clock U τ) from hl)]

private theorem rect_main {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (d : ShortShiftDiagram h) {R : ShortRoute h} (hR : R ∈ d.c.rs) (e : d.Fork R)
    (U : JointTimes h) (hU : (List.ofFn U.1 ++ [U.2]).Pairwise (· ≤ ·))
    (hU0 : ∀ p ∈ List.ofFn U.1 ++ [U.2], (0 : Level) ≤ p)
    (σ : Heat.Placement.Times) {r' s' : Fin e.m} (hboth : BothInside e.T d.i d.j r' s')
    (htv : internalTime (e.T r') d.i ≠ internalTime (e.T s') d.j)
    (htf : internalTime (e.T r') d.i ∈ R.freeSlots)
    (hvf : internalTime (e.T s') d.j ∈ R.freeSlots)
    {i b j l : Level} (hib : i < b) (hjl : j < l)
    (hopen : ∀ q ∈ Ioo i b, ∀ p ∈ Ioo j l, d.c.legal R U
      (pairTimes σ (internalTime (e.T r') d.i) (internalTime (e.T s') d.j) q p)) :
    ∃ g, Moving.Rectangle (placementClock x.D f.hc x.geometry.2.2.1)
      (placementClock x.D f.hc x.geometry.2.2.1)
      (routePairCap (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc)
        ((jointTree (d.c.v, d.c.p)).size + 2 * d.c.tags.length) d.c.tags.length
        (Finset.range 2).card) g ∧
      ∀ q ∈ Ioo i b, ∀ p ∈ Ioo j l, g q p = d.c.coeff f R U
        (pairTimes σ (internalTime (e.T r') d.i) (internalTime (e.T s') d.j) q p) := by
  set t := internalTime (e.T r') d.i with htdef
  set v := internalTime (e.T s') d.j with hvdef
  have ht : t ∈ (e.T r').forkNodes := frame_slot e.frame hboth.left
  have hv : v ∈ (e.T s').forkNodes := frame_slot e.frame hboth.right
  have hft := free_slot d.c hR htf
  have hfv := free_slot d.c hR hvf
  set σ₀ := d.c.clock U σ with hσ₀
  have hpair (x y : Level) : d.c.clock U (pairTimes σ t v x y) = pairTimes σ₀ t v x y :=
    clock_pair d.c U σ hft hfv x y
  have hOrd : ∀ x ∈ Icc i b, ∀ y ∈ Icc j l,
      Heat.Deletion.Ordered 0 (R.tree.retimeClocks (pairTimes σ₀ t v x y)) := by
    have h := closure_ordered σ₀ t v R.tree (E := Ioo i b) (F := Ioo j l) (fun x hx y hy => by
      rw [← hpair]
      exact open_ordered d.c hR U hU hU0 _ (hopen x hx y hy))
    rw [closure_Ioo hib.ne, closure_Ioo hjl.ne] at h
    exact h
  have hval (q : Level) (hq : q ∈ Ioo i b) (p : Level) (hp : p ∈ Ioo j l) :
      panelCoefficient x.D (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc)
        ((none, false) : JointName h) (none, true) (Finset.range 2) R (pairTimes σ₀ t v q p) =
      d.c.coeff f R U (pairTimes σ t v q p) := by
    rw [coeff_eq f d.c R U _ (hopen q hq p hp), hpair]
  rcases lt_or_gt_of_ne hboth.diff with hrs | hsr
  · refine ⟨_, rect_ordered f d hR e hrs ht hv σ₀ hib.le hjl.le hOrd, fun q hq p hp => ?_⟩
    try beta_reduce
    rw [clampLevel_eq (Ioo_subset_Icc_self hq), clampLevel_eq (Ioo_subset_Icc_self hp)]
    exact hval q hq p hp
  · have hOrd' : ∀ y ∈ Icc j l, ∀ x ∈ Icc i b,
        Heat.Deletion.Ordered 0 (R.tree.retimeClocks (pairTimes σ₀ v t y x)) := by
      intro y hy x hx
      rw [pair_swap σ₀ htv]
      exact hOrd x hx y hy
    have hrect := rect_ordered f d hR e hsr hv ht σ₀ hjl.le hib.le hOrd'
    refine ⟨_, rectangle_swap hrect, fun q hq p hp => ?_⟩
    try beta_reduce
    rw [clampLevel_eq (Ioo_subset_Icc_self hq), clampLevel_eq (Ioo_subset_Icc_self hp),
      pair_swap σ₀ htv]
    exact hval q hq p hp

private theorem route_cap_bound {nn : ℕ} (Q : Heat.CompactRow nn) {c0 : ℝ}
    (h0 : 0 ≤ Q.scalarRate) (hb : Q.scalarRate ≤ c0) (M : ℕ) :
    routePairCap Q M 4 2 ≤ (4 * Real.exp c0) ^ (40 * M + 37) := by
  set Λ := 4 * Real.exp c0 with hΛ
  set β := Real.sqrt Q.scalarRate with hβdef
  have hβ2 : β ^ 2 = Q.scalarRate := Real.sq_sqrt h0
  have hE1 : 1 ≤ Real.exp (β ^ 2) := Real.one_le_exp (sq_nonneg β)
  have hE0 : Real.exp (β ^ 2) ≤ Real.exp c0 := Real.exp_le_exp.mpr (hβ2 ▸ hb)
  have hΛ4 : 4 ≤ Λ := by rw [hΛ]; linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hEΛ : Real.exp (β ^ 2) ≤ Λ := by rw [hΛ]; linarith
  have hβΛ : β ^ 2 ≤ Λ := by
    have := Real.add_one_le_exp (β ^ 2)
    linarith
  have hM2 : (M : ℝ) + 1 ≤ 2 ^ M := by
    have : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
    exact_mod_cast this
  have hMΛ : (M : ℝ) + 1 ≤ Λ ^ M :=
    hM2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) M)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hMΛ' : (M : ℝ) ≤ Λ ^ M := by linarith
  have hT : scalarTreeSlopeCap β M * Real.exp (β ^ 2) ≤ Λ ^ (2 * M + 1) := by
    unfold scalarTreeSlopeCap
    calc (M : ℝ) * Real.exp (β ^ 2) ^ M * Real.exp (β ^ 2) ≤ Λ ^ M * Λ ^ M * Λ := by
          gcongr
      _ = Λ ^ (2 * M + 1) := by ring
  have hT0 : 0 ≤ scalarTreeSlopeCap β M * Real.exp (β ^ 2) := by
    unfold scalarTreeSlopeCap; positivity
  have hS : scalarMovingSlopeCap β M M * 3 ≤ Λ ^ (6 * M + 4) := by
    unfold scalarMovingSlopeCap
    have hb2 : β ^ 2 / 2 ≤ Λ := by nlinarith [sq_nonneg β]
    calc β ^ 2 / 2 * ((M : ℝ) ^ 2 * (scalarTreeSlopeCap β M * Real.exp (β ^ 2)) ^ 2) * 3
        ≤ Λ * ((Λ ^ M) ^ 2 * (Λ ^ (2 * M + 1)) ^ 2) * Λ := by
          gcongr
          linarith
      _ = Λ ^ (6 * M + 4) := by ring
  set uu := scalarMovingSlopeCap β M M * 3 with huu
  have hu0 : 0 ≤ uu := mul_nonneg (scalarMovingSlopeCap_nonneg _ _ _) (by norm_num)
  set N := 6 * M + 4 with hN
  have hA : scalarArmRectangleCap uu uu ≤ Λ ^ (2 * N) := by
    unfold scalarArmRectangleCap
    have h1 : (1 : ℝ) ≤ Λ ^ (2 * N) := one_le_pow₀ hΛ1
    have hN1 : Λ ^ N ≤ Λ ^ (2 * N) := pow_le_pow_right₀ hΛ1 (by omega)
    have h2 : uu ≤ Λ ^ (2 * N) := hS.trans hN1
    have h3 : uu * uu ≤ Λ ^ (2 * N) := by
      calc uu * uu ≤ Λ ^ N * Λ ^ N := mul_le_mul hS hS hu0 (by positivity)
        _ = Λ ^ (2 * N) := by ring
    simp only [max_le_iff]
    exact ⟨h1, h2, h2, h3⟩
  have hC : cumulantRectangleCap (scalarArmRectangleCap uu uu) 2 ≤ Λ ^ (6 * N + 4) := by
    have hB1 : 1 ≤ scalarArmRectangleCap uu uu := one_le_scalarArmRectangleCap _ _
    refine (cumulantRectangleCap_increasing 2 (by linarith) hA).trans ?_
    set B := Λ ^ (2 * N) with hBdef
    have hB : 1 ≤ B := one_le_pow₀ hΛ1
    have he : Λ ^ (6 * N + 4) = Λ ^ 4 * B ^ 3 := by rw [hBdef]; ring
    have h256 : (256 : ℝ) ≤ Λ ^ 4 := by
      calc (256 : ℝ) = 4 ^ 4 := by norm_num
        _ ≤ Λ ^ 4 := by gcongr
    have hB2 : B ≤ B ^ 2 := by nlinarith
    have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith
    have hB30 : 0 ≤ B ^ 3 := by positivity
    rw [he]
    have hcap : cumulantRectangleCap B 2 = B + 16 * B ^ 2 + 128 * B ^ 3 := by
      simp only [cumulantRectangleCap]
      ring
    rw [hcap]
    have h1 : B + 16 * B ^ 2 + 128 * B ^ 3 ≤ 256 * B ^ 3 := by nlinarith
    have h2 : 256 * B ^ 3 ≤ Λ ^ 4 * B ^ 3 := mul_le_mul_of_nonneg_right h256 hB30
    linarith
  have hD : 4 * ((4 : ℝ) ^ 4 * (1 + 3 * (1 + (M : ℝ))) ^ 4) ≤ Λ ^ (4 * M + 9) := by
    have h1 : 1 + 3 * (1 + (M : ℝ)) ≤ Λ ^ (M + 1) := by
      calc 1 + 3 * (1 + (M : ℝ)) ≤ 4 * ((M : ℝ) + 1) := by linarith
        _ ≤ Λ * Λ ^ M := by gcongr
        _ = Λ ^ (M + 1) := by ring
    have h2 : (4 : ℝ) * 4 ^ 4 ≤ Λ ^ 5 := by
      calc (4 : ℝ) * 4 ^ 4 = 4 ^ 5 := by norm_num
        _ ≤ Λ ^ 5 := by gcongr
    calc 4 * ((4 : ℝ) ^ 4 * (1 + 3 * (1 + (M : ℝ))) ^ 4)
        = ((4 : ℝ) * 4 ^ 4) * (1 + 3 * (1 + (M : ℝ))) ^ 4 := by ring
      _ ≤ Λ ^ 5 * (Λ ^ (M + 1)) ^ 4 := by gcongr
      _ = Λ ^ (4 * M + 9) := by ring
  have hC0 : 0 ≤ cumulantRectangleCap (scalarArmRectangleCap uu uu) 2 :=
    cumulantRectangleCap_nonneg (zero_le_one.trans (one_le_scalarArmRectangleCap _ _)) _
  unfold routePairCap
  dsimp only
  calc 4 * ((4 : ℝ) ^ 4 * (1 + 3 * (1 + (M : ℝ))) ^ 4) *
        cumulantRectangleCap (scalarArmRectangleCap uu uu) 2
      ≤ Λ ^ (4 * M + 9) * Λ ^ (6 * N + 4) := mul_le_mul hD hC hC0 (by positivity)
    _ = Λ ^ (40 * M + 37) := by rw [hN]; ring

private theorem rate_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x) :
    (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc).scalarRate ≤ 2 * s.β ^ 2 := by
  rw [Heat.CompactRow.ofTrial_scalarRate x.D f.hm f.size f.ht f.hc]
  have hβ : x.D.β = s.β := x.time.2.1
  have hN : 1 ≤ (x.D.N : ℝ) := by exact_mod_cast x.D.positiveSize
  have h := (le_abs_self _).trans (scalarSpeed_error_le x.D)
  have h' : x.D.β ^ 2 / (x.D.N : ℝ) ≤ x.D.β ^ 2 := div_le_self (sq_nonneg _) hN
  rw [← hβ]
  linarith

private theorem cap_constant (s : ShortScope) : ∃ K : ℕ, ∀ {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (h m k : ℕ), h ≤ m + 2 → K ≤ k →
    routePairCap (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc) (3 * h + 3 + 2 * 4) 4 2 ≤
      Sides.price m k := by
  set Λ := 4 * Real.exp (2 * s.β ^ 2) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have := Real.one_le_exp (show 0 ≤ 2 * s.β ^ 2 by positivity)
    rw [hΛ]; linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (Λ ^ 717) (by norm_num : (1 : ℝ) < 2)
  refine ⟨K, ?_⟩
  intro n x f h m k hh hk
  have h0 : 0 ≤ (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc).scalarRate :=
    (Heat.CompactRow.ofTrial x.D f.hm f.ht f.hc).scalarRate_pos.le
  refine (route_cap_bound _ h0 (rate_bound f) _).trans ?_
  rw [← hΛ]
  have hexp : 40 * (3 * h + 3 + 2 * 4) + 37 ≤ 717 * (m + 1) := by omega
  calc Λ ^ (40 * (3 * h + 3 + 2 * 4) + 37) ≤ Λ ^ (717 * (m + 1)) :=
        pow_le_pow_right₀ hΛ1 hexp
    _ = (Λ ^ 717) ^ (m + 1) := by rw [pow_mul]
    _ ≤ ((2 : ℝ) ^ K) ^ (m + 1) := by gcongr
    _ = (2 : ℝ) ^ (K * (m + 1)) := by rw [pow_mul]
    _ ≤ (2 : ℝ) ^ (k * (m + 1) ^ 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
        exact Nat.mul_le_mul hk this

private theorem panel_sizes {h : ℕ} (d : ShortShiftDiagram h) :
    (jointTree (d.c.v, d.c.p)).size = 3 * h + 3 ∧ d.c.tags.length = 4 := by
  refine ⟨?_, ?_⟩
  · unfold jointTree
    rw [comb_size]
    simp [jointPast]
  · have := congrArg List.length d.order
    simpa [marks] using this

public theorem ShortShiftRectCoeff : SKSharp.ShortShiftRectCoeffStatement := by
  intro _hnorm Z _ s a
  obtain ⟨K, hK⟩ := cap_constant s
  filter_upwards [eventually_ge_atTop K] with k hk
  refine Filter.Eventually.of_forall ?_
  intro n x _hx u _hu f w _hw hlocal d R hreg e
  have hR : R ∈ d.c.rs := hreg.1.1
  have hstage : u.Stage w := hlocal.2.1
  filter_upwards [hstage.2.2] with z hz
  intro σ t v ht hv htv hArms i b j l hib hjl hopen
  obtain ⟨r', s', hboth, rfl, rfl⟩ := hArms
  have hup : u.upper w true z ∈ jointDomain x.D (u.len w) (· ≤ ·) := hz.2.2.2.2.2.2.2 true
  have hU0 : ∀ p ∈ List.ofFn (u.upper w true z).1 ++ [(u.upper w true z).2], (0 : Level) ≤ p :=
    fun p hp => (hup.2 p hp).1.1.le
  obtain ⟨g, hg, heq⟩ := rect_main f d hR e (u.upper w true z) hup.1 hU0 σ hboth htv ht hv
    hib hjl (fun q hq p hp => (hopen q hq p hp).2 true)
  refine ⟨g, rectangle_mono hg ?_, heq⟩
  obtain ⟨hsize, hlen⟩ := panel_sizes d
  rw [hsize, hlen, Finset.card_range]
  have hh : u.len w ≤ w.length + 2 := by
    unfold ShortRun.len ShortRun.seed
    split <;> omega
  exact hK f (u.len w) w.length k hh hk

end

end SKSharp.Short.Proofs
