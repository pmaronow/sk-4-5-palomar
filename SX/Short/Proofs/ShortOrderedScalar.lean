module
public import SX.Short.Statements.OrderedPanels
import KNamedScalarCumulantMove
import HeatCubicMultiplier
import PlacementMultiplicity
import PlacementWindow
import PlacementWeight
import PlacementCombFrame
import HeatCombPanel
import KScalarNativeWeights
import SitesPrices

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Multiset SKUpper
open Heat Heat.CompactTree Heat.Spine Heat.Placement Heat.Sites Heat.MarkedNames
open Heat.CompactShape Heat.Cubic Scalar Cavity UpperFlank Thermal
open scoped Classical

noncomputable section

set_option maxHeartbeats 600000

private abbrev X := Name (JointName 1)
private abbrev Tree := CompactTree X

mutual
  private theorem weak_step {Y : Type} (σ : Times) (x : Y) (u a : ClockLevel) (T : CompactTree Y)
      {s : Step (CompactTree Y)} (hs : s ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hA : s.draw.Allows σ) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · trivial
      · simp only [Draw.Allows,Draw.domain,Set.mem_Ioc] at hA
        exact ⟨hA.1.le,trivial,trivial,trivial⟩
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · exact ⟨hT.1,weak_forest σ x u p cs hd hT.2 hA⟩
      · exact ⟨hT.1,trivial,hT.2⟩
      · simp only [Draw.Allows,Draw.domain,Set.mem_Ioo] at hA
        exact ⟨hA.1.le,⟨hA.2.le,hT.2⟩,trivial,trivial⟩
  termination_by structural T

  private theorem weak_forest {Y : Type} (σ : Times) (x : Y) (u a : ClockLevel) (cs : CompactForest Y)
      {s : Step (CompactForest Y)} (hs : s ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (hA : s.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · exact ⟨weak_step σ x u a T hd hT.1 hA,hT.2⟩
      · exact ⟨hT.1,weak_forest σ x u a cs hd hT.2 hA⟩
  termination_by structural cs
end

private theorem weak_route {Y : Type} (σ : Times) {a : ClockLevel} {l : List (Y × ClockLevel)}
    {T : CompactTree Y} {R : Route Y} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hA : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    have hA' : s.draw.Allows σ ∧ r.allowed σ := by
      simpa only [Route.cons,Route.allowed,List.forall_mem_cons] using hA
    exact ih (R := r) hr (weak_step σ x u a T hs hT hA'.1) hA'.2

private def current (p : Level) (L R : Tree) : Tree :=
  .fork p (.cons L (.cons R .nil))

private def previous (q : Level) (C D V : Tree) : Tree :=
  .fork q (.cons C (.cons D (.cons V .nil)))

private theorem joint_shape (q p : Level) :
    jointTree (![q],p) = previous q (twig (.inl (some 0,false))) (twig (.inl (some 0,true)))
      (current p (twig (.inl (none,false))) (twig (.inl (none,true)))) := by
  simp only [jointTree, jointPast, List.ofFn_succ, List.ofFn_zero, combTree, comb]
  rfl

private theorem base_size (q p : Level) : (jointTree (![q],p)).size = 6 := by
  rw [joint_shape]
  rfl

private def base {a : ℕ} (c : ShortOrderedChart a) (q : Level) (σ : Times) : Times :=
  Function.update (Function.update (Function.update σ 0 0) 1 1) c.q q

private theorem set_eq {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ = Function.update (base c q σ) c.p p := rfl

private theorem base_values {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    Function.update (base c q σ) c.p p 0 = 0 ∧
      Function.update (base c q σ) c.p p c.q = q ∧
      Function.update (base c q σ) c.p p c.p = p := by
  have h0q := c.hq.ne
  have h0p := (c.hq.trans c.hp).ne
  exact ⟨by simp [base, h0q, h0p], by simp [base, c.hp.ne], by simp⟩

private theorem slot_length {a : ℕ} (c : ShortOrderedChart a) : c.slots.length = 2 * a := by
  have h := congrArg List.length c.panel.tags_eq
  rw [List.length_map, tags_len (fun _ => rfl), Finset.card_range] at h
  exact h

private theorem free_slot_facts {a : ℕ} (c : ShortOrderedChart a)
    {R : ShortOrderedRoute} (hR : R ∈ c.panels) {u : ClockLevel} (hu : u ∈ R.freeSlots) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p := by
  change R ∈ routes 0 c.slots (jointTree (![c.q], c.p)) at hR
  obtain ⟨z, hz, hzu⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hu)
  subst u
  have hf := c.panel.fresh.2 z hz
  have htop := c.panel.slots_top z hz
  have hqmem : (c.q : ClockLevel) ∈ (jointTree (![c.q], c.p)).forkNodes := by
    change (c.q : ClockLevel) ∈
      (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) c.p (jointPast (![c.q]))).forkNodes
    rw [comb_forks]
    simp [jointPast]
  have hpmem : (c.p : ClockLevel) ∈ (jointTree (![c.q], c.p)).forkNodes := by
    change (c.p : ClockLevel) ∈
      (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) c.p (jointPast (![c.q]))).forkNodes
    rw [comb_forks]
    exact Or.inr rfl
  refine ⟨hf.1, htop, ?_, ?_⟩
  · intro he
    apply hf.2
    rw [he]
    exact hqmem
  · intro he
    apply hf.2
    rw [he]
    exact hpmem

private theorem current_slot {a : ℕ} (c : ShortOrderedChart a)
    {R : ShortOrderedRoute} (hR : R ∈ c.panels) :
    R.tree.windowForks {(c.p : ClockLevel)} = (c.p : ClockLevel) ::ₘ 0 := by
  change R ∈ routes 0 c.slots
    (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) c.p (jointPast (![c.q]))) at hR
  have hd : ((combTree (Sum.inl (none, false)) (Sum.inl (none, true)) (c.p : ClockLevel)
      (jointPast (![c.q]))).windowForks univ).Nodup := by
    rw [comb_clocks, Multiset.add_comm, Multiset.cons_add, zero_add]
    exact c.panel.unique
  have h₀ := route_unique_clocks c.panel.fresh hR hd
  exact unique_slot h₀ ((route_has_slot hR _).mpr (Or.inr ((comb_forks _).mpr (Or.inr rfl))))

private theorem pivot_lt_fresh {σ : Times} {cp q r top v t : ClockLevel}
    (hv : v ≠ cp) (hsep : σ v < q ∨ top < σ v) (hqr : q ≤ r) (hrt : r ≤ top) :
    (Function.update σ cp q t < Function.update σ cp q v ↔
      Function.update σ cp r t < Function.update σ cp r v) ∧
    (Function.update σ cp q v < Function.update σ cp q t ↔
      Function.update σ cp r v < Function.update σ cp r t) := by
  by_cases ht : t = cp
  · subst t
    simp only [Function.update_self, Function.update_of_ne hv]
    rcases hsep with hlo | hhi
    · have hlo' : σ v < r := hlo.trans_le hqr
      exact ⟨iff_of_false (fun h => (hlo.asymm h).elim) (fun h => (hlo'.asymm h).elim),
        iff_of_true hlo hlo'⟩
    · have hhi' : q < σ v := lt_of_le_of_lt (hqr.trans hrt) hhi
      have hhi'' : r < σ v := lt_of_le_of_lt hrt hhi
      exact ⟨iff_of_true hhi' hhi'', iff_of_false (fun h => (hhi'.asymm h).elim)
        (fun h => (hhi''.asymm h).elim)⟩
  · simp only [Function.update_of_ne ht, Function.update_of_ne hv]
    simp

private theorem draw_allows_pivot {σ : Times} {cp q r top : ClockLevel} (d : Draw)
    (hsep : ∀ v ∈ d.fresh, v ≠ cp ∧ (σ v < q ∨ top < σ v))
    (hqr : q ≤ r) (hrt : r ≤ top) :
    d.Allows (Function.update σ cp q) ↔ d.Allows (Function.update σ cp r) := by
  cases d with
  | stay => simp [Draw.Allows]
  | join p k => simp [Draw.Allows]
  | birth v a b =>
      have hv : v ≠ cp := (hsep v (by simp [Draw.fresh])).1
      have hs : σ v < q ∨ top < σ v := (hsep v (by simp [Draw.fresh])).2
      cases b with
      | none =>
        simp only [Draw.Allows, Draw.domain, Set.mem_Ioc]
        have h₁ := (pivot_lt_fresh (t := a) hv hs hqr hrt).1
        have h₂ : Function.update σ cp q v ≤ 1 ∧ Function.update σ cp r v ≤ 1 :=
          ⟨(Function.update σ cp q v).property.2, (Function.update σ cp r v).property.2⟩
        constructor
        · exact fun h => ⟨h₁.mp h.1, h₂.2⟩
        · exact fun h => ⟨h₁.mpr h.1, h₂.1⟩
      | some b =>
        simp only [Draw.Allows, Draw.domain, Set.mem_Ioo]
        exact and_congr (pivot_lt_fresh (t := a) hv hs hqr hrt).1
          (pivot_lt_fresh (t := b) hv hs hqr hrt).2

private theorem route_allowed_pivot {Y : Type} {R : Route Y} {cp q r top : ClockLevel} (τ σ : Times)
    (hfree : ∀ v ∈ R.freeSlots, τ v = σ v ∧ (σ v < q ∨ top < σ v) ∧ v ≠ cp)
    (hqr : q ≤ r) (hrt : r ≤ top) :
    R.allowed (Function.update τ cp q) ↔ R.allowed (Function.update τ cp r) := by
  have key (d : Draw) (hd : d ∈ R.draws) :
      d.Allows (Function.update τ cp q) ↔ d.Allows (Function.update τ cp r) := by
    apply draw_allows_pivot d (fun v hv => ?_) hqr hrt
    have hvR : v ∈ R.freeSlots := by
      simp only [Route.freeSlots, List.mem_flatMap]
      exact ⟨d, hd, hv⟩
    obtain ⟨he, hs, hne⟩ := hfree v hvR
    exact ⟨hne, by rw [he]; exact hs⟩
  unfold Route.allowed
  exact ⟨fun h d hd => (key d hd).mp (h d hd), fun h d hd => (key d hd).mpr (h d hd)⟩

private theorem legal_iff {a : ℕ} (c : ShortOrderedChart a)
    {R : ShortOrderedRoute} (hR : R ∈ c.panels) (z : ShortOrderedZ) (σ : Times)
    (hno : ¬ShortOrderedChart.hit R z σ) {r : Level} (hr : r ∈ Icc z.2 z.1) :
    c.legal R z.2 z.2 σ ↔ c.legal R z.2 r σ := by
  have hfree (v : ClockLevel) (hv : v ∈ R.freeSlots) :
      base c z.2 σ v = σ v ∧ (σ v < z.2 ∨ z.1 < σ v) ∧ v ≠ c.p := by
    obtain ⟨h0, h1, hq, hp⟩ := free_slot_facts c hR hv
    have he : base c z.2 σ v = σ v := by
      simp [base, Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne hq]
    have hout : σ v < z.2 ∨ z.1 < σ v := by
      have hx : ¬ σ v ∈ Icc z.2 z.1 := fun h => hno ⟨v, hv, h⟩
      rcases lt_or_ge (σ v) z.2 with hlt | hge
      · exact Or.inl hlt
      · right
        by_contra hnot
        exact hx ⟨hge, le_of_not_gt hnot⟩
    exact ⟨he, hout, hp⟩
  exact route_allowed_pivot (base c z.2 σ) σ hfree hr.1 hr.2

private theorem weights_bounded {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    d.weights.Bounded 1 (d.ν.real univ) := by
  let ν := freeMeasure d.D
  let : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  have hs : d.D.s ∈ Icc (0:ℝ) 1 := ⟨d.D.floorRange.1.le,d.D.floorRange.2.trans (by norm_num)⟩
  have hR (q : ClockLevel) : d.weights.right q = cdf d.D q :=
    (nativeScalarWeights_right_eq_ofFree d.D.profile.val d.D.s hs d.D.profile.property q).symm
  have hL0 (q : ClockLevel) : 0 ≤ d.weights.left q := add_nonneg hs.1 measureReal_nonneg
  have hLR (q : ClockLevel) : d.weights.left q ≤ d.weights.right q :=
    add_le_add_right (measureReal_mono Iio_subset_Iic_self (measure_ne_top ν _)) _
  have hR1 (q : ClockLevel) : d.weights.right q ≤ 1 := by
    rw [hR]; exact Paper.parisiCDF_le_one _ _
  refine ⟨zero_le_one, measureReal_nonneg, fun q => ?_, fun q => ?_, le_rfl⟩
  · rw [Real.norm_of_nonneg (hL0 q)]; exact (hLR q).trans (hR1 q)
  · rw [Real.norm_of_nonneg ((hL0 q).trans (hLR q))]; exact hR1 q

private theorem nu_finite {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    IsFiniteMeasure d.weights.free := by
  change IsFiniteMeasure (freeMeasure d.D)
  unfold freeMeasure; infer_instance

private theorem pair_le_one (w : JointName 1 → Bool) :
    |pair (O := JointName 1) (none,false) (none,true) w| ≤ 1 :=
  (pair_abs _ _ w).le

private theorem cb_le {a : ℕ} (ha : a ≤ 4) : cumulantBound (Finset.range a) ≤ 2 ^ 25 := by
  unfold cumulantBound
  rw [Finset.card_range]
  have : (a + 1) ^ 2 ≤ 25 := by nlinarith
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) this

private theorem wt_le {L : ℕ} (hL : L ≤ 8) {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 23) :
    (1 + K * 1) ^ L ≤ (24:ℝ) ^ 8 := by
  rw [mul_one]
  calc (1 + K) ^ L ≤ (24:ℝ) ^ L := pow_le_pow_left₀ (by linarith) (by linarith) L
    _ ≤ (24:ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hL

private theorem capBeta_mono {b β : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (n m : ℕ) :
    scalarMovingSlopeCap b n m ≤ scalarMovingSlopeCap β n m := by
  unfold scalarMovingSlopeCap scalarTreeSlopeCap
  have h2 : b^2 ≤ β^2 := pow_le_pow_left₀ hb hbβ 2
  have hE : Real.exp (b^2) ≤ Real.exp (β^2) := Real.exp_le_exp.mpr h2
  have hEb : 0 ≤ Real.exp (b^2) := (Real.exp_pos _).le
  have hEp : (Real.exp (b^2))^m ≤ (Real.exp (β^2))^m := pow_le_pow_left₀ hEb hE m
  have hT : (m:ℝ) * (Real.exp (b^2))^m ≤ (m:ℝ) * (Real.exp (β^2))^m :=
    mul_le_mul_of_nonneg_left hEp (Nat.cast_nonneg m)
  have hX : (m:ℝ) * (Real.exp (b^2))^m * Real.exp (b^2)
      ≤ (m:ℝ) * (Real.exp (β^2))^m * Real.exp (β^2) :=
    mul_le_mul hT hE hEb (by positivity)
  have hS : ((m:ℝ) * (Real.exp (b^2))^m * Real.exp (b^2))^2
      ≤ ((m:ℝ) * (Real.exp (β^2))^m * Real.exp (β^2))^2 :=
    pow_le_pow_left₀ (by positivity) hX 2
  have hN : (n:ℝ)^2 * ((m:ℝ) * (Real.exp (b^2))^m * Real.exp (b^2))^2
      ≤ (n:ℝ)^2 * ((m:ℝ) * (Real.exp (β^2))^m * Real.exp (β^2))^2 :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  exact mul_le_mul (by linarith) hN (by positivity) (by positivity)

private def bigC (s : ShortScope) : ℝ :=
  (24:ℝ) ^ 8 * 2 ^ 25 * 200 + (24:ℝ) ^ 8 * (cumulantMoveCap 4 * scalarMovingSlopeCap s.β 22 22)

private theorem bigC_ge (s : ShortScope) : (24:ℝ) ^ 8 * 2 ^ 25 ≤ bigC s := by
  unfold bigC
  have := cumulantMoveCap_nonneg 4
  have := scalarMovingSlopeCap_nonneg s.β 22 22
  have : 0 ≤ (24:ℝ) ^ 8 * (cumulantMoveCap 4 * scalarMovingSlopeCap s.β 22 22) := by positivity
  nlinarith

private theorem route_data {a : ℕ} (ha : a ≤ 4) (c : ShortOrderedChart a)
    {R : ShortOrderedRoute} (hR : R ∈ c.panels) :
    R.tree.size ≤ 22 ∧ c.slots.length ≤ 8 ∧
      (1 + ((((jointTree (![c.q],c.p)).size + 2 * c.slots.length : ℕ)) : ℝ)) ≤ 23 := by
  obtain ⟨h1, _, _⟩ := route_size hR
  have hl := slot_length c
  rw [base_size] at h1 ⊢
  refine ⟨by omega, by omega, ?_⟩
  have : 6 + 2 * c.slots.length ≤ 22 := by omega
  have h' : ((6 + 2 * c.slots.length : ℕ) : ℝ) ≤ 22 := by exact_mod_cast this
  linarith

private theorem coeff_abs {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) {a : ℕ} (ha : a ≤ 4)
    (c : ShortOrderedChart a) {R : ShortOrderedRoute} (hR : R ∈ c.panels) (q p : Level) (σ : Times) :
    |d.coeff c R q p σ| ≤ (24:ℝ) ^ 8 * 2 ^ 25 := by
  let := nu_finite d
  obtain ⟨_, hL, hK⟩ := route_data ha c hR
  have hW := route_coeff_bound (weights_bounded d) hR (c.set q p σ)
  rw [Real.norm_eq_abs] at hW
  have hW' := hW.trans (wt_le hL (by positivity) hK)
  have hF : |R.factor d.weights (c.set q p σ)| ≤ (24:ℝ) ^ 8 := by
    rw [Route.factor_eq]
    split_ifs
    · exact hW'
    · simp
  have hS := (abs_scalarFactor d.Q d.D.profile.val _ pair_le_one (Finset.range a)
    (R.tree.retimeClocks (c.set q p σ))).trans (cb_le ha)
  unfold ShortOrderedData.coeff
  dsimp only
  rw [abs_mul]
  exact mul_le_mul hF hS (abs_nonneg _) (by positivity)

private theorem ordered_of_legal {a : ℕ} (c : ShortOrderedChart a)
    {R : ShortOrderedRoute} (hR : R ∈ c.panels) (q p : Level) (hqp : q ≤ p) (σ : Times)
    (h : c.legal R q p σ) :
    Deletion.Ordered 0 (R.tree.retimeClocks (Function.update (base c q σ) c.p p)) := by
  obtain ⟨h0, hq, hp⟩ := base_values c q p σ
  have hw := weak_route (Function.update (base c q σ) c.p p) hR ?_ h
  · rwa [h0] at hw
  rw [h0, joint_shape]
  refine ⟨bot_le, trivial, trivial, ⟨?_, trivial, trivial, trivial⟩, trivial⟩
  change Function.update (base c q σ) c.p p c.q ≤ Function.update (base c q σ) c.p p c.p
  rw [hq, hp]
  exact hqp

private theorem final_arith {A0 L b H W0 E0 CM : ℝ} (_hA0 : 0 ≤ A0) (hA : A0 ≤ 2 ^ 25)
    (hL0 : 0 ≤ L) (hL : L ≤ 8) (hb0 : 0 ≤ b) (hb : b ≤ 23) (hH : 0 ≤ H) (hW0 : 0 ≤ W0)
    (hW : W0 ≤ 24 ^ 8) (hE0 : 0 ≤ E0) (hE : E0 ≤ CM * H) :
    A0 * (L * (b * H) * W0) + W0 * E0 ≤ ((24:ℝ) ^ 8 * 2 ^ 25 * 200 + 24 ^ 8 * CM) * H := by
  have h1 : L * (b * H) * W0 ≤ 8 * (23 * H) * 24 ^ 8 :=
    mul_le_mul (mul_le_mul hL (mul_le_mul_of_nonneg_right hb hH) (by positivity) (by norm_num))
      hW hW0 (by positivity)
  have h2 : A0 * (L * (b * H) * W0) ≤ 2 ^ 25 * (8 * (23 * H) * 24 ^ 8) :=
    mul_le_mul hA h1 (by positivity) (by norm_num)
  have h3 : W0 * E0 ≤ 24 ^ 8 * (CM * H) := mul_le_mul hW hE hE0 (by norm_num)
  nlinarith

private theorem left_move {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) {x y lo hi : ClockLevel}
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hν : d.ν.real (Icc lo hi) ≤ d.H) :
    |d.weights.left x - d.weights.left y| ≤ d.H ∧ |d.weights.right x - d.weights.right y| ≤ d.H := by
  let : IsFiniteMeasure d.ν := nu_finite d
  have key (S : ClockLevel → Set ClockLevel) (hS : ∀ u v, u ≤ v → S u ⊆ S v)
      (hJ : ∀ u v, lo ≤ u → v ≤ hi → S v ⊆ S u ∪ Icc lo hi) :
      |(d.D.s + d.ν.real (S x)) - (d.D.s + d.ν.real (S y))| ≤ d.H := by
    have hm (u v : ClockLevel) (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi) :
        d.ν.real (S v) - d.ν.real (S u) ≤ d.H := by
      have := (measureReal_mono (hJ u v hu.1 hv.2) (measure_ne_top _ _)).trans
        (measureReal_union_le (μ := d.ν) (S u) (Icc lo hi))
      linarith
    rw [abs_le]
    constructor
    · linarith [hm x y hx hy]
    · linarith [hm y x hy hx]
  refine ⟨key Iio (fun _ _ h => Iio_subset_Iio h) ?_, key Iic (fun _ _ h => Iic_subset_Iic.mpr h) ?_⟩
  · intro u v hu hv t ht
    rcases lt_or_ge t u with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hu.trans h, (le_of_lt ht).trans hv⟩
  · intro u v hu hv t ht
    rcases lt_or_ge t u with h | h
    · exact Or.inl h.le
    · exact Or.inr ⟨hu.trans h, (show t ≤ v from ht).trans hv⟩

private theorem coeff_move {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) {a : ℕ} (ha : a ≤ 4)
    (c : ShortOrderedChart a) {R : ShortOrderedRoute} (hR : R ∈ c.panels) (z : ShortOrderedZ)
    (hν : d.ν.real (Icc z.2 z.1) ≤ d.H)
    (hφ : (varianceMap d.D z.1 : ℝ) - varianceMap d.D z.2 ≤ d.H)
    {p : Level} (hp : p ∈ Icc z.2 z.1) (σ : Times) (hno : ¬ShortOrderedChart.hit R z σ) :
    |d.coeff c R z.2 z.2 σ - d.coeff c R z.2 p σ| ≤ bigC s * d.H := by
  let := nu_finite d
  have hH : 0 ≤ d.H := measureReal_nonneg.trans hν
  have hC0 : 0 ≤ bigC s := (by positivity : (0:ℝ) ≤ (24:ℝ) ^ 8 * 2 ^ 25).trans (bigC_ge s)
  have hlegal := legal_iff c hR z σ hno hp
  let σ' := base c z.2 σ
  let F := fun x : Level => scalarFactor d.Q d.D.profile.val
    (pair (O := JointName 1) (none,false) (none,true)) (Finset.range a)
    (R.tree.retimeClocks (Function.update σ' c.p x))
  have hco (x : Level) : d.coeff c R z.2 x σ =
      R.factor d.weights (Function.update σ' c.p x) * F x := rfl
  by_cases hl : c.legal R z.2 z.2 σ
  swap
  · have hl' : ¬c.legal R z.2 p σ := fun h => hl (hlegal.mpr h)
    rw [hco, hco, Route.factor_eq, Route.factor_eq,
      ite_eq_right (show ¬R.allowed (Function.update σ' c.p z.2) from hl),
      ite_eq_right (show ¬R.allowed (Function.update σ' c.p p) from hl')]
    simp only [zero_mul, sub_zero, abs_zero]
    exact mul_nonneg hC0 hH
  have hl' : c.legal R z.2 p σ := hlegal.mp hl
  have hzz : z.2 ≤ z.1 := hp.1.trans hp.2
  rw [hco, hco, Route.factor_eq, Route.factor_eq,
    ite_eq_left (show R.allowed (Function.update σ' c.p z.2) from hl),
    ite_eq_left (show R.allowed (Function.update σ' c.p p) from hl')]
  obtain ⟨hsz, hL, hK⟩ := route_data ha c hR
  have hw := weights_bounded d

  have hLeft (u : ClockLevel) : |d.weights.left (Function.update σ' c.p z.2 u) -
      d.weights.left (Function.update σ' c.p p u)| ≤ d.H := by
    by_cases hu : u = c.p
    · subst hu
      simp only [Function.update_self]
      exact (left_move d ⟨le_rfl, hzz⟩ hp hν).1
    · simp only [Function.update_of_ne hu, sub_self, abs_zero]
      exact hH
  have hRight (u : ClockLevel) : |d.weights.right (Function.update σ' c.p z.2 u) -
      d.weights.right (Function.update σ' c.p p u)| ≤ d.H := by
    by_cases hu : u = c.p
    · subst hu
      simp only [Function.update_self]
      exact (left_move d ⟨le_rfl, hzz⟩ hp hν).2
    · simp only [Function.update_of_ne hu, sub_self, abs_zero]
      exact hH
  have hM := route_multiplier_move 0 c.slots (jointTree (![c.q],c.p)) R hR d.weights hw hH
    (Function.update σ' c.p z.2) (Function.update σ' c.p p) hLeft hRight
  have hW := route_coeff_bound hw hR (Function.update σ' c.p p)
  rw [Real.norm_eq_abs] at hW

  have hOq := ordered_of_legal c hR z.2 z.2 le_rfl σ hl
  have hOp := ordered_of_legal c hR z.2 p hp.1 σ hl'
  have hS := scalarFactor_symbolicSlot_lipschitz d.Q d.D.profile.val
    (O := JointName 1) (none,false) (none,true) (by simp) (Finset.range a) R.tree σ' c.p z.2 p
    (current_slot c hR) (c.panel.route_labels hR) hOq hOp
  dsimp only at hS
  have hFq : |F z.2| ≤ cumulantBound (Finset.range a) :=
    abs_scalarFactor d.Q d.D.profile.val _ pair_le_one (Finset.range a) _
  have hMain := attachedCoefficient_move (by positivity) (by unfold cumulantBound; positivity)
    hW hFq hM ((abs_sub_comm _ _).le.trans hS)
  refine hMain.trans ?_

  have hφeq : d.Q.levelClock = varianceMap d.D :=
    CompactRow.ofTrial_levelClock d.D d.f.hm d.f.ht d.f.hc
  have hmono := d.Q.levelClock_mono
  have hvar : |(d.Q.levelClock p : ℝ) - d.Q.levelClock z.2| ≤ d.H := by
    have h1 : (d.Q.levelClock z.2 : ℝ) ≤ d.Q.levelClock p := hmono hp.1
    have h2 : (d.Q.levelClock p : ℝ) ≤ d.Q.levelClock z.1 := hmono hp.2
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    rw [hφeq] at h1 h2 ⊢
    linarith
  have hβ : d.D.β = s.β := d.x.time.2.1
  have hβ0 : 0 ≤ s.β := by linarith [s.beta]
  have hrate : d.Q.scalarRate ≤ s.β ^ 2 := by
    have h := scalarRate_le d.Q
    rw [show d.Q.beta = s.β from hβ] at h
    exact h
  have hsq : Real.sqrt d.Q.scalarRate ≤ s.β :=
    (Real.sqrt_le_sqrt hrate).trans_eq (Real.sqrt_sq hβ0)
  have hcap : scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) R.tree.size R.tree.size ≤
      scalarMovingSlopeCap s.β 22 22 :=
    (capBeta_mono (Real.sqrt_nonneg _) hsq _ _).trans (scalarMovingSlopeCap_mono s.β hsz hsz)
  have hcm : cumulantMoveCap (Finset.range a).card ≤ cumulantMoveCap 4 := by
    rw [Finset.card_range]; exact cumulantMoveCap_mono ha
  have hE : cumulantMoveCap (Finset.range a).card *
      (scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) R.tree.size R.tree.size *
        |(d.Q.levelClock p : ℝ) - d.Q.levelClock z.2|) ≤
      (cumulantMoveCap 4 * scalarMovingSlopeCap s.β 22 22) * d.H := by
    rw [mul_assoc]
    exact mul_le_mul hcm (mul_le_mul hcap hvar (abs_nonneg _)
      (scalarMovingSlopeCap_nonneg _ _ _)) (by
        have := scalarMovingSlopeCap_nonneg (Real.sqrt d.Q.scalarRate) R.tree.size R.tree.size
        positivity) (cumulantMoveCap_nonneg 4)
  have hLr : ((c.slots.length : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hL
  unfold bigC
  exact final_arith (by unfold cumulantBound; positivity) (cb_le ha) (Nat.cast_nonneg _) hLr
    (by positivity) (by linarith) hH (by positivity) (wt_le hL (by positivity) hK)
    (mul_nonneg (cumulantMoveCap_nonneg _) (mul_nonneg (scalarMovingSlopeCap_nonneg _ _ _)
      (abs_nonneg _))) hE

public theorem ShortOrderedScalar : SKSharp.ShortOrderedScalarStatement := by
  intro s
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (bigC s)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  apply Eventually.of_forall
  intro n d _ _ a c ha R hR
  have ha4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
  have hkC : bigC s ≤ (k:ℝ) := hk₀.trans (by exact_mod_cast hk)
  filter_upwards [d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)] with z hz
  obtain ⟨_, _, _, _, _, _, hφ, _, hν, _⟩ := hz
  intro p hp σ
  have hH : 0 ≤ d.H := measureReal_nonneg.trans hν
  refine ⟨(coeff_abs d ha4 c hR z.2 p σ).trans ((bigC_ge s).trans hkC), fun hno =>
    ⟨legal_iff c hR z σ hno hp, ?_⟩⟩
  exact (coeff_move d ha4 c hR z hν hφ hp σ hno).trans (mul_le_mul_of_nonneg_right hkC hH)

end
end SKSharp.Short.Proofs
