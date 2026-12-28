module
public import SX.Short.Statements.ShiftFrame
public import PlacementInnerSlots
public import PlacementProduct
public import HeatCubicSlotFubini
public import HeatCubicSlotCharge
public import ShortMixedSlotLimit
public import SpineOrder
public import PlacementOrder
public import PlacementComb
public import SitesNative
public import HeatCubicTrialFamily

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement
open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Heat.MarkedNames
open SKSharp.Heat.CompactShape

private lemma sp_good {ν : Measure ClockLevel} {S : Set ClockLevel} (hS : ∀ᵐ y ∂ν, y ∈ S) :
    ∀ (r P : List ClockLevel) (σ : Times), (∀ y ∈ P, σ y ∈ S) →
      SlotsAE ν (fun τ => ∀ y ∈ P ++ r, τ y ∈ S) r σ := by
  intro r
  induction r with
  | nil => intro P σ h; simpa [SlotsAE] using h
  | cons u r ih =>
    intro P σ h
    change ∀ᵐ x ∂ν, SlotsAE ν _ r (Function.update σ u x)
    filter_upwards [hS] with x hx
    have h' : ∀ y ∈ P ++ [u], Function.update σ u x y ∈ S := by
      intro y hy
      by_cases hyu : y = u
      · subst hyu; simpa using hx
      · rw [Function.update_of_ne hyu]
        rcases List.mem_append.mp hy with hy | hy
        · exact h y hy
        · exact absurd (List.mem_singleton.mp hy) hyu
    refine SlotsAE.mono r _ (ih (P ++ [u]) _ h') ?_
    intro τ hτ y hy
    exact hτ y (by rw [List.append_assoc]; exact hy)

private lemma sp_bound {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (Φ : Times → ℝ) (hΦ : ∀ τ, 0 ≤ Φ τ) (b : ClockLevel → ℝ) (hb0 : ∀ y, 0 ≤ b y)
    (hbi : Integrable b ν) :
    ∀ (r : List ClockLevel), r.Nodup → ∀ (c : ℝ) (σ : Times), 0 ≤ c →
      SlotsAE ν (fun τ => Φ τ ≤ c + (r.map (fun y => b (τ y))).sum) r σ →
      integrateSlots ν Φ r σ ≤ c + r.length * ∫ y, b y ∂ν := by
  have hI : 0 ≤ ∫ y, b y ∂ν := integral_nonneg hb0
  intro r
  induction r with
  | nil => intro _ c σ _ h; simpa [SlotsAE, integrateSlots] using h
  | cons u r ih =>
    intro hr c σ hc h
    have hur : u ∉ r := (List.nodup_cons.mp hr).1
    have hr' : r.Nodup := (List.nodup_cons.mp hr).2
    change ∀ᵐ x ∂ν, SlotsAE ν _ r (Function.update σ u x) at h
    have hpt : ∀ᵐ x ∂ν, integrateSlots ν Φ r (Function.update σ u x) ≤
        b x + (c + r.length * ∫ y, b y ∂ν) := by
      filter_upwards [h] with x hx
      have hinv : SlotsAE ν (fun τ => τ u = x) r (Function.update σ u x) :=
        SlotsAE.if_invariant r _ _ (by simp) (fun v hv τ r' hτ => by
          rw [Function.update_of_ne (fun e => hur (by rw [e]; exact hv))]; exact hτ)
      have hx' := (SlotsAE.and r _ hx hinv).mono r _ (Q := fun τ =>
          Φ τ ≤ (c + b x) + (r.map (fun y => b (τ y))).sum) (by
        intro τ ⟨h1, h2⟩
        simp only [List.map_cons, List.sum_cons, h2] at h1
        linarith)
      have := ih hr' (c + b x) _ (add_nonneg hc (hb0 x)) hx'
      linarith
    have hint : Integrable (fun x => b x + (c + r.length * ∫ y, b y ∂ν)) ν :=
      hbi.add (integrable_const _)
    have hmono := integral_mono_of_nonneg
      (.of_forall fun x => integrateSlots_nonneg ν r Φ hΦ (Function.update σ u x)) hint hpt
    rw [integral_add hbi (integrable_const _), integral_const, smul_eq_mul] at hmono
    have hK : 0 ≤ c + r.length * ∫ y, b y ∂ν := by positivity
    have hm : ν.real univ * (c + r.length * ∫ y, b y ∂ν) ≤ c + r.length * ∫ y, b y ∂ν :=
      mul_le_of_le_one_left hK hν
    change (∫ x, integrateSlots ν Φ r (Function.update σ u x) ∂ν) ≤ _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma sp_perm {s L : List ClockLevel} (hs : s.Nodup) (hL : L.Nodup)
    (hLs : ∀ t ∈ L, t ∈ s) : s.Perm (s.diff L ++ L) := by
  have hd : (s.diff L).Nodup := hs.diff
  have hn : (s.diff L ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨hd, hL, ?_⟩
    intro a ha b hb hab
    subst hab
    exact ((List.Nodup.mem_sdiff_iff hs).mp ha).2 hb
  refine (List.perm_ext_iff_of_nodup hs hn).mpr ?_
  intro a
  rw [List.mem_append, List.Nodup.mem_sdiff_iff hs]
  constructor
  · intro ha; by_cases h : a ∈ L
    · exact .inr h
    · exact .inl ⟨ha, h⟩
  · rintro (⟨ha, _⟩ | ha)
    · exact ha
    · exact hLs a ha

private lemma sp_inner {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (F : Z × Times → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ q, ‖F q‖ ≤ C)
    (s L : List ClockLevel) (hs : s.Nodup) (hL : L.Nodup) (hLs : ∀ t ∈ L, t ∈ s)
    (b : ClockLevel → ℝ) (hb0 : ∀ y, 0 ≤ b y) (hbi : Integrable b ν) (c : ℝ) (hc : 0 ≤ c)
    (hbound : SlotsAE ν (fun τ => (∫ z, |integrateSlots ν (fun γ => F (z,γ)) L τ| ∂χ) ≤
      c + ((s.diff L).map (fun y => b (τ y))).sum) (s.diff L) id) :
    (∫ z, |integrateSlots ν (fun γ => F (z,γ)) s id| ∂χ) ≤
      c + (s.diff L).length * ∫ y, b y ∂ν := by
  let G (q : Z × Times) := integrateSlots ν (fun γ => F (q.1,γ)) L q.2
  have e (z : Z) : integrateSlots ν (fun γ => F (z,γ)) s id =
      integrateSlots ν (fun γ => G (z,γ)) (s.diff L) id := by
    have hR : Regular (fun γ => F (z,γ)) :=
      ⟨hF.comp (measurable_const.prodMk measurable_id), C, hC, fun γ => hB (z,γ)⟩
    rw [integrateSlots_perm hR (sp_perm hs hL hLs) hs, integrateSlots_append]
  have hG : Measurable G := measurable_integrateSlots_family ν L F hF
  have hg (q : Z × Times) : ‖G q‖ ≤ ν.real univ ^ L.length * C :=
    integrateSlots_norm_le ν L _ hC (fun γ => hB (q.1,γ)) _
  simp_rw [e]
  refine (integrateSlots_abs_fubini (ν := ν) χ (s.diff L) G hG (by positivity) hg id).trans ?_
  exact sp_bound hν _ (fun τ => integral_nonneg fun _ => abs_nonneg _) b hb0 hbi
    (s.diff L) hs.diff c id hc hbound

mutual
  private theorem sp_wstep {X : Type} (σ : Times) (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hA : s.draw.Allows σ) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp [CompactTree.retimeClocks, Deletion.Ordered]
      · simp only [Draw.Allows, Draw.domain, Set.mem_Ioc] at hA
        exact ⟨hA.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      simp only [CompactTree.retimeClocks, Deletion.Ordered] at hT
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · simp only [Step.map, CompactTree.retimeClocks, Deletion.Ordered]
        exact ⟨hT.1, sp_wforest σ x u p cs hd hT.2 hA⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · simp only [Draw.Allows, Draw.domain, Set.mem_Ioo] at hA
        exact ⟨hA.1.le, ⟨hA.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem sp_wforest {X : Type} (σ : Times) (x : X) (u a : ClockLevel)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (hA : s.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      simp only [CompactForest.retimeClocks, Deletion.OrderedForest] at hT
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [Step.map, CompactForest.retimeClocks, Deletion.OrderedForest]
        exact ⟨sp_wstep σ x u a T hd hT.1 hA, hT.2⟩
      · simp only [Step.map, CompactForest.retimeClocks, Deletion.OrderedForest]
        exact ⟨hT.1, sp_wforest σ x u a cs hd hT.2 hA⟩
  termination_by structural cs
end

private theorem sp_wroute {X : Type} (σ : Times) {a : ClockLevel} {l : List (X × ClockLevel)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hA : ∀ d ∈ R.draws, d.Allows σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨s, hs, hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
    have hA' : ∀ d ∈ (r.cons s.draw).draws, d.Allows σ := hA
    simp only [Route.cons, List.mem_cons, forall_eq_or_imp] at hA'
    exact ih (T := s.result) (R := r) hr (sp_wstep σ x u a T hs hT hA'.1) hA'.2

private theorem sp_comb {X : Type} (x y : X) (p : ClockLevel) (g : ClockLevel → ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (a : ClockLevel),
      (∀ q ∈ (b.map (fun o => g o.1)) ++ [g p], a ≤ q) →
      ((b.map (fun o => g o.1)) ++ [g p]).Pairwise (· ≤ ·) →
      Deletion.Ordered a ((combTree x y p b).retimeClocks g) := by
  intro b
  induction b with
  | nil =>
    intro a ha _
    rw [comb_empty]
    exact ⟨ha _ (by simp), trivial, trivial, trivial⟩
  | cons o b ih =>
    intro a ha hp
    obtain ⟨q, c, d⟩ := o
    rw [comb_cons]
    simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hp
    exact ⟨ha _ (by simp), trivial, trivial, ih (g q) hp.1 hp.2, trivial⟩

private lemma sp_fold_out {h : ℕ} (v t : Fin h → ClockLevel) (q : ClockLevel) :
    ∀ (l : List (Fin h)) (σ : Times), (∀ i ∈ l, v i ≠ q) →
      (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) q = σ q := by
  intro l
  induction l with
  | nil => intro σ _; rfl
  | cons i l ih =>
    intro σ hl
    rw [List.foldl_cons, ih _ (fun k hk => hl k (List.mem_cons_of_mem _ hk)),
      Function.update_of_ne (fun e => hl i (List.mem_cons_self ..) e.symm)]

private lemma sp_fold_in {h : ℕ} (v t : Fin h → ClockLevel) (hv : Function.Injective v) :
    ∀ (l : List (Fin h)) (σ : Times) (j : Fin h), l.Nodup → j ∈ l →
      (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) (v j) = t j := by
  intro l
  induction l with
  | nil => intro σ j _ hj; simp at hj
  | cons i l ih =>
    intro σ j hn hj
    rw [List.foldl_cons]
    by_cases hjl : j ∈ l
    · exact ih _ j (List.nodup_cons.mp hn).2 hjl
    · have hji : j = i := by
        rcases List.mem_cons.mp hj with h | h
        · exact h
        · exact absurd h hjl
      subst hji
      rw [sp_fold_out v t (v j) l _ (fun k hk e => hjl (hv e ▸ hk)), Function.update_self]

private lemma sp_ne01 : (0 : ClockLevel) ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num at this

private lemma sp_panel {h a : ℕ} (c : ShortPanel h a) :
    Function.Injective c.v ∧ (∀ i, c.v i ≠ c.p ∧ c.v i ≠ 0 ∧ c.v i ≠ 1) ∧
      c.p ≠ 0 ∧ c.p ≠ 1 := by
  have ho := c.ordered
  rw [List.pairwise_append, List.pairwise_ofFn] at ho
  have hin := c.interior
  have hI : ∀ q, q ∈ List.ofFn c.v ++ [c.p] → q ≠ 0 ∧ q ≠ 1 := by
    intro q hq
    have := hin q hq
    exact ⟨ne_of_gt this.1, ne_of_lt this.2⟩
  refine ⟨?_, ?_, hI c.p (by simp)⟩
  · intro i j e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := ho.1 hl; rw [e] at this; exact lt_irrefl _ this
    · have := ho.1 hl; rw [e] at this; exact lt_irrefl _ this
  · intro i
    have hv : c.v i ∈ List.ofFn c.v := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact ⟨ne_of_lt (ho.2.2 _ hv _ (List.mem_singleton_self _)),
      hI _ (List.mem_append_left _ hv)⟩

private lemma sp_clock_v {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (i : Fin h) : c.clock t σ (c.v i) = t.1 i := by
  obtain ⟨hv, hvi, _⟩ := sp_panel c
  show Function.update (Function.update (Function.update ((List.finRange h).foldl
    (fun τ i => Function.update τ (c.v i) (t.1 i)) σ) c.p t.2) 0 0) 1 1 (c.v i) = t.1 i
  rw [Function.update_of_ne (hvi i).2.2, Function.update_of_ne (hvi i).2.1,
    Function.update_of_ne (hvi i).1]
  exact sp_fold_in c.v t.1 hv _ σ i (List.nodup_finRange h) (List.mem_finRange i)

private lemma sp_clock_p {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := by
  obtain ⟨_, _, hp0, hp1⟩ := sp_panel c
  show Function.update (Function.update (Function.update ((List.finRange h).foldl
    (fun τ i => Function.update τ (c.v i) (t.1 i)) σ) c.p t.2) 0 0) 1 1 c.p = t.2
  rw [Function.update_of_ne hp1, Function.update_of_ne hp0, Function.update_self]

private lemma sp_clock_0 {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  show Function.update (Function.update (Function.update ((List.finRange h).foldl
    (fun τ i => Function.update τ (c.v i) (t.1 i)) σ) c.p t.2) 0 0) 1 1 0 = 0
  rw [Function.update_of_ne sp_ne01, Function.update_self]

private lemma sp_tree_ordered {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (t : JointTimes h) (ht : (List.ofFn t.1 ++ [t.2]).Pairwise (· ≤ ·))
    (σ : Times) (hleg : c.legal R t σ) : Deletion.Ordered 0 (c.tree R t σ) := by
  have key := sp_comb (Sum.inl ((none, false) : JointName h))
    (Sum.inl ((none, true) : JointName h)) c.p (c.clock t σ) (jointPast c.v) 0
  have hl : (jointPast c.v).map (fun o => c.clock t σ o.1) ++ [c.clock t σ c.p] =
      List.ofFn t.1 ++ [t.2] := by
    rw [sp_clock_p]
    congr 1
    simp only [jointPast, List.map_ofFn]
    congr 1
    funext i
    exact sp_clock_v c t σ i
  rw [hl] at key
  have hbase : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v, c.p)).retimeClocks (c.clock t σ)) := by
    rw [sp_clock_0]
    exact key (fun q _ => bot_le) ht
  have := sp_wroute (c.clock t σ) hR hbase hleg
  rwa [sp_clock_0] at this

private lemma sp_pm (D : Trial) (ht : 0 < D.ρ) {O : Type} (G : (O → Configuration D.N) → ℝ)
    (A : Cavity.Labels) (T : CompactTree (Name O)) (hT : Deletion.Ordered 0 T) :
    Sites.endpointProductMoment D ht id G A T = Sites.productMoment D ht G A T := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  have ho : CompactShape.clockOrdered 0 t c := Sites.forward 0 T hT
  conv_lhs => rw [← he, Sites.endpointProductMoment,
    endpointValue_ordered _ _ _ _ _ _ _ ho, mapClocks_id]
  conv_rhs => rw [← he, Sites.productMoment, CompactTree.namedEval_realize]
  rfl

private lemma sp_ms_all {W ι : Type} [MeasurableSpace W] (A : ι → Set W)
    (hA : ∀ i, MeasurableSet (A i)) : ∀ l : List ι, MeasurableSet {q | ∀ i ∈ l, q ∈ A i} := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : {q | ∀ i ∈ a :: l, q ∈ A i} = A a ∩ {q | ∀ i ∈ l, q ∈ A i} := by
      ext q; simp
    rw [e]; exact (hA a).inter ih

private lemma sp_ms_ex {W ι : Type} [MeasurableSpace W] (A : ι → Set W)
    (hA : ∀ i, MeasurableSet (A i)) : ∀ l : List ι, MeasurableSet {q | ∃ i ∈ l, q ∈ A i} := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : {q | ∃ i ∈ a :: l, q ∈ A i} = A a ∪ {q | ∃ i ∈ l, q ∈ A i} := by
      ext q; simp
    rw [e]; exact (hA a).union ih

private lemma sp_allows (d : Draw) : MeasurableSet {σ : Times | d.Allows σ} := by
  cases d with
  | stay | join => simp [Draw.Allows]
  | birth u a b =>
    exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply u))

private lemma sp_clock_meas {W : Type} [MeasurableSpace W] {h a : ℕ} (c : ShortPanel h a)
    (T1 : W → Fin h → ClockLevel) (T2 : W → ClockLevel) (S : W → Times)
    (h1 : ∀ i, Measurable (fun q => T1 q i)) (h2 : Measurable T2) (hS : Measurable S) :
    Measurable (fun q => c.clock (T1 q, T2 q) (S q)) := by
  have hf : ∀ (l : List (Fin h)) (S0 : W → Times), Measurable S0 →
      Measurable (fun q => l.foldl (fun τ i => Function.update τ (c.v i) (T1 q i)) (S0 q)) := by
    intro l
    induction l with
    | nil => intro S0 h0; exact h0
    | cons i l ih =>
      intro S0 h0
      simp only [List.foldl_cons]
      exact ih _ ((measurable_update' (a := c.v i)).comp (h0.prodMk (h1 i)))
  have h3 := hf (List.finRange h) S hS
  have h4 := (measurable_update' (a := c.p)).comp (h3.prodMk h2)
  have h5 := (measurable_update' (a := (0 : ClockLevel))).comp
    (h4.prodMk (measurable_const (a := (0 : ClockLevel))))
  exact (measurable_update' (a := (1 : ClockLevel))).comp
    (h5.prodMk (measurable_const (a := (1 : ClockLevel))))

private noncomputable def spF {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (c : ShortPanel (u.len w) 2)
    (R : ShortRoute (u.len w)) (G : Z → JointTest (u.len w) x.D.N) (q : Z × Times) : ℝ :=
  if u.outside w c R q.1 q.2 then u.scalar f w c R true q.1 q.2 *
    (Sites.endpointProductMoment x.D f.ht.1 id (G q.1) (Finset.range 2)
      (c.tree R (u.upper w true q.1) q.2) -
     Sites.endpointProductMoment x.D f.ht.1 id (G q.1) (Finset.range 2)
      (c.tree R (u.upper w false q.1) q.2)) else 0

private lemma sp_frozen_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (hR : R ∈ c.rs)
    (G : Z → JointTest (u.len w) x.D.N) (z : Z) (hG : G z = u.centered f w z)
    (hdom : ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·)) (σ : Times) :
    u.frozen f w c R z σ = spF u f w c R G (z, σ) := by
  unfold ShortRun.frozen spF
  split_ifs with ho
  · have h1 := sp_tree_ordered c R hR _ (hdom true).1 σ (ho.2 true)
    have h2 := sp_tree_ordered c R hR _ (hdom false).1 σ (ho.2 false)
    rw [sp_pm _ _ _ _ _ h1, sp_pm _ _ _ _ _ h2, hG]
    rfl
  · rfl

private lemma sp_coeff_meas {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (R : ShortRoute h) :
    Measurable (fun σ' : Times => R.factor (CompactWeights.ofFree x.D.s (freeMeasure x.D)) σ' *
      Sites.scalarFactor f.Q x.D.profile.val (Sites.pair (none, false) (none, true))
        (Finset.range 2) (R.tree.retimeClocks σ')) := by
  have : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  refine (R.factor_measurable (CompactWeights.ofFree_left_measurable _ _)
    (CompactWeights.ofFree_right_measurable _ _)).mul (times_eval _ ?_ _)
  intro t
  exact ((Sites.scalar_admissible f.Q x.D.profile.val (Sites.pair _ _)
    (fun z => (Sites.pair_abs _ _ z).le) _).meas t).comp measurable_snd

private lemma sp_coeff_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (c : ShortPanel h 2) (R : ShortRoute h) (hR : R ∈ c.rs) :
    ∃ K, 0 ≤ K ∧ ∀ σ' : Times,
      |R.factor (CompactWeights.ofFree x.D.s (freeMeasure x.D)) σ' *
        Sites.scalarFactor f.Q x.D.profile.val (Sites.pair (none, false) (none, true))
          (Finset.range 2) (R.tree.retimeClocks σ')| ≤ K := by
  have : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  have hb := fun σ' => route_coeff_bound
    (CompactWeights.ofFree_bounded x.D.s (freeMeasure x.D)) hR σ'
  set B := (1 + (1 + (((jointTree (c.v, c.p)).size + 2 * c.tags.length : ℕ) : ℝ)) *
    (‖x.D.s‖ + (freeMeasure x.D).real univ)) ^ c.tags.length with hBdef
  have hB : 0 ≤ B := by positivity
  refine ⟨B * Sites.cumulantBound (Finset.range 2),
    mul_nonneg hB (by unfold Sites.cumulantBound; positivity),
    fun σ' => ?_⟩
  rw [abs_mul]
  refine mul_le_mul ?_ (Sites.abs_scalarFactor _ _ _ (fun z => (Sites.pair_abs _ _ z).le) _ _)
    (abs_nonneg _) hB
  rw [R.factor_eq]
  split_ifs
  · rw [← Real.norm_eq_abs]; exact hb σ'
  · simpa using hB

private lemma sp_F_meas {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w))
    (G : Z → JointTest (u.len w) x.D.N) (hG : Measurable G)
    (hp : ∀ b, Measurable (u.p w.length b)) (hpast : ∀ i, Measurable (fun z => u.past w z i)) :
    Measurable (spF u f w c R G) := by
  have hC : ∀ b, Measurable (fun q : Z × Times => c.clock (u.upper w b q.1) q.2) := by
    intro b
    have h1 : ∀ i, Measurable (fun q : Z × Times => u.past w q.1 i) :=
      fun i => (hpast i).comp measurable_fst
    have h2 : Measurable (fun q : Z × Times => u.p w.length b q.1) := (hp b).comp measurable_fst
    have h3 := sp_clock_meas c (fun q : Z × Times => u.past w q.1)
      (fun q => u.p w.length b q.1) Prod.snd h1 h2 measurable_snd
    have e : (fun q : Z × Times => c.clock (u.upper w b q.1) q.2) =
        (fun q : Z × Times => c.clock (u.past w q.1, u.p w.length b q.1) q.2) := by
      funext q; rfl
    rw [e]; exact h3
  let Ahit (r : ClockLevel) : Set (Z × Times) :=
    {q | u.p w.length false q.1 ≤ q.2 r} ∩ {q | q.2 r ≤ u.p w.length true q.1}
  have hAhit : ∀ r, MeasurableSet (Ahit r) := fun r =>
    (measurableSet_le ((hp false).comp measurable_fst)
      ((measurable_pi_apply r).comp measurable_snd)).inter
    (measurableSet_le ((measurable_pi_apply r).comp measurable_snd)
      ((hp true).comp measurable_fst))
  let Al (b : Bool) (d : Draw) : Set (Z × Times) :=
    (fun q : Z × Times => c.clock (u.upper w b q.1) q.2) ⁻¹' {σ | d.Allows σ}
  have hAl : ∀ b d, MeasurableSet (Al b d) := fun b d => (sp_allows d).preimage (hC b)
  have hO : MeasurableSet {q : Z × Times | u.outside w c R q.1 q.2} := by
    have e : {q : Z × Times | u.outside w c R q.1 q.2} =
        {q | ∃ r ∈ R.freeSlots, q ∈ Ahit r}ᶜ ∩
          ({q | ∀ d ∈ R.draws, q ∈ Al true d} ∩ {q | ∀ d ∈ R.draws, q ∈ Al false d}) := by
      ext q
      simp only [ShortRun.outside, ShortRun.hit, ShortRun.window, ShortPanel.legal,
        Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Bool.forall_bool,
        Ahit, Al, Set.mem_preimage]
      tauto
    rw [e]
    exact (sp_ms_ex Ahit hAhit _).compl.inter ((sp_ms_all _ (hAl true) _).inter
      (sp_ms_all _ (hAl false) _))
  have hE := times_family_eval
    (fun e : JointTest (u.len w) x.D.N => Sites.endpointProductMoment x.D f.ht.1 id e
      (Finset.range 2))
    (Sites.endpointProductMoment_measurable x.D f.ht.1 id measurable_id (fun e => e)
      (fun z => measurable_pi_apply z) _) R.tree
  have hE' : ∀ b, Measurable (fun q : Z × Times => Sites.endpointProductMoment x.D f.ht.1 id
      (G q.1) (Finset.range 2) (c.tree R (u.upper w b q.1) q.2)) := fun b =>
    hE.comp ((hG.comp measurable_fst).prodMk (hC b))
  have hK : Measurable (fun q : Z × Times => u.scalar f w c R true q.1 q.2) :=
    (sp_coeff_meas f R).comp (hC true)
  exact Measurable.ite hO (hK.mul ((hE' true).sub (hE' false))) measurable_const

private lemma sp_F_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (hR : R ∈ c.rs)
    (G : Z → JointTest (u.len w) x.D.N) :
    ∃ K, 0 ≤ K ∧ ∀ M, 0 ≤ M → ∀ q : Z × Times, (∀ y, |G q.1 y| ≤ M) →
      ‖spF u f w c R G q‖ ≤ K * M := by
  obtain ⟨Kc, hKc, hb⟩ := sp_coeff_bound f c R hR
  refine ⟨Kc * 8, by positivity, fun M hM q hq => ?_⟩
  have hEb : ∀ T, |Sites.endpointProductMoment x.D f.ht.1 id (G q.1) (Finset.range 2) T| ≤
      M * 4 := by
    intro T
    have := Sites.endpointProductMoment_bound x.D f.ht.1 id (B := 2) (C := M) (by norm_num) hM
      (fun y hy => by simpa using hy) (G q.1) hq (Finset.range 2) T
    rw [Finset.card_range, Real.norm_eq_abs] at this
    linarith
  unfold spF
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := hb (c.clock (u.upper w true q.1) q.2)
    have h2 := abs_sub _ _ |>.trans (add_le_add (hEb (c.tree R (u.upper w true q.1) q.2))
      (hEb (c.tree R (u.upper w false q.1) q.2)))
    calc _ ≤ Kc * (M * 4 + M * 4) := mul_le_mul h1 h2 (abs_nonneg _) hKc
      _ = Kc * 8 * M := by ring
  · simp only [norm_zero]; positivity

private lemma sp_limit {Z : Type} [MeasurableSpace Z] {χ : Measure Z} (g : Z → ℝ)
    (hg : Measurable g) (S : ℕ → Set Z) (hS : ∀ M, MeasurableSet (S M)) (hmono : Monotone S)
    (hcov : ∀ z, ∃ M, z ∈ S M) {K : ℝ} (hK0 : 0 ≤ K)
    (hI : ∀ M, Integrable ((S M).indicator g) χ)
    (hK : ∀ M, ∫ z, |(S M).indicator g z| ∂χ ≤ K) :
    Integrable g χ ∧ ∫ z, |g z| ∂χ ≤ K := by
  let fM : ℕ → Z → ENNReal := fun M z => ENNReal.ofReal |(S M).indicator g z|
  have hfm : ∀ M, Measurable (fM M) := fun M =>
    ENNReal.measurable_ofReal.comp ((hg.indicator (hS M)).abs)
  have hle : ∀ M z, |(S M).indicator g z| ≤ |g z| := by
    intro M z
    by_cases hz : z ∈ S M
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  have hmon : Monotone fM := by
    intro M M' hMM' z
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : z ∈ S M
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmono hMM' hz)]
    · rw [Set.indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
  have hsup : ∀ z, (⨆ M, fM M z) = ENNReal.ofReal |g z| := by
    intro z
    obtain ⟨M0, hM0⟩ := hcov z
    refine le_antisymm (iSup_le fun M => ENNReal.ofReal_le_ofReal (hle M z)) ?_
    refine le_iSup_of_le M0 (le_of_eq ?_)
    simp only [fM, Set.indicator_of_mem hM0]
  have hlint : ∫⁻ z, ENNReal.ofReal |g z| ∂χ ≤ ENNReal.ofReal K := by
    calc ∫⁻ z, ENNReal.ofReal |g z| ∂χ = ∫⁻ z, ⨆ M, fM M z ∂χ := by simp_rw [hsup]
      _ = ⨆ M, ∫⁻ z, fM M z ∂χ := lintegral_iSup hfm hmon
      _ ≤ ENNReal.ofReal K := by
        refine iSup_le fun M => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hI M).abs
          (ae_of_all _ fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hK M)
  have hint : Integrable g χ := by
    refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_norm g).mpr ?_⟩
    simp_rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
    hint.abs.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK0 hlint

private lemma sp_maj_sum {Z ι : Type} [MeasurableSpace Z] {χ : Measure Z} (F : ι → Z → ℝ)
    (C : ι → ℝ) : ∀ l : List ι, (∀ i ∈ l, Moving.Majorant χ (F i) (C i)) →
      Moving.Majorant χ (fun z => (l.map (fun i => F i z)).sum) ((l.map C).sum) := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨fun _ => 0, integrable_zero _ _ _, by simp, ae_of_all _ fun z => by simp⟩
  | cons i l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact (Moving.Majorant.add (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).mono (ae_of_all _ fun z => le_rfl)

private lemma sp_tau {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (a : ℕ)
    (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w)) (L : List Level)
    (U : Z → ℝ) (b0 : Level → ℝ) (MU : Moving.Majorant u.χ U (u.rayPrice w a))
    (hLat : u.Later f w a) (τ : Times) (a1 b1 c1 e1 : Level)
    (hz : ∀ᵐ z ∂u.χ, |u.piece f w d R z L τ| ≤ Sides.price w.length a *
      (u.joins f w R L τ U z + u.late f w a1 b1 z + u.late f w c1 e1 z))
    (hg : ∀ y ∈ R.freeSlots.diff L, Moving.Majorant u.χ (u.early f w (τ y)) (b0 (τ y)))
    (Φ : Z → ℝ) (hΦ0 : ∀ z, 0 ≤ Φ z) (hΦ : ∀ᵐ z ∂u.χ, Φ z ≤ |u.piece f w d R z L τ|) :
    ∫ z, Φ z ∂u.χ ≤ Sides.price w.length a * (3 * u.rayPrice w a) +
      ((R.freeSlots.diff L).map (fun y => Sides.price w.length a * b0 (τ y))).sum := by
  have hP := (Sides.price_pos w.length a).le
  have ME := sp_maj_sum (χ := u.χ) (fun y => u.early f w (τ y)) (fun y => b0 (τ y))
    (R.freeSlots.diff L) hg
  have MT := (((MU.add ME).add (hLat a1 b1)).add (hLat c1 e1)).scale hP
  have hm : Φ ≤ᵐ[u.χ] fun z => Sides.price w.length a *
      ((U + (fun z => ((R.freeSlots.diff L).map (fun y => u.early f w (τ y) z)).sum) +
        u.late f w a1 b1 + u.late f w c1 e1) z) := by
    filter_upwards [hz, hΦ] with z h1 h2
    exact h2.trans (h1.trans (le_of_eq rfl))
  have hb := (MT.mono hm).bound (ae_of_all _ hΦ0)
  rw [List.sum_map_mul_left]
  have e : Sides.price w.length a * (u.rayPrice w a +
      ((R.freeSlots.diff L).map (fun y => b0 (τ y))).sum + u.rayPrice w a + u.rayPrice w a) =
      Sides.price w.length a * (3 * u.rayPrice w a) +
        Sides.price w.length a * ((R.freeSlots.diff L).map (fun y => b0 (τ y))).sum := by ring
  linarith [hb, e]

private lemma sp_mass (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  unfold freeMeasure
  rw [measureReal_def, QuantitativeFollowup.parisiFreeMeasure_univ, ENNReal.toReal_ofReal]
  · linarith [D.floorRange.1, D.floorRange.2]
  · linarith [D.floorRange.1, D.floorRange.2]

private lemma sp_b0 {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (a : ℕ) (hE : u.Earlier f w a) :
    ∃ b0 : Level → ℝ, (∀ y, 0 ≤ b0 y) ∧ Integrable b0 (freeMeasure x.D) ∧
      ∫ y, b0 y ∂(freeMeasure x.D) ≤ u.rayPrice w a ∧
      ∀ᵐ y ∂(freeMeasure x.D), y ∈ {y | Moving.Majorant u.χ (u.early f w y) (b0 y)} := by
  obtain ⟨B, hBi, hBint, hBae⟩ := hE
  obtain ⟨Bm, hBm⟩ : ∃ Bm : Level → ℝ, B =ᵐ[freeMeasure x.D] Bm :=
    ⟨_, hBi.aestronglyMeasurable.ae_eq_mk⟩
  have hb0i : Integrable (fun y => max (Bm y) 0) (freeMeasure x.D) :=
    (hBi.congr hBm).pos_part
  have hgoodB : ∀ᵐ y ∂(freeMeasure x.D),
      Moving.Majorant u.χ (u.early f w y) (max (Bm y) 0) ∧ B y = max (Bm y) 0 := by
    filter_upwards [hBae, hBm] with y hy hmk
    have hB0 : 0 ≤ B y := by
      obtain ⟨g, _, hg1, hg2⟩ := hy
      exact (integral_nonneg_of_ae (hg2.mono fun z h => h.1)).trans hg1
    have e : B y = max (Bm y) 0 := by rw [← hmk, max_eq_left hB0]
    rw [← e]
    exact ⟨hy, rfl⟩
  refine ⟨fun y => max (Bm y) 0, fun y => le_max_right _ _, hb0i, ?_,
    hgoodB.mono fun y h => h.1⟩
  have := integral_congr_ae (hgoodB.mono fun y h => h.2)
  rw [← this]; exact hBint

set_option maxHeartbeats 1000000 in

private lemma sp_trunc {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (a : ℕ)
    [IsFiniteMeasure u.χ]
    (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w)) (L : List Level) (U : Z → ℝ)
    (G : Z → JointTest (u.len w) x.D.N) (b0 : Level → ℝ)
    (hs : R.freeSlots.Nodup) (hLnd : L.Nodup) (hLs : ∀ t ∈ L, t ∈ R.freeSlots)
    (hlen : ((R.freeSlots.diff L).length : ℝ) ≤ 4)
    (hb0 : ∀ y, 0 ≤ b0 y) (hb0i : Integrable b0 (freeMeasure x.D))
    (hb0int : ∫ y, b0 y ∂(freeMeasure x.D) ≤ u.rayPrice w a)
    (hGd : ∀ᵐ y ∂(freeMeasure x.D), y ∈ {y | Moving.Majorant u.χ (u.early f w y) (b0 y)})
    (MU : Moving.Majorant u.χ U (u.rayPrice w a)) (hray : 0 ≤ u.rayPrice w a)
    (hLat : u.Later f w a)
    (hSA : SlotsAE (freeMeasure x.D) (fun σ => ∃ a1 b1 c1 e1 : Level, ∀ᵐ z ∂u.χ,
      |u.piece f w d R z L σ| ≤ Sides.price w.length a *
        (u.joins f w R L σ U z + u.late f w a1 b1 z + u.late f w c1 e1 z))
      (R.freeSlots.diff L) id)
    (hfz : ∀ᵐ z ∂u.χ, ∀ σ, u.frozen f w d.c R z σ = spF u f w d.c R G (z, σ))
    (FM : Z × Times → ℝ) (hFM : Measurable FM) (C : ℝ) (hC : 0 ≤ C)
    (hFMb : ∀ q, ‖FM q‖ ≤ C)
    (hFM0 : ∀ z, (∀ γ, FM (z, γ) = spF u f w d.c R G (z, γ)) ∨ (∀ γ, FM (z, γ) = 0)) :
    ∫ z, |integrateSlots (freeMeasure x.D) (fun γ => FM (z, γ)) R.freeSlots id| ∂u.χ ≤
      Sides.price w.length a * 7 * u.rayPrice w a := by
  have : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  have hP : 0 < Sides.price w.length a := Sides.price_pos _ _
  have hbound : SlotsAE (freeMeasure x.D) (fun τ =>
      (∫ z, |integrateSlots (freeMeasure x.D) (fun γ => FM (z, γ)) L τ| ∂u.χ) ≤
        Sides.price w.length a * (3 * u.rayPrice w a) +
        ((R.freeSlots.diff L).map (fun y => Sides.price w.length a * b0 (τ y))).sum)
      (R.freeSlots.diff L) id := by
    have hgood := sp_good hGd (R.freeSlots.diff L) [] id (by simp)
    refine (SlotsAE.and _ id hSA hgood).mono _ id ?_
    rintro τ ⟨⟨a1, b1, c1, e1, hz⟩, hg⟩
    refine sp_tau u f w a d R L U b0 MU hLat τ a1 b1 c1 e1 hz
      (fun y hy => hg y (by simpa using hy)) _ (fun z => abs_nonneg _) ?_
    filter_upwards [hfz, hz] with z hz1 hz2
    rcases hFM0 z with h0 | h0
    · have e : (fun γ => FM (z, γ)) = u.frozen f w d.c R z :=
        funext fun γ => (h0 γ).trans (hz1 γ).symm
      rw [e]
    · have e : (fun γ => FM (z, γ)) = fun _ => 0 := funext h0
      rw [e, integrateSlots_zero, abs_zero]
      exact abs_nonneg _
  have hmain := sp_inner (sp_mass x.D) FM hFM hC hFMb R.freeSlots L hs hLnd
    hLs (fun y => Sides.price w.length a * b0 y) (fun y => mul_nonneg hP.le (hb0 y))
    (hb0i.const_mul _) (Sides.price w.length a * (3 * u.rayPrice w a))
    (mul_nonneg hP.le (by positivity)) hbound
  rw [integral_const_mul] at hmain
  have h1 : ((R.freeSlots.diff L).length : ℝ) *
      (Sides.price w.length a * ∫ y, b0 y ∂(freeMeasure x.D)) ≤
      4 * (Sides.price w.length a * u.rayPrice w a) :=
    mul_le_mul hlen (mul_le_mul_of_nonneg_left hb0int hP.le)
      (mul_nonneg hP.le (integral_nonneg hb0)) (by norm_num)
  have e : Sides.price w.length a * 7 * u.rayPrice w a =
      Sides.price w.length a * (3 * u.rayPrice w a) +
        4 * (Sides.price w.length a * u.rayPrice w a) := by ring
  linarith [hmain, h1, e]

set_option maxHeartbeats 1000000 in

private lemma sp_route {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (a : ℕ)
    [IsFiniteMeasure u.χ]
    (hp : ∀ b, Measurable (u.p w.length b)) (hpast : ∀ i, Measurable (fun z => u.past w z i))
    (hdom : ∀ᵐ z ∂u.χ, ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (G : Z → JointTest (u.len w) x.D.N) (hG : Measurable G)
    (hGe : ∀ᵐ z ∂u.χ, G z = u.centered f w z)
    (U : Z → ℝ) (hU : u.Cost U (u.rayPrice w a)) (hU0 : ∀ᵐ z ∂u.χ, 0 ≤ U z)
    (hE : u.Earlier f w a) (hLat : u.Later f w a)
    (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w)) (hR : R ∈ d.c.rs)
    (L : List Level) (hSl : u.Slice f w d R U a L) :
    u.Cost (u.hold f w d.c R) (Sides.price w.length a * 7 * u.rayPrice w a) := by
  have : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  obtain ⟨hLnd, hLs, hSA⟩ := hSl
  have hs : R.freeSlots.Nodup := freeSlots_unique d.c.valid.fresh hR
  have hlen : ((R.freeSlots.diff L).length : ℝ) ≤ 4 := by
    have h1 := (List.diff_sublist R.freeSlots L).length_le
    have h2 := (freeSlots_sub hR).length_le
    have h3 : (d.c.tags.map Prod.fst).length = 4 := by rw [d.order]; simp [marks]
    simp only [List.length_map] at h2 h3
    exact_mod_cast (h1.trans h2).trans h3.le
  have hray : 0 ≤ u.rayPrice w a := (UpperFlank.listAbs_nonneg _ _).trans hU.2
  have hP : 0 < Sides.price w.length a := Sides.price_pos _ _
  obtain ⟨b0, hb0, hb0i, hb0int, hGd⟩ := sp_b0 u f w a hE
  have MU : Moving.Majorant u.χ U (u.rayPrice w a) :=
    ⟨U, hU.1, (integral_mono hU.1 hU.1.abs (fun z => le_abs_self _)).trans hU.2,
      hU0.mono fun z h => ⟨h, le_rfl⟩⟩
  have hfz : ∀ᵐ z ∂u.χ, ∀ σ, u.frozen f w d.c R z σ = spF u f w d.c R G (z, σ) := by
    filter_upwards [hGe, hdom] with z h1 h2
    exact fun σ => sp_frozen_eq u f w d.c R hR G z h1 h2 σ
  have hF := sp_F_meas u f w d.c R G hG hp hpast
  obtain ⟨K, hK0, hKb⟩ := sp_F_bound u f w d.c R hR G
  obtain ⟨Sm, hSmd⟩ : ∃ Sm : ℕ → Set Z, Sm = fun M : ℕ => {z | ∀ y, |G z y| ≤ (M : ℝ)} :=
    ⟨_, rfl⟩
  have hSm : ∀ M, MeasurableSet (Sm M) := fun M => by
    have e : Sm M = ⋂ y, {z | |G z y| ≤ M} := by rw [hSmd]; ext z; simp
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le ((measurable_pi_apply y).comp hG).abs measurable_const
  have hSmM : ∀ M z, z ∈ Sm M ↔ ∀ y, |G z y| ≤ M := fun M z => by rw [hSmd]; rfl
  have hSmono : Monotone Sm := fun M M' h z hz =>
    (hSmM M' z).mpr fun y => ((hSmM M z).mp hz y).trans (by exact_mod_cast h)
  have hScov : ∀ z, ∃ M, z ∈ Sm M := by
    intro z
    obtain ⟨y0, hy0⟩ := Finite.exists_max (fun y => |G z y|)
    exact ⟨⌈|G z y0|⌉₊, (hSmM _ z).mpr fun y => (hy0 y).trans (Nat.le_ceil _)⟩
  obtain ⟨H, hHd⟩ : ∃ H : Z → ℝ, H = fun z =>
      integrateSlots (freeMeasure x.D) (fun γ => spF u f w d.c R G (z, γ)) R.freeSlots id :=
    ⟨_, rfl⟩
  have hpair : Measurable (fun z : Z => ((z, (id : Times)) : Z × Times)) :=
    measurable_id.prodMk measurable_const
  have hH : Measurable H := by
    have h1 := (measurable_integrateSlots_family (freeMeasure x.D) R.freeSlots
      (spF u f w d.c R G) hF).comp hpair
    rw [hHd]
    exact h1
  have hM : ∀ M : ℕ, Integrable ((Sm M).indicator H) u.χ ∧
      ∫ z, |(Sm M).indicator H z| ∂u.χ ≤ Sides.price w.length a * 7 * u.rayPrice w a := by
    intro M
    obtain ⟨FM, hFMd⟩ : ∃ FM : Z × Times → ℝ,
        FM = fun q => if q.1 ∈ Sm M then spF u f w d.c R G q else 0 := ⟨_, rfl⟩
    have hFM : Measurable FM := by
      rw [hFMd]; exact Measurable.ite ((hSm M).preimage measurable_fst) hF measurable_const
    have hFMb : ∀ q, ‖FM q‖ ≤ K * M := by
      intro q
      rw [hFMd]
      by_cases hq : q.1 ∈ Sm M
      · simp only [ite_eq_left hq]; exact hKb M (Nat.cast_nonneg M) q ((hSmM M q.1).mp hq)
      · simp only [ite_eq_right hq, norm_zero]; positivity
    have hFM0 : ∀ z, (∀ γ, FM (z, γ) = spF u f w d.c R G (z, γ)) ∨ (∀ γ, FM (z, γ) = 0) := by
      intro z
      rw [hFMd]
      by_cases hz : z ∈ Sm M
      · exact .inl fun γ => ite_eq_left hz
      · exact .inr fun γ => ite_eq_right hz
    have heq : ∀ z, integrateSlots (freeMeasure x.D) (fun γ => FM (z, γ)) R.freeSlots id =
        (Sm M).indicator H z := by
      intro z
      by_cases hz : z ∈ Sm M
      · rw [Set.indicator_of_mem hz, hHd, hFMd]
        congr 1
        funext γ
        exact ite_eq_left hz
      · rw [Set.indicator_of_notMem hz, hFMd]
        have e : (fun γ => (fun q : Z × Times => if q.1 ∈ Sm M then spF u f w d.c R G q
            else 0) (z, γ)) = fun _ => 0 := funext fun γ => ite_eq_right hz
        rw [e]
        exact integrateSlots_zero _ _ _
    have hm' : Measurable
        (fun z => integrateSlots (freeMeasure x.D) (fun γ => FM (z, γ)) R.freeSlots id) :=
      (measurable_integrateSlots_family (freeMeasure x.D) R.freeSlots FM hFM).comp hpair
    have hI : Integrable ((Sm M).indicator H) u.χ :=
      (Integrable.of_bound hm'.aestronglyMeasurable
        ((freeMeasure x.D).real univ ^ R.freeSlots.length * (K * M))
        (ae_of_all _ fun z => integrateSlots_norm_le _ _ _ (by positivity)
          (fun γ => hFMb (z, γ)) id)).congr (ae_of_all _ heq)
    refine ⟨hI, ?_⟩
    have hT := sp_trunc u f w a d R L U G b0 hs hLnd hLs hlen hb0 hb0i hb0int hGd MU hray hLat
      hSA hfz FM hFM (K * M) (by positivity) hFMb hFM0
    simp only [heq] at hT
    exact hT
  obtain ⟨hHi, hHb⟩ := sp_limit H hH Sm hSm hSmono hScov
    (mul_nonneg (mul_nonneg hP.le (by norm_num)) hray) (fun M => (hM M).1) (fun M => (hM M).2)
  have hae : u.hold f w d.c R =ᵐ[u.χ] H := by
    filter_upwards [hfz] with z hz
    rw [hHd]
    show integrateSlots (freeMeasure x.D) (u.frozen f w d.c R z) R.freeSlots id = _
    rw [show u.frozen f w d.c R z = fun γ => spF u f w d.c R G (z, γ) from funext hz]
  refine ⟨hHi.congr hae.symm, ?_⟩
  have hae' : (fun z => |u.hold f w d.c R z|) =ᵐ[u.χ] fun z => |H z| :=
    hae.mono fun z h => by simp only [h]
  calc UpperFlank.listAbs u.χ (u.hold f w d.c R) = ∫ z, |u.hold f w d.c R z| ∂u.χ := rfl
    _ = ∫ z, |H z| ∂u.χ := integral_congr_ae hae'
    _ ≤ _ := hHb

private lemma sp_G {Z : Type} [MeasurableSpace Z] {χ : Measure Z} {ι : Type} [Countable ι]
    (F : Z → ι → ℝ) (h : ∀ y, AEStronglyMeasurable (fun z => F z y) χ) :
    ∃ G : Z → ι → ℝ, Measurable G ∧ ∀ᵐ z ∂χ, G z = F z := by
  refine ⟨fun z y => (h y).mk _ z,
    measurable_pi_iff.mpr (fun y => (h y).stronglyMeasurable_mk.measurable), ?_⟩
  have := ae_all_iff.mpr (fun y => (h y).ae_eq_mk)
  filter_upwards [this] with z hz
  funext y
  exact (hz y).symm

private lemma sp_const (d a k : ℕ) (hk : 2 * a + 7 ≤ k) (A poly Mm : ℝ) (hA : (k : ℝ) ≤ A)
    (hpoly : 0 ≤ poly) (hM : 0 < Mm) :
    Sides.price d a * 7 * (Sides.price d a * poly * A ^ 150 / Mm) ≤
      Sides.price d k * poly * A ^ 200 / Mm := by
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
  have hA1 : 7 ≤ A := hk7.trans hA
  have hA50 : (7 : ℝ) ≤ A ^ 50 := hA1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hpp : Sides.price d a * Sides.price d a ≤ Sides.price d k := by
    unfold Sides.price
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have : a + a ≤ k := by omega
    calc a * (d + 1) ^ 2 + a * (d + 1) ^ 2 = (a + a) * (d + 1) ^ 2 := by ring
      _ ≤ k * (d + 1) ^ 2 := Nat.mul_le_mul_right _ this
  have hX : 0 ≤ poly * A ^ 150 := mul_nonneg hpoly (by positivity)
  have hPk : 0 ≤ Sides.price d k := (Sides.price_pos _ _).le
  have key : Sides.price d a * 7 * (Sides.price d a * poly * A ^ 150) ≤
      Sides.price d k * poly * A ^ 200 := by
    calc Sides.price d a * 7 * (Sides.price d a * poly * A ^ 150)
        = (Sides.price d a * Sides.price d a) * 7 * (poly * A ^ 150) := by ring
      _ ≤ Sides.price d k * A ^ 50 * (poly * A ^ 150) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpp hA50 (by norm_num) hPk) hX
      _ = Sides.price d k * poly * A ^ 200 := by ring
  calc Sides.price d a * 7 * (Sides.price d a * poly * A ^ 150 / Mm)
      = (Sides.price d a * 7 * (Sides.price d a * poly * A ^ 150)) / Mm := by ring
    _ ≤ (Sides.price d k * poly * A ^ 200) / Mm := div_le_div_of_nonneg_right key hM.le

public theorem ShortShiftSlotPay : SKSharp.ShortShiftSlotPayStatement := by
  unfold SKSharp.ShortShiftSlotPayStatement SKSharp.ShortThen
  intro Z _ s a
  refine Filter.eventually_atTop.2 ⟨2 * a + 7, fun k hk =>
    Filter.Eventually.of_forall fun n x hkA u hu f w _ hP => ?_⟩
  obtain ⟨⟨⟨hLoc, hOld⟩, hE, hLat⟩, hSl⟩ := hP
  obtain ⟨U, hUc, hUcov⟩ := hOld
  show ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R →
    u.Cost (u.hold f w d.c R)
      (Sides.price w.length k * UpperFlank.shortPolynomial u.j * x.A ^ 200 / x.M)
  intro d R hreg
  have hR : R ∈ d.c.rs := hreg.1.1
  obtain ⟨L, hL⟩ := hSl U hUcov d R hreg
  have : IsFiniteMeasure u.χ := hu.listFinite
  obtain ⟨hMarks, hStage, _, hmeas, _⟩ := hLoc
  have hpast : ∀ i, Measurable (fun z => u.past w z i) := hMarks.2.2.1
  have hp : ∀ b, Measurable (u.p w.length b) := fun b => (hStage.1 b).1
  have hdom : ∀ᵐ z ∂u.χ, ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hStage.2.2.mono fun z h => h.2.2.2.2.2.2.2
  have hU0 : ∀ᵐ z ∂u.χ, 0 ≤ U z := hUcov.mono fun z h => h.1
  obtain ⟨G, hG, hGe⟩ := sp_G (fun z => u.centered f w z) hmeas
  have hc := sp_route u f w a hp hpast hdom G hG hGe U hUc hU0 hE hLat d R hR L hL
  refine ⟨hc.1, hc.2.trans ?_⟩
  exact sp_const w.length a k hk x.A (UpperFlank.shortPolynomial u.j) x.M hkA
    (by unfold UpperFlank.shortPolynomial; positivity) (Energy.clockMass_pos x.D f.ht.1)

end SKSharp.Short.Proofs
