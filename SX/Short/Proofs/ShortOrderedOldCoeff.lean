module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Multiset SKUpper
open Heat Heat.CompactTree Heat.Spine Heat.Placement Heat.Sites Heat.MarkedNames
open Heat.CompactShape Heat.Cubic Scalar Cavity UpperFlank Thermal
open scoped Classical

noncomputable section

set_option maxHeartbeats 600000

private abbrev X := ShortOrderedFour.X
private abbrev Tree := CompactTree X
private abbrev oldA : X := .inl (none, false)
private abbrev oldB : X := .inl (none, true)
private abbrev sideA : X := .inl (some 0, false)
private abbrev sideB : X := .inl (some 0, true)

private def current (p : Level) (L R : Tree) : Tree :=
  .fork p (.cons L (.cons R .nil))

private def previous (q : Level) (C D V : Tree) : Tree :=
  .fork q (.cons C (.cons D (.cons V .nil)))

private theorem joint_shape (q p : Level) :
    jointTree (![q],p) = previous q (twig sideA) (twig sideB) (current p (twig oldA) (twig oldB)) := by
  simp only [jointTree, jointPast, List.ofFn_succ, List.ofFn_zero, combTree, comb]
  rfl

private theorem set_values (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 ∧ c.set q p σ 1 = 1 ∧ c.set q p σ c.q = q ∧ c.set q p σ c.p = p := by
  have h0q := c.hq.ne
  have h0p := (c.hq.trans c.hp).ne
  have h1q := (c.hp.trans c.ht).ne'
  have h1p := c.ht.ne'
  exact ⟨by simp [ShortOrderedChart.set, h0q, h0p],
    by simp [ShortOrderedChart.set, h1q, h1p],
    by simp [ShortOrderedChart.set, c.hp.ne], by simp [ShortOrderedChart.set]⟩

private theorem slot_length (e : ShortOrderedFour) : e.c.slots.length = 4 := by
  simpa [marks] using congrArg List.length e.order

private theorem base_size (q p : Level) : (jointTree (![q],p)).size = 6 := by
  rw [joint_shape]
  rfl

private theorem endpoint_bounds {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    ∀ᵐ z ∂d.χ, z.2 < z.1 ∧ 0 < z.2 ∧
      cdf d.D z.2 ≤ 2 * d.x.v ∧ cdf d.D z.1 ≤ 2 * d.x.v ∧
      (varianceMap d.D z.1 : ℝ) ≤ s.K.far * d.x.v := by
  filter_upwards [d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)] with z hz
  have near (t : Level) (ht : t ∈ d.x.S) :
      t ∈ hardNear d.D d.x.i s.K.far ∧ t ∈ physicalInterior := ht.1.1.1
  have hc (t : Level) (ht : t ∈ d.x.S) : cdf d.D t ≤ 2 * d.x.v := by
    rcases (near t ht).1.1.2.2 with h | ⟨h,he⟩
    · exact h.le
    · rw [he]
      exact h.le
  exact ⟨hz.1, (near _ hz.2.2.1).2.1, hc _ hz.2.2.1, hc _ hz.2.1, (near _ hz.2.1).1.2⟩

private theorem row_rate {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    d.Q.scalarRate ≤ 2 * s.β ^ 2 := by
  rw [CompactRow.ofTrial_scalarRate d.D d.f.hm d.f.size d.f.ht d.f.hc]
  have hβ : d.D.β = s.β := d.x.time.2.1
  have hN : 1 ≤ (d.D.N : ℝ) := by exact_mod_cast d.D.positiveSize
  have h := (le_abs_self _).trans (scalarSpeed_error_le d.D)
  have h' : d.D.β ^ 2 / (d.D.N : ℝ) ≤ d.D.β ^ 2 :=
    div_le_self (sq_nonneg _) hN
  rw [← hβ]
  linarith

private theorem retime_strict (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels)
    (q p : Level) (hq : 0 < q) (hp : q < p) (σ : Times) (h : e.c.legal R q p σ) :
    StrictAt 0 (R.tree.retimeClocks (e.c.set q p σ)) := by
  let τ := e.c.set q p σ
  obtain ⟨h0,_,ha,hb⟩ := set_values e.c q p σ
  rw [← h0]
  apply (order_route τ hR).mpr
  refine ⟨?_,h⟩
  rw [joint_shape]
  simp [τ, previous, current, CompactTree.retimeClocks, CompactForest.retimeClocks,
    strict_fork, orderedForest, orderedForks, h0, ha, hb, hq, hp, twig]

private def joins (p : Level) : Draw → Prop
  | .join q _ => q = p
  | _ => False

private theorem join_bound (D : Trial) (σ : Times) (p : Level) (j : ℕ) :
    |(Draw.join p j).coeff (.ofFree D.s (freeMeasure D)) σ| ≤ (1 + (j : ℝ)) * cdf D (σ p) := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hR : w.right (σ p) = cdf D (σ p) :=
    (nativeScalarWeights_right_eq_ofFree D.profile.val D.s hs D.profile.property (σ p)).symm
  have hL : 0 ≤ w.left (σ p) := add_nonneg hs.1 measureReal_nonneg
  have hLR : w.left (σ p) ≤ w.right (σ p) :=
    add_le_add_right (measureReal_mono Iio_subset_Iic_self (measure_ne_top ν _)) _
  change |w.left (σ p) - (j:ℝ) * w.right (σ p)| ≤ _
  rw [hR] at hLR ⊢
  calc
    _ ≤ |w.left (σ p)| + |(j:ℝ) * cdf D (σ p)| := abs_sub _ _
    _ = w.left (σ p) + (j:ℝ) * cdf D (σ p) := by
      rw [abs_of_nonneg hL, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL.trans hLR))]
    _ ≤ (1 + (j:ℝ)) * cdf D (σ p) := by rw [add_mul, one_mul]; gcongr

private theorem draw_bounds {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) (σ : Times) :
    R.draws.length = 4 ∧ ∀ j ∈ R.draws, j.degree ≤ 14 ∧ |j.coeff d.weights σ| ≤ 16 := by
  obtain ⟨_,hlen,hdeg⟩ := route_size hR
  rw [slot_length e] at hlen hdeg
  rw [base_size] at hdeg
  refine ⟨hlen,fun j hj => ⟨hdeg j hj,?_⟩⟩
  have h : (j.degree : ℝ) ≤ 14 := by exact_mod_cast hdeg j hj
  cases j with
  | stay => norm_num [Draw.coeff]
  | birth => norm_num [Draw.coeff]
  | join p k =>
    refine (join_bound d.D σ p k).trans ?_
    have hk : (k : ℝ) ≤ 14 := h
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ 1 + (k : ℝ))
      (Paper.parisiCDF_le_one _ _)).trans (by linarith)

private theorem draws_bound {w : CompactWeights} {σ : Times} {ds : List Draw}
    (h : ∀ j ∈ ds, |j.coeff w σ| ≤ 16) : |(ds.map (Draw.coeff w σ)).prod| ≤ 16 ^ ds.length := by
  induction ds with
  | nil => simp
  | cons j ds ih =>
    rw [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h _ (List.mem_cons_self ..))
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) (abs_nonneg _) (by norm_num)

private theorem draws_with_small {w : CompactWeights} {σ : Times} {ds : List Draw}
    (h : ∀ j ∈ ds, |j.coeff w σ| ≤ 16) {j : Draw} (hj : j ∈ ds)
    {b : ℝ} (hb : |j.coeff w σ| ≤ b) :
    |(ds.map (Draw.coeff w σ)).prod| ≤ b * 16 ^ ds.length := by
  have hb₀ := (abs_nonneg _).trans hb
  induction ds with
  | nil => simp at hj
  | cons a ds ih =>
    have ht := fun i hi => h i (List.mem_cons_of_mem a hi)
    rw [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
    rcases List.mem_cons.mp hj with he | hm
    · subst a
      have hp := draws_bound (w := w) (σ := σ) ht
      refine (mul_le_mul hb hp (abs_nonneg _) hb₀).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact (mul_le_mul (h _ (List.mem_cons_self ..)) (ih ht hm)
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem forest_steps_append {Y : Type} (x : Y) (u a : Level)
    (L R : CompactForest Y) :
    forestSteps x u a (L.append R) =
      (forestSteps x u a L).map (Step.map (fun L' => L'.append R)) ++
      (forestSteps x u a R).map (Step.map (L.append ·)) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil =>
    simp only [CompactForest.append, forestSteps, List.map_nil, List.nil_append]
    rw [show Step.map (fun t : CompactForest Y => t) = id from funext fun t => by cases t; rfl]
    exact (List.map_id _).symm
  | cons T ts _ ih =>
    simp only [CompactForest.append,forestSteps,ih,List.map_append,List.map_map,List.append_assoc]
    rfl

private theorem step_plug {Y : Type} {x : Y} {u : Level}
    (S : Spine Y) (V : CompactTree Y) (P : CompactTree Y → Prop)
    (Safe : Draw → Prop) (hV : P V)
    (hP : ∀ a t, t ∈ steps x u a V → Safe t.draw →
      ∃ (S' : Spine Y) (U : CompactTree Y), t.result = S'.plug U ∧ P U)
    {a : Level} {s : Step (CompactTree Y)} (hs : s ∈ steps x u a (S.plug V))
    (hf : Safe s.draw) :
    ∃ (S' : Spine Y) (U : CompactTree Y), s.result = S'.plug U ∧ P U := by
  induction S generalizing a s with
  | hole => exact hP a s hs hf
  | fork q L S R ih =>
    simp only [Spine.plug,steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ⟨t,ht,rfl⟩ | rfl | rfl
    · rw [forest_steps_append] at ht
      simp only [forestSteps,List.mem_append,List.mem_map] at ht
      rcases ht with (⟨g,hg,rfl⟩ | ⟨g,(⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩),rfl⟩)
      · exact ⟨.fork q g.result S R,V,rfl,hV⟩
      · obtain ⟨S',U,hE,hU⟩ := ih hj hf
        exact ⟨.fork q L S' R,U,by simp [Step.map,Spine.plug,hE],hU⟩
      · exact ⟨.fork q L S j.result,V,rfl,hV⟩
    · exact ⟨.fork q (.cons (twig x) L) S R,V,rfl,hV⟩
    · exact ⟨(.fork q L S R : Spine Y).lb x u,V,rfl,hV⟩

private def underSpine {Y : Type} (P : CompactTree Y → Prop) (V : CompactTree Y) : Prop :=
  ∃ (S : Spine Y) (U : CompactTree Y), V = S.plug U ∧ P U

private def currentShape (p : Level) (V : Tree) : Prop :=
  ∃ L R, V = current p L R ∧ oldA ∈ L.labels ∧ oldB ∈ R.labels

private def previousShape (q p : Level) (U : Tree) : Prop :=
  ∃ C D V, U = previous q C D V ∧ sideA ∈ C.labels ∧ sideB ∈ D.labels ∧
    underSpine (currentShape p) V

private theorem steps_keep_label {Y : Type} {x z : Y} {u a : Level}
    {T : CompactTree Y} {s : Step (CompactTree Y)} (hs : s ∈ steps x u a T)
    (hz : z ∈ T.labels) : z ∈ s.result.labels := by
  rw [step_names x u a T hs]
  exact Multiset.mem_cons_of_mem hz

private theorem current_step {p u a : Level} {x : X} {V : Tree} (hV : currentShape p V)
    {s : Step Tree} (hs : s ∈ steps x u a V) (hf : ¬joins p s.draw) :
    underSpine (currentShape p) s.result := by
  obtain ⟨L,R,rfl,hL,hR⟩ := hV
  simp only [current,steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ⟨g,hg,rfl⟩ | rfl | rfl
  · simp only [forestSteps,List.mem_append,List.mem_map,List.not_mem_nil,false_and,exists_false,or_false] at hg
    rcases hg with ⟨t,ht,rfl⟩ | ⟨t,⟨j,hj,rfl⟩,rfl⟩
    · exact ⟨.hole,_,rfl,_,_,rfl,steps_keep_label ht hL,hR⟩
    · exact ⟨.hole,_,rfl,_,_,rfl,hL,steps_keep_label hj hR⟩
  · exact (hf rfl).elim
  · exact ⟨(Spine.hole : Spine X).lb x u,_,rfl,_,_,rfl,hL,hR⟩

private theorem previous_step {p q u a : Level} {x : X} {U : Tree} (hU : previousShape q p U)
    {s : Step Tree} (hs : s ∈ steps x u a U) (hq : ¬joins q s.draw) (hp : ¬joins p s.draw) :
    underSpine (previousShape q p) s.result := by
  obtain ⟨C,D,V,rfl,hC,hD,hV⟩ := hU
  simp only [previous,steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ⟨g,hg,rfl⟩ | rfl | rfl
  · simp only [forestSteps,List.mem_append,List.mem_map,List.not_mem_nil,false_and,exists_false,or_false] at hg
    rcases hg with ⟨t,ht,rfl⟩ | ⟨t,(⟨j,hj,rfl⟩ | ⟨j,⟨b,hb,rfl⟩,rfl⟩),rfl⟩
    · exact ⟨.hole,_,rfl,_,_,_,rfl,steps_keep_label ht hC,hD,hV⟩
    · exact ⟨.hole,_,rfl,_,_,_,rfl,hC,steps_keep_label hj hD,hV⟩
    · obtain ⟨S,W,rfl,hW⟩ := hV
      have he := step_plug S W (currentShape p) (fun d => ¬joins p d) hW
        (fun _ _ ht ht' => current_step hW ht ht') hb hp
      exact ⟨.hole,_,rfl,_,_,_,rfl,hC,hD,he⟩
  · exact (hq rfl).elim
  · exact ⟨(Spine.hole : Spine X).lb x u,_,rfl,_,_,_,rfl,hC,hD,hV⟩

private theorem route_preserves {Y : Type} (P : CompactTree Y → Prop) (Safe : Draw → Prop)
    (hStep : ∀ {x u a T} {t : Step (CompactTree Y)},
      P T → t ∈ steps x u a T → Safe t.draw → P t.result)
    {a : Level} {T : CompactTree Y} {l : List (Y × Level)} {R : Route Y}
    (hT : P T) (hR : R ∈ routes a l T) (hSafe : ∀ t ∈ R.draws, Safe t) : P R.tree := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    exact hR ▸ hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨t,ht,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    exact ih (R := r) (hStep hT ht (hSafe _ (List.mem_cons_self ..))) hr
      (fun j hj => hSafe j (List.mem_cons_of_mem _ hj))

private theorem route_shape (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels)
    (hSafe : ∀ t ∈ R.draws, ¬joins e.c.q t ∧ ¬joins e.c.p t) :
    underSpine (previousShape e.c.q e.c.p) R.tree := by
  refine route_preserves (underSpine (previousShape e.c.q e.c.p))
    (fun t => ¬joins e.c.q t ∧ ¬joins e.c.p t) ?_ ?_ hR hSafe
  · rintro x u a T t ⟨S,V,rfl,hV⟩ ht hF
    exact step_plug S V _ (fun j => ¬joins e.c.q j ∧ ¬joins e.c.p j) hV
      (fun _ _ hu hh => previous_step hV hu hh.1 hh.2) ht hF
  · rw [joint_shape]
    refine ⟨.hole,_,rfl,_,_,_,rfl,?_,?_,.hole,_,rfl,_,_,rfl,?_,?_⟩ <;>
      (change _ ∈ _ ::ₘ 0; exact Multiset.mem_cons_self _ _)

mutual
  private theorem step_reduced {Y : Type} {x : Y} {u a : Level} {T : CompactTree Y}
      {s : Step (CompactTree Y)} (hs : s ∈ steps x u a T) (hT : T.Reduced) :
      s.result.Reduced := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl
      · exact fun h => Multiset.notMem_zero x (h ▸ Multiset.mem_cons_self x A)
      · exact ⟨by rfl, hT, by simp [twig,Reduced], trivial⟩
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨g,hg,rfl⟩ | rfl | rfl
      · obtain ⟨he,hg'⟩ := forest_step_reduced hg hT.2
        exact ⟨he ▸ hT.1,hg'⟩
      · exact ⟨by have h := hT.1; change 2 ≤ 1 + cs.length; omega,
          by simp [twig,Reduced], hT.2⟩
      · exact ⟨by rfl, hT, by simp [twig,Reduced], trivial⟩
  termination_by structural T

  private theorem forest_step_reduced {Y : Type} {x : Y} {u a : Level} {cs : CompactForest Y}
      {s : Step (CompactForest Y)} (hs : s ∈ forestSteps x u a cs)
      (hT : ReducedForest cs) : s.result.length = cs.length ∧ ReducedForest s.result := by
    cases cs with
    | nil => simp only [forestSteps,List.not_mem_nil] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact ⟨rfl, step_reduced hj hT.1,hT.2⟩
      · obtain ⟨he,hj'⟩ := forest_step_reduced hj hT.2
        exact ⟨congrArg (1+·) he,hT.1,hj'⟩
  termination_by structural cs
end

private theorem route_reduced (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) :
    R.tree.Reduced := by
  refine route_preserves CompactTree.Reduced (fun _ => True)
    (fun hT hs _ => step_reduced hs hT) ?_ hR (fun _ _ => trivial)
  change (combTree oldA oldB e.c.p (jointPast ![e.c.q])).Reduced
  exact comb_reduced oldA oldB _ _

private theorem empty_spine {Y : Type} {S : Spine Y} {V : CompactTree Y}
    (hR : (S.plug V).Reduced) (hS : S.labels.card = 0) : S = .hole := by
  cases S with
  | hole => rfl
  | fork q L S R =>
    change 2 ≤ (L.append (.cons (S.plug V) R)).length ∧
      ReducedForest (L.append (.cons (S.plug V) R)) at hR
    have hF := (reducedForest_append_iff L (.cons (S.plug V) R)).mp hR.2
    have hl := reducedForest_length_le_card hF.1
    have hr := reducedForest_length_le_card hF.2.2
    rw [Spine.length_append] at hR
    simp only [Spine.labels,Multiset.card_add] at hS
    have hlen := hR.1
    change 2 ≤ L.length + (1 + R.length) at hlen
    omega

private theorem fork_slot {Y : Type} (p : Level) (F : CompactForest Y) :
    p ∈ (CompactTree.fork p F).windowForks univ := by
  rw [CompactTree.windowForks,ite_eq_left (Set.mem_univ p)]
  exact Multiset.mem_cons_self _ _

private theorem focus_slot {Y : Type} (p : Level) (S : Spine Y) (F : CompactForest Y) :
    p ∈ (S.plug (.fork p F)).windowForks univ := by
  rw [plug_slots]
  exact Multiset.mem_add.mpr (Or.inr (fork_slot p F))

private theorem cut_unique {Y : Type} {p : Level} (L M : CompactForest Y)
    {T U : CompactTree Y} {R N : CompactForest Y}
    (ht : p ∈ T.windowForks univ) (hu : p ∈ U.windowForks univ)
    (hl : p ∉ L.windowForks univ) (hm : p ∉ M.windowForks univ)
    (he : L.append (.cons T R) = M.append (.cons U N)) :
    L = M ∧ T = U ∧ R = N := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) generalizing M with
  | leaf => trivial
  | fork => trivial
  | nil =>
    cases M with
    | nil =>
      obtain ⟨he₁,he₂⟩ := CompactForest.cons.inj he
      exact ⟨rfl,he₁,he₂⟩
    | cons v M =>
      have hv := (CompactForest.cons.inj he).1
      exact (hm (Multiset.mem_add.mpr (Or.inl (hv ▸ ht)))).elim
  | cons v L _ ih =>
    cases M with
    | nil =>
      have hv := (CompactForest.cons.inj he).1
      exact (hl (Multiset.mem_add.mpr (Or.inl (hv.symm ▸ hu)))).elim
    | cons w M =>
      obtain ⟨hvw,hTail⟩ := CompactForest.cons.inj he
      subst w
      obtain ⟨rfl,hT,hR⟩ := ih M (fun h => hl (Multiset.mem_add.mpr (Or.inr h)))
        (fun h => hm (Multiset.mem_add.mpr (Or.inr h))) hTail
      exact ⟨rfl,hT,hR⟩

private theorem focus_unique {Y : Type} {p : Level} {F G : CompactForest Y}
    (S U : Spine Y) (he : S.plug (.fork p F) = U.plug (.fork p G))
    (hN : ((S.plug (.fork p F)).windowForks univ).Nodup) :
    S = U ∧ F = G := by
  induction S generalizing U with
  | hole =>
    cases U with
    | hole => exact ⟨rfl,(CompactTree.fork.inj he).2⟩
    | fork q L U R =>
      have hq := (CompactTree.fork.inj he).1
      subst q
      rw [he] at hN
      simp only [Spine.plug,CompactTree.windowForks,Set.mem_univ,ite_true,Multiset.nodup_cons,
        CompactForest.windowForks_append,CompactForest.windowForks,Multiset.mem_add,not_or] at hN
      exact (hN.1.2.1 (focus_slot p U G)).elim
  | fork q L S R ih =>
    cases U with
    | hole =>
      have hq := (CompactTree.fork.inj he).1
      subst q
      simp only [Spine.plug,CompactTree.windowForks,Set.mem_univ,ite_true,Multiset.nodup_cons,
        CompactForest.windowForks_append,CompactForest.windowForks,Multiset.mem_add,not_or] at hN
      exact (hN.1.2.1 (focus_slot p S F)).elim
    | fork r M U N =>
      obtain ⟨rfl,heF⟩ := CompactTree.fork.inj he
      have hNl := hN
      have hNm := hN
      rw [he] at hNm
      simp only [Spine.plug,CompactTree.windowForks,Set.mem_univ,ite_true,Multiset.nodup_cons,
        CompactForest.windowForks_append,CompactForest.windowForks,Multiset.nodup_add] at hNl hNm
      have hs := focus_slot p S F
      have hu := focus_slot p U G
      have hl : p ∉ L.windowForks univ := fun h =>
        Multiset.disjoint_left.mp hNl.2.2.2 h (Multiset.mem_add.mpr (Or.inl hs))
      have hm : p ∉ M.windowForks univ := fun h =>
        Multiset.disjoint_left.mp hNm.2.2.2 h (Multiset.mem_add.mpr (Or.inl hu))
      obtain ⟨rfl,he',rfl⟩ := cut_unique L M hs hu hl hm heF
      obtain ⟨rfl,rfl⟩ := ih U he' hNl.2.2.1.1
      exact ⟨rfl,rfl⟩

private def beforeCurrent (q : Level) (C D : Tree) (S : Spine X) : Spine X :=
  .fork q (.cons C (.cons D .nil)) S .nil

private theorem departure_side (S U : Spine X) (q a : Level) (C D : Tree) (z : X)
    (hs : q ∉ outerSlots S) (hu : q ∉ outerSlots U)
    (hm : z ∈ (S.concat (beforeCurrent q C D U)).labels)
    (hd : exteriorDeparture a (S.concat (beforeCurrent q C D U)) z = q) :
    z ∈ C.labels ∨ z ∈ D.labels := by
  induction S generalizing a with
  | hole =>
    by_contra h
    simp only [Spine.concat,beforeCurrent,exteriorDeparture,forestLabels,add_zero,
      Multiset.mem_add,Multiset.notMem_zero,or_false,h,ite_false] at hd
    have hz : z ∈ U.labels := by
      simpa only [Spine.concat,beforeCurrent,Spine.labels,forestLabels,add_zero,
        Multiset.mem_add,h, false_or] using hm
    exact hu (hd ▸ exteriorDeparture_mem_outer U q z hz)
  | fork t L S R ih =>
    have hne : t ≠ q := fun he => hs (he ▸ Multiset.mem_cons_self _ _)
    have ht : q ∉ outerSlots S := fun h =>
      hs (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl h)))))
    by_cases hz : z ∈ forestLabels L ∨ z ∈ forestLabels R
    · exact (hne (by simpa only [Spine.concat,exteriorDeparture,hz,ite_true] using hd)).elim
    · push Not at hz
      apply ih t ht
      · simpa only [Spine.concat,Spine.labels,Multiset.mem_add,hz.1,hz.2,false_or,or_false] using hm
      · simpa only [Spine.concat,exteriorDeparture,hz.1,hz.2,false_or,ite_false] using hd

private theorem current_children {m : ℕ} (T : Fin m → Tree) (L R : Tree)
    (he : indexedForest T = .cons L (.cons R .nil))
    {r s : Fin m} (hrs : r ≠ s) :
    (T r = L ∧ T s = R) ∨ (T r = R ∧ T s = L) := by
  have hm := congrArg CompactForest.length he
  rw [indexedForest_length] at hm
  change m = 2 at hm
  subst m
  have hl : T 0 = L := (CompactForest.cons.inj he).1
  have hr : T 1 = R := (CompactForest.cons.inj (CompactForest.cons.inj he).2).1
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · exact Or.inl ⟨hl,hr⟩
  · exact Or.inr ⟨hr,hl⟩
  · exact (hrs rfl).elim

private theorem outside_marks {S : Spine X} {m : ℕ} {T : Fin m → Tree}
    {i : ℕ} {r : Fin m} {x : X} (hx : OutsideOne S T i r x) :
    ∃ b : Bool, x = mark i b ∧ mark i (!b) ∈ (T r).labels := by
  rcases hx.arms with ⟨he,hi⟩ | ⟨he,hi⟩
  · exact ⟨false,he.symm,hi⟩
  · exact ⟨true,he.symm,hi⟩

private theorem label_count (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) :
    R.tree.labels.card = 8 := by
  rw [route_names hR,Multiset.card_add,Multiset.coe_card,List.length_map,slot_length e,joint_shape]
  rfl

private theorem card_lower {A B : Multiset X} (hA : A.Nodup) (hAB : A ⊆ B) :
    A.card ≤ B.card :=
  Multiset.card_le_card ((Multiset.le_iff_subset hA).mpr hAB)

private theorem pair_labels {A : Multiset X} {x y : X} (hne : x ≠ y)
    (hx : x ∈ A) (hy : y ∈ A) : (x ::ₘ y ::ₘ 0) ≤ A := by
  apply (Multiset.le_iff_subset (by simp [hne] : (x ::ₘ y ::ₘ 0).Nodup)).mpr
  intro a h
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at h
  exact h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

private theorem node_labels (q p : Level) (C D L R : Tree) (S W : Spine X) :
    (S.plug (previous q C D (W.plug (current p L R)))).labels =
      S.labels + (C.labels + D.labels + W.labels + L.labels + R.labels) := by
  simp only [Spine.plug_labels,previous,current,CompactTree.labels,forestLabels,add_zero]
  ac_rfl

private theorem triple_labels {A : Multiset X} {x y z : X} (hn : (x ::ₘ y ::ₘ z ::ₘ 0).Nodup)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : (x ::ₘ y ::ₘ z ::ₘ 0) ≤ A := by
  apply (Multiset.le_iff_subset hn).mpr
  intro a ha
  simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

private theorem same_fork (e : ShortOrderedFour) {V : Tree} (U L R : Tree) (side sw bi bj : Bool)
    (hU : U.labels = (e.arm (side,sw,bi,bj)).old ::ₘ mark e.i bi ::ₘ mark e.j bj ::ₘ 0)
    (hL : L.labels = (e.arm (side,sw,bi,bj)).left ::ₘ oldA ::ₘ 0)
    (hR : R.labels = (e.arm (side,sw,bi,bj)).right ::ₘ oldB ::ₘ 0)
    (he : V = previous e.c.q (if side then twig sideA else U) (if side then U else twig sideB)
      (current e.c.p L R)) : e.same (side,sw,bi,bj) V := by
  refine ⟨U,L,R,hU,hL,hR,he.trans ?_⟩
  cases side <;> rfl

private theorem ordinary_layout (e : ShortOrderedFour) {R : ShortOrderedRoute}
    (hR : R ∈ e.c.panels) (hOrd : ¬e.special R) (f : e.Fork R) (hOld : f.old)
    (hSafe : ∀ t ∈ R.draws, ¬joins e.c.q t ∧ ¬joins e.c.p t) :
    ∃ (C D L B : Tree) (sw bi bj : Bool),
      R.tree = previous e.c.q C D (current e.c.p L B) ∧
      L.labels = (e.arm (false,sw,bi,bj)).left ::ₘ oldA ::ₘ 0 ∧
      B.labels = (e.arm (false,sw,bi,bj)).right ::ₘ oldB ::ₘ 0 ∧
      ((C.labels = mark e.i bi ::ₘ sideA ::ₘ 0 ∧ D.labels = mark e.j bj ::ₘ sideB ::ₘ 0) ∨
       (C.labels = mark e.j bj ::ₘ sideA ::ₘ 0 ∧ D.labels = mark e.i bi ::ₘ sideB ::ₘ 0)) := by
  obtain ⟨S,_,he,C,D,_,rfl,hC,hD,W,_,rfl,L,B,rfl,hL,hB⟩ := route_shape e hR hSafe
  let V := current e.c.p L B
  let Q := previous e.c.q C D (W.plug V)
  have he' : R.tree = (S.concat (beforeCurrent e.c.q C D W)).plug
      (.fork e.c.p (.cons L (.cons B .nil))) := by
    rw [Spine.concat_plug]
    exact he
  have hN := f.frame.levels
  rw [he,plug_slots,Multiset.nodup_add] at hN
  have hs : e.c.q ∉ outerSlots S := fun h => Multiset.disjoint_left.mp hN.2.2 h
    (fork_slot _ (.cons C (.cons D (.cons (W.plug V) .nil))))
  have hNq := hN.2.1
  simp only [previous,CompactTree.windowForks,Set.mem_univ,ite_true,Multiset.nodup_cons,
    CompactForest.windowForks,plug_slots,Multiset.mem_add,not_or] at hNq
  have hw : e.c.q ∉ outerSlots W := hNq.1.2.2.1.1
  obtain ⟨hSp,hF⟩ := focus_unique f.S (S.concat (beforeCurrent e.c.q C D W))
    (f.frame.plug.symm.trans he') (f.frame.plug ▸ f.frame.levels)
  obtain ⟨r,t,hrt,x,y,hx,hy,hxq,hyq⟩ := hOld
  obtain ⟨bi,rfl,hi⟩ := outside_marks hx
  obtain ⟨bj,rfl,hj⟩ := outside_marks hy
  let x : X := mark e.i bi
  let y : X := mark e.j bj
  have hxSide : x ∈ C.labels ∨ x ∈ D.labels := departure_side S W _ 0 C D x hs hw
    (hSp ▸ hx.exterior) (hSp ▸ hxq)
  have hySide : y ∈ C.labels ∨ y ∈ D.labels := departure_side S W _ 0 C D y hs hw
    (hSp ▸ hy.exterior) (hSp ▸ hyq)
  obtain ⟨sw,hLin,hBin⟩ : ∃ sw : Bool,
      (e.arm (false,sw,bi,bj)).left ∈ L.labels ∧ (e.arm (false,sw,bi,bj)).right ∈ B.labels := by
    rcases current_children f.T L B hF hrt with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact ⟨false,hl ▸ hi,hr ▸ hj⟩
    · exact ⟨true,hr ▸ hj,hl ▸ hi⟩
  have hLl := pair_labels (x := (e.arm (false,sw,bi,bj)).left) (y := oldA)
    (by cases sw <;> intro heq <;> cases heq) hLin hL
  have hBl := pair_labels (x := (e.arm (false,sw,bi,bj)).right) (y := oldB)
    (by cases sw <;> intro heq <;> cases heq) hBin hB
  have hCL := Multiset.card_le_card hLl
  have hBL := Multiset.card_le_card hBl
  simp only [Multiset.card_cons,Multiset.card_zero] at hCL hBL
  have hSides : 4 ≤ (C.labels + D.labels).card := by
    have ht : (sideA ::ₘ sideB ::ₘ x ::ₘ y ::ₘ 0).Nodup := by
      simp [x,y,mark,e.neq]
    have h := card_lower ht (B := C.labels + D.labels) ?_
    · exact h
    · intro v hv
      simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Multiset.mem_add.mpr (Or.inl hC)
      · exact Multiset.mem_add.mpr (Or.inr hD)
      · exact Multiset.mem_add.mpr hxSide
      · exact Multiset.mem_add.mpr hySide
  rw [Multiset.card_add] at hSides
  have hCount := label_count e hR
  rw [he,node_labels,Multiset.card_add,Multiset.card_add,Multiset.card_add,
    Multiset.card_add,Multiset.card_add] at hCount
  have hRed := route_reduced e hR
  have hRedS : (S.plug Q).Reduced := he ▸ hRed
  have hRedQ : Q.Reduced := plug_reduced S Q hRedS
  have hS0 : S = .hole := empty_spine hRedS (by omega)
  have hRW : (W.plug V).Reduced := hRedQ.2.2.2.1
  have hW0 : W = .hole := empty_spine hRW (by omega)
  have he0 : R.tree = previous e.c.q C D (current e.c.p L B) := by simpa only [hS0,hW0,Spine.plug] using he
  have hCrd : C.Reduced := hRedQ.2.1
  have hDrd : D.Reduced := hRedQ.2.2.1
  have hExactL := (Multiset.eq_of_le_of_card_le hLl (by
    simp only [Multiset.card_cons,Multiset.card_zero]; omega)).symm
  have hExactB := (Multiset.eq_of_le_of_card_le hBl (by
    simp only [Multiset.card_cons,Multiset.card_zero]; omega)).symm
  have hTot : C.labels.card + D.labels.card = 4 := by omega
  have same_side (side : Bool) {U E : Tree}
      (hU : (e.arm (side,sw,bi,bj)).old ∈ U.labels)
      (hE : (if side then sideA else sideB) ∈ E.labels)
      (hEr : E.Reduced) (hxU : x ∈ U.labels) (hyU : y ∈ U.labels)
      (hT : U.labels.card + E.labels.card = 4) :
      U.labels = (e.arm (side,sw,bi,bj)).old ::ₘ x ::ₘ y ::ₘ 0 ∧
      E = twig (if side then sideA else sideB) := by
    have h₁ := triple_labels (by cases side <;> simp [x,y,mark,e.neq]) hU hxU hyU
    have h₂ := Multiset.singleton_le.mpr hE
    have hca := Multiset.card_le_card h₁
    have hcb := Multiset.card_le_card h₂
    simp only [Multiset.card_cons,Multiset.card_zero,Multiset.card_singleton] at hca hcb
    refine ⟨(Multiset.eq_of_le_of_card_le h₁ (by
      simp only [Multiset.card_cons,Multiset.card_zero]; omega)).symm,?_⟩
    exact reduced_singleton hEr _ (Multiset.eq_of_le_of_card_le h₂ (by
      rw [Multiset.card_singleton]; omega)).symm
  have distinct_side {x₁ x₂ : X} (hx₁ : x₁ ∈ C.labels) (hx₂ : x₂ ∈ D.labels)
      (hn₁ : x₁ ≠ sideA) (hn₂ : x₂ ≠ sideB) :
      C.labels = x₁ ::ₘ sideA ::ₘ 0 ∧ D.labels = x₂ ::ₘ sideB ::ₘ 0 := by
    have h₁ := pair_labels hn₁ hx₁ hC
    have h₂ := pair_labels hn₂ hx₂ hD
    have hca := Multiset.card_le_card h₁
    have hcb := Multiset.card_le_card h₂
    simp only [Multiset.card_cons,Multiset.card_zero] at hca hcb
    exact ⟨(Multiset.eq_of_le_of_card_le h₁ (by simp only [Multiset.card_cons,Multiset.card_zero]; omega)).symm,
      (Multiset.eq_of_le_of_card_le h₂ (by simp only [Multiset.card_cons,Multiset.card_zero]; omega)).symm⟩
  refine ⟨C,D,L,B,sw,bi,bj,he0,hExactL,hExactB,?_⟩
  rcases hxSide with hl | hr <;> rcases hySide with hl' | hr'
  · obtain ⟨hu,hd⟩ := same_side false hC hD hDrd hl hl' hTot
    exact (hOrd ⟨_,same_fork e C L B false sw bi bj hu hExactL hExactB (by rw [he0,hd]; rfl)⟩).elim
  · exact Or.inl (distinct_side hl hr' (by intro h; cases h) (by intro h; cases h))
  · exact Or.inr (distinct_side hl' hr (by intro h; cases h) (by intro h; cases h))
  · obtain ⟨hu,hc⟩ := same_side true hD hC hCrd hr hr' (by omega)
    exact (hOrd ⟨_,same_fork e D L B true sw bi bj hu hExactL hExactB (by rw [he0,hc]; rfl)⟩).elim

private theorem layout_splits (e : ShortOrderedFour) (C D L B : Tree) (sw bi bj : Bool)
    (hL : L.labels = (e.arm (false,sw,bi,bj)).left ::ₘ oldA ::ₘ 0)
    (hB : B.labels = (e.arm (false,sw,bi,bj)).right ::ₘ oldB ::ₘ 0)
    (hSides :
      (C.labels = mark e.i bi ::ₘ sideA ::ₘ 0 ∧ D.labels = mark e.j bj ::ₘ sideB ::ₘ 0) ∨
      (C.labels = mark e.j bj ::ₘ sideA ::ₘ 0 ∧ D.labels = mark e.i bi ::ₘ sideB ::ₘ 0)) :
    let V := previous e.c.q C D (current e.c.p L B)
    V.sharedLevel oldA oldB = e.c.p ∧
      V.sharedLevel (markLeft e.i) (markRight e.i) = e.c.q ∧
      V.sharedLevel (markLeft e.j) (markRight e.j) = e.c.q := by
  cases sw <;> cases bi <;> cases bj <;> rcases hSides with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;>
    simp [previous,current,sharedLevel,sharedLevelForest,CompactTree.labels,forestLabels,
      hL,hB,hc,hd,Twig.Arm.left,Twig.Arm.right,mark,e.neq,e.neq.symm]

private theorem side_selected (e : ShortOrderedFour) (V : Tree) (side : Bool) (i : ℕ) (b : Bool)
    (hi : i = e.i ∨ i = e.j) (hV : V.labels = mark i b ::ₘ Sum.inl (some 0,side) ::ₘ 0) :
    let keep : X → Bool := fun z =>
      (keepPair oldA oldB z || keepPair (markLeft e.i) (markRight e.i) z) ||
        keepPair (markLeft e.j) (markRight e.j) z
    (V.labels.filter (fun z => keep z = true)).card = 1 := by
  rcases hi with rfl | rfl <;> cases b <;> simp [hV,keepPair,mark]

private theorem scalar_price {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) (hOrd : ¬e.special R)
    (f : e.Fork R) (hf : f.old) (hSafe : ∀ t ∈ R.draws, ¬joins e.c.q t ∧ ¬joins e.c.p t)
    (q p : Level) (hq : 0 < q) (hp : q < p) (σ : Times) (hLegal : e.c.legal R q p σ)
    (hSize : (varianceMap d.D p : ℝ) ≤ s.K.far * d.x.v) :
    |scalarFactor d.Q d.D.profile.val (pair (none,false) (none,true)) (Finset.range 2)
      (R.tree.retimeClocks (e.c.set q p σ))| ≤ 6 * (d.Q.scalarRate * (s.K.far * d.x.v)) := by
  obtain ⟨C,D,L,B,sw,bi,bj,he,hL,hB,hSides⟩ := ordinary_layout e hR hOrd f hf hSafe
  let τ := e.c.set q p σ
  let V := R.tree.retimeClocks τ
  let U := V.retimeClocks d.Q.levelClock
  let qc := d.Q.levelClock q
  let children : Fin 3 → Tree :=
    ![(C.retimeClocks τ).retimeClocks d.Q.levelClock,
      (D.retimeClocks τ).retimeClocks d.Q.levelClock,
      ((current e.c.p L B).retimeClocks τ).retimeClocks d.Q.levelClock]
  obtain ⟨_,hTop,hq',hp'⟩ := set_values e.c q p σ
  change τ e.c.q = q at hq'
  change τ e.c.p = p at hp'
  have hφ : d.Q.levelClock = varianceMap d.D := CompactRow.ofTrial_levelClock d.D d.f.hm d.f.ht d.f.hc
  have hφ₁ : d.Q.levelClock 1 = 1 := by
    rw [hφ]
    exact (CompactRow.trialVarianceClock_properties d.D d.f.hc).2.2.2
  have hP : (d.Q.levelClock (τ e.c.p) : ℝ) ≤ s.K.far * d.x.v := by rw [hp',hφ]; exact hSize
  have hQ : (qc : ℝ) ≤ s.K.far * d.x.v := by
    change (d.Q.levelClock q : ℝ) ≤ _
    rw [← hq']
    exact (show (d.Q.levelClock (τ e.c.q) : ℝ) ≤ d.Q.levelClock (τ e.c.p) from
      d.Q.levelClock_mono (by rw [hq',hp']; exact hp.le)).trans hP
  have hOrdV : V.orderedForks := (retime_strict e hR q p hq hp σ hLegal).2
  have hOrdU : U.orderedForks := V.ordered_retime
    (hφ.symm ▸ (CompactRow.trialVarianceClock_properties d.D d.f.hc).2.1) hOrdV
  have hNames : V.labels = (active {e.i,e.j}).val := by
    rw [CompactTree.retime_labels,← e.pool]
    exact e.c.panel.route_labels hR
  have hShape : U = indexedFork qc children := by
    change (R.tree.retimeClocks τ).retimeClocks d.Q.levelClock = _
    rw [he]
    change CompactTree.fork (d.Q.levelClock (τ e.c.q))
      (indexedForest children) = indexedFork qc children
    rw [hq']
    rfl
  have hSplits := layout_splits e C D L B sw bi bj hL hB hSides
  rw [← he] at hSplits
  have hPair (x y : X) {t : Level} (ht : t < 1) (hs : R.tree.sharedLevel x y = t)
      (hv : (d.Q.levelClock (τ t) : ℝ) ≤ s.K.far * d.x.v) :
      ¬U.shareLeaf x y ∧ (U.sharedLevel x y : ℝ) ≤ s.K.far * d.x.v := by
    dsimp only [U,V]
    rw [CompactTree.retime_shareLeaf,CompactTree.retime_shareLeaf,CompactTree.retime_sharedLevel _ hφ₁,
      CompactTree.retime_sharedLevel _ hTop,hs]
    exact ⟨fun h => ht.ne (hs.symm.trans (R.tree.sharedLevel_eq_one_of_share x y f.frame.names h)),hv⟩
  have hqB : (d.Q.levelClock (τ e.c.q) : ℝ) ≤ s.K.far * d.x.v := by rw [hq']; exact hQ
  rw [e.pool]
  refine scalarFactor_distinct_prescribed_price d.Q _ (none,false) (none,true) (by decide)
    e.i e.j e.neq V (forward 0 V (Deletion.from_strict hOrdV)) hNames hOrdU
    .hole trivial qc qc.property.1 children hShape (r := 0) (s := 1) (by decide) hQ
    (hPair oldA oldB e.c.ht hSplits.1 hP)
    (hPair _ _ (e.c.hp.trans e.c.ht) hSplits.2.1 hqB)
    (hPair _ _ (e.c.hp.trans e.c.ht) hSplits.2.2 hqB) ?_ ?_
  · have hLabel : (children 0).labels = C.labels := by
      change ((C.retimeClocks τ).retimeClocks d.Q.levelClock).labels = _
      rw [CompactTree.retime_labels,CompactTree.retime_labels]
    rcases hSides with ⟨hc,_⟩ | ⟨hc,_⟩
    · exact side_selected e _ false e.i bi (Or.inl rfl) (hLabel.trans hc)
    · exact side_selected e _ false e.j bj (Or.inr rfl) (hLabel.trans hc)
  · have hLabel : (children 1).labels = D.labels := by
      change ((D.retimeClocks τ).retimeClocks d.Q.levelClock).labels = _
      rw [CompactTree.retime_labels,CompactTree.retime_labels]
    rcases hSides with ⟨_,hd⟩ | ⟨_,hd⟩
    · exact side_selected e _ true e.j bj (Or.inr rfl) (hLabel.trans hd)
    · exact side_selected e _ true e.i bi (Or.inl rfl) (hLabel.trans hd)

private def priceConstant (s : ShortScope) : ℝ :=
  (16 : ℝ) ^ 4 * (30 * cumulantBound (Finset.range 2) + 12 * s.β ^ 2 * s.K.far)

private theorem pointwise_price {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) {R : ShortOrderedRoute} (hOrd : e.ordinary R) (f : e.Fork R) (hf : f.old)
    (q p : Level) (hq : 0 < q) (hp : q < p)
    (hCDFq : cdf d.D q ≤ 2 * d.x.v) (hCDFp : cdf d.D p ≤ 2 * d.x.v)
    (hSize : (varianceMap d.D p : ℝ) ≤ s.K.far * d.x.v)
    (σ : Times) (hLegal : e.c.legal R q p σ) :
    |d.coeff e.c R q p σ| ≤ priceConstant s * d.x.v := by
  let τ := e.c.set q p σ
  let V := R.tree.retimeClocks τ
  let F := scalarFactor d.Q d.D.profile.val (pair (none,false) (none,true)) (Finset.range 2) V
  have hv : 0 ≤ d.x.v := mul_nonneg (by positivity) d.D.floorRange.1.le
  have hfar : 0 ≤ s.K.far := s.K.positive.2.2.1.le
  obtain ⟨hLen,hDraw⟩ := draw_bounds d e hOrd.1 τ
  have hD j hj := (hDraw j hj).2
  change |R.factor d.weights τ * F| ≤ _
  rw [abs_mul,Route.factor_eq,ite_eq_left (show R.allowed τ from hLegal)]
  by_cases hJoin : ∃ j ∈ R.draws, joins e.c.q j ∨ joins e.c.p j
  · obtain ⟨j,hj,hJ⟩ := hJoin
    have hSmall : |j.coeff d.weights τ| ≤ 30 * d.x.v := by
      cases j with
      | stay | birth => exact hJ.elim False.elim False.elim
      | join a m =>
        obtain ⟨_,_,hQ,hP⟩ := set_values e.c q p σ
        change τ e.c.q = q at hQ
        change τ e.c.p = p at hP
        have hCDF : cdf d.D (τ a) ≤ 2 * d.x.v := by
          rcases hJ with h | h
          · change a = e.c.q at h
            rw [h,hQ]; exact hCDFq
          · change a = e.c.p at h
            rw [h,hP]; exact hCDFp
        have hm : (m : ℝ) ≤ 14 := by exact_mod_cast (hDraw _ hj).1
        refine (join_bound d.D τ a m).trans ?_
        calc
          (1 + (m : ℝ)) * cdf d.D (τ a) ≤ 15 * (2 * d.x.v) :=
            mul_le_mul (by linarith) hCDF (Paper.parisiCDF_nonneg _ _) (by norm_num)
          _ = 30 * d.x.v := by ring
    have hM := draws_with_small hD hj hSmall
    rw [hLen] at hM
    have hF : |F| ≤ cumulantBound (Finset.range 2) :=
      abs_scalarFactor _ _ _ (fun w => (pair_abs (none,false) (none,true) w).le) _ _
    refine (mul_le_mul hM hF (abs_nonneg _) (by positivity)).trans ?_
    unfold priceConstant
    have hExtra : 0 ≤ (16 : ℝ)^4 * (12 * s.β^2 * s.K.far) * d.x.v := by positivity
    linarith only [hExtra]
  · have hSafe : ∀ j ∈ R.draws, ¬joins e.c.q j ∧ ¬joins e.c.p j :=
      fun j hj => ⟨fun h => hJoin ⟨j,hj,Or.inl h⟩,fun h => hJoin ⟨j,hj,Or.inr h⟩⟩
    have hM := draws_bound hD (w := d.weights) (σ := τ)
    rw [hLen] at hM
    have hF : |F| ≤ 6 * (d.Q.scalarRate * (s.K.far * d.x.v)) :=
      scalar_price d e hOrd.1 hOrd.2.2 f hf hSafe q p hq hp σ hLegal hSize
    have hF' : |F| ≤ 12 * s.β ^ 2 * s.K.far * d.x.v := calc
      _ ≤ 6 * (d.Q.scalarRate * (s.K.far * d.x.v)) := hF
      _ ≤ 6 * ((2 * s.β ^ 2) * (s.K.far * d.x.v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (row_rate d) (mul_nonneg hfar hv)) (by norm_num)
      _ = 12 * s.β ^ 2 * s.K.far * d.x.v := by ring
    refine (mul_le_mul hM hF' (abs_nonneg _) (by positivity)).trans ?_
    unfold priceConstant
    have hExtra : 0 ≤ (16 : ℝ)^4 * (30 * cumulantBound (Finset.range 2)) * d.x.v := by positivity
    linarith only [hExtra]

public theorem ShortOrderedOldCoeff : SKSharp.ShortOrderedOldCoeffStatement := by
  intro s
  obtain ⟨k₀,hk₀⟩ := exists_nat_ge (priceConstant s)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  apply Eventually.of_forall
  intro n d _ _ e R hOrd f hf
  filter_upwards [endpoint_bounds d] with z hz
  obtain ⟨hp,hq,hCDFq,hCDFp,hφ⟩ := hz
  intro σ hLegal
  have hv : 0 ≤ d.x.v := mul_nonneg (by positivity) d.D.floorRange.1.le
  have hk' : priceConstant s ≤ (k : ℝ) := hk₀.trans (by exact_mod_cast hk)
  exact (pointwise_price d e hOrd f hf z.2 z.1 hq hp hCDFq hCDFp hφ σ hLegal).trans
    (mul_le_mul_of_nonneg_right hk' hv)

end
end SKSharp.Short.Proofs
