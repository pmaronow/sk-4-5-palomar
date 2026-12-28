module
public import SX.Long.Statements.ExteriorMotion

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.MarkedNames
open SKSharp.Heat.Cubic SKSharp.Cavity SKSharp.UpperFlank SKSharp.LongTwig
open SKSharp.Long SKSharp.Long.Exterior SKSharp.Heat.CompactTree SKSharp.Thermal SKSharp.Scalar

private theorem base_eq (f : Panel) :
    f.base = .fork f.old (.cons (twig (.inl (side false))) (.cons (twig (.inl (side true)))
      (.cons (.fork f.pivot (.cons (twig (.inl a)) (.cons (twig (.inl b)) .nil))) .nil))) := rfl

private theorem base_forks (f : Panel) : f.base.forkNodes = {f.old, f.pivot} := by
  rw [base_eq]; simp [forkNodes, forestForkNodes, twig]

private theorem slots_length (f : Panel) : f.slots.length = 4 := by
  have h := congrArg List.length f.comb.tags_eq
  rw [List.length_map] at h
  rw [h, f.order]
  simp [marks]

private theorem base_size (f : Panel) : f.base.size = 6 := by
  rw [base_eq]; rfl

private noncomputable abbrev WW (d : Row) : CompactWeights := CompactWeights.ofFree d.D.s (freeMeasure d.D)

private theorem weights (d : Row) (q : ClockLevel) :
    0 ≤ (WW d).left q ∧ (WW d).left q ≤ (WW d).right q ∧ (WW d).right q = cdf d.D q ∧
      cdf d.D q ≤ 1 := by
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  have hs : d.D.s ∈ Icc (0:ℝ) 1 := ⟨d.D.floorRange.1.le, d.D.floorRange.2.trans (by norm_num)⟩
  have hR : (WW d).right q = cdf d.D q :=
    (SKSharp.Scalar.nativeScalarWeights_right_eq_ofFree d.D.profile.val d.D.s hs
      d.D.profile.property q).symm
  refine ⟨?_, ?_, hR, Paper.parisiCDF_le_one _ _⟩
  · change 0 ≤ d.D.s + (freeMeasure d.D).real (Iio q)
    have := d.D.floorRange.1
    positivity
  · change d.D.s + (freeMeasure d.D).real (Iio q) ≤ d.D.s + (freeMeasure d.D).real (Iic q)
    have := measureReal_mono (μ := freeMeasure d.D) (Iio_subset_Iic_self (a := q))
    linarith

private theorem coeff_le (d : Row) (σ : Times) (dr : Draw) (hdeg : dr.degree ≤ 14) :
    |dr.coeff (WW d) σ| ≤ 15 := by
  cases dr with
  | stay => simp [Draw.coeff]
  | birth => simp [Draw.coeff]
  | join p k =>
    obtain ⟨h0, h1, h2, h3⟩ := weights d (σ p)
    have hk : (k:ℝ) ≤ 14 := by exact_mod_cast hdeg
    change |(WW d).left (σ p) - (k:ℝ) * (WW d).right (σ p)| ≤ 15
    rw [abs_le]
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    constructor <;> nlinarith

private theorem join_le (d : Row) (σ : Times) (p : ClockLevel) (k : ℕ) (hdeg : k ≤ 14) :
    |(Draw.join p k).coeff (WW d) σ| ≤ 15 * cdf d.D (σ p) := by
  obtain ⟨h0, h1, h2, h3⟩ := weights d (σ p)
  have hk : (k:ℝ) ≤ 14 := by exact_mod_cast hdeg
  change |(WW d).left (σ p) - (k:ℝ) * (WW d).right (σ p)| ≤ _
  rw [abs_le, ← h2]
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  constructor <;> nlinarith

private theorem prod_le (L : List Draw) (g : Draw → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hall : ∀ x ∈ L, |g x| ≤ C) : |(L.map g).prod| ≤ C ^ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hall x List.mem_cons_self) (ih fun y hy => hall y (List.mem_cons_of_mem _ hy))
      (abs_nonneg _) hC

private theorem prod_le_one (L : List Draw) (g : Draw → ℝ) (C e : ℝ) (hC : 1 ≤ C) (he : 0 ≤ e)
    (hall : ∀ x ∈ L, |g x| ≤ C) (hone : ∃ x ∈ L, |g x| ≤ e) :
    |(L.map g).prod| ≤ e * C ^ L.length := by
  induction L with
  | nil => simp at hone
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    have hall' : ∀ y ∈ L, |g y| ≤ C := fun y hy => hall y (List.mem_cons_of_mem _ hy)
    have hP := prod_le L g C (by linarith) hall'
    obtain ⟨y, hy, hye⟩ := hone
    rcases List.mem_cons.mp hy with rfl | hy'
    · calc |g y| * |(L.map g).prod| ≤ e * C ^ L.length :=
            mul_le_mul hye hP (abs_nonneg _) he
        _ ≤ e * (C * C ^ L.length) := by
            apply mul_le_mul_of_nonneg_left _ he
            have : 0 ≤ C ^ L.length := pow_nonneg (by linarith) _
            nlinarith
    · have := ih hall' ⟨y, hy', hye⟩
      calc |g x| * |(L.map g).prod| ≤ C * (e * C ^ L.length) :=
            mul_le_mul (hall x List.mem_cons_self) this (abs_nonneg _) (by linarith)
        _ = e * (C * C ^ L.length) := by ring

private theorem old_ne_pivot (f : Panel) : f.old ≠ f.pivot := by
  have h := f.comb.unique
  simp at h
  exact fun e => h (e.symm)

private theorem old_mem (f : Panel) : f.old ∈ f.base.forkNodes := by
  rw [base_forks]; simp

private theorem pivot_mem (f : Panel) : f.pivot ∈ f.base.forkNodes := by
  rw [base_forks]; simp

private theorem old_ne_one (f : Panel) : f.old ≠ 1 :=
  fun e => f.comb.top (e ▸ old_mem f)

private theorem pivot_ne_one (f : Panel) : f.pivot ≠ 1 :=
  fun e => f.comb.top (e ▸ pivot_mem f)

private theorem tau_facts (w : Job) (z : LongList) (σ : Times) :
    let τ := Function.update (w.start z σ) w.f.pivot z.1
    τ w.f.old = z.2 ∧ τ w.f.pivot = z.1 ∧ τ 1 = 1 := by
  intro τ
  have hne := old_ne_pivot w.f
  refine ⟨?_, Function.update_self .., ?_⟩
  · change Function.update (w.start z σ) w.f.pivot z.1 w.f.old = z.2
    rw [Function.update_of_ne hne]
    unfold Job.start rootPanelAt
    rw [panelAt_of_mem _ _ _ (old_mem w.f)]
    simp [Panel.clocks, Function.update_of_ne hne, bottom]
  · change Function.update (w.start z σ) w.f.pivot z.1 1 = 1
    rw [Function.update_of_ne (Ne.symm (pivot_ne_one w.f))]
    exact panelAt_at_top _ _ _ w.f.comb.top

private theorem near_facts (d : Row) (q : Level) (h : q ∈ hardNear d.D d.i d.K.far) :
    cdf d.D q ≤ 2 * d.v ∧ (varianceMap d.D q : ℝ) ≤ d.K.far * d.v := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨?_, h4⟩
  change cdf d.D q ≤ 2 * bandValue d.D.s d.i
  rcases h3 with h3 | ⟨h3, h3'⟩
  · exact h3.le
  · rw [h3']; exact h3.le

private theorem scalar_le (d : Row) (f : Panel) (V : CompactTree X) :
    |scalarFactor d.Q d.D.profile.val (pair a b) {f.i, f.j} V| ≤ 512 := by
  have h := abs_scalarFactor d.Q d.D.profile.val (pair a b) (fun w => by
    unfold pair
    rw [abs_mul]
    cases w a <;> cases w b <;> norm_num [Paper.spinSign]) {f.i, f.j} V
  have hc : ({f.i, f.j} : Finset ℕ).card = 2 := Finset.card_pair f.ne
  unfold cumulantBound at h
  rw [hc] at h
  norm_num at h
  exact h

private theorem route_mem (w : Job) : w.r ∈ routes 0 w.f.slots w.f.base :=
  (List.mem_filter.mp w.mem).1

private theorem draws_facts (w : Job) :
    w.r.draws.length = 4 ∧ ∀ dr ∈ w.r.draws, dr.degree ≤ 14 := by
  obtain ⟨_, hlen, hdeg⟩ := route_size (route_mem w)
  rw [base_size, slots_length] at hdeg
  rw [slots_length] at hlen
  exact ⟨hlen, hdeg⟩

private theorem caseA (d : Row) (t : ℝ) (hd : Data d t) (w : Job) (z : LongList) (hz : Good d z)
    (σ : Times) (p : ClockLevel) (hp : p = w.f.old ∨ p = w.f.pivot) (k : ℕ)
    (hj : Draw.join p k ∈ w.r.draws) :
    |Exterior.coefficient d w.f w.r (Function.update (w.start z σ) w.f.pivot z.1)| ≤
      t^2 * d.v := by
  set τ := Function.update (w.start z σ) w.f.pivot z.1 with hτ
  obtain ⟨ho, hpv, _⟩ : τ w.f.old = z.2 ∧ τ w.f.pivot = z.1 ∧ τ 1 = 1 := tau_facts w z σ
  obtain ⟨hlen, hdeg⟩ := draws_facts w
  have hv : 0 < d.v := hd.scale.pos.2.1
  have ht : (10:ℝ)^12 ≤ t := hd.scale.large
  have hcdf : cdf d.D (τ p) ≤ 2 * d.v := by
    rcases hp with rfl | rfl
    · rw [ho]; exact (near_facts d _ hz.2.2.1).1
    · rw [hpv]; exact (near_facts d _ hz.2.1).1
  have hm : |(w.r.draws.map (Draw.coeff (WW d) τ)).prod| ≤ (15 * (2 * d.v)) * 15 ^ 4 := by
    rw [← hlen]
    refine prod_le_one _ _ 15 _ (by norm_num) (by positivity)
      (fun x hx => coeff_le d τ x (hdeg x hx)) ⟨_, hj, ?_⟩
    have hk : k ≤ 14 := hdeg _ hj
    exact (join_le d τ p k hk).trans (by linarith)
  have hs := scalar_le d w.f (w.r.tree.retimeClocks τ)
  unfold Exterior.coefficient panelCoefficient Route.multiplier
  rw [abs_mul]
  calc _ ≤ ((15 * (2 * d.v)) * 15 ^ 4) * 512 :=
        mul_le_mul hm hs (abs_nonneg _) (by positivity)
    _ ≤ (10:ℝ)^24 * d.v := by nlinarith
    _ ≤ t^2 * d.v := by
      apply mul_le_mul_of_nonneg_right _ hv.le
      have : (10:ℝ)^24 = (10^12)^2 := by norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) ht 2

section Invariant
variable {Y : Type}

private def AllHave (N : Y → Prop) : CompactForest Y → Prop
  | .nil => True
  | .cons t ts => (∃ z ∈ t.labels, N z) ∧ AllHave N ts

mutual
  private def KH (p : ClockLevel) (N : Y → Prop) : CompactTree Y → Prop
    | .leaf _ => True
    | .fork q cs => (q = p → AllHave N cs) ∧ KHF p N cs
  private def KHF (p : ClockLevel) (N : Y → Prop) : CompactForest Y → Prop
    | .nil => True
    | .cons t ts => KH p N t ∧ KHF p N ts
end

private theorem allHave_step (N : Y → Prop) (x : Y) (u a : ClockLevel) (cs : CompactForest Y)
    {s : Step (CompactForest Y)} (hs : s ∈ forestSteps x u a cs) (h : AllHave N cs) :
    AllHave N s.result := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) generalizing s with
  | leaf => trivial
  | fork => trivial
  | nil => simp [forestSteps] at hs
  | cons T cs _ ih =>
    simp only [forestSteps, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨z, hz, hN⟩ := h.1
      refine ⟨⟨z, ?_, hN⟩, h.2⟩
      rw [step_names x u a T he]
      exact Multiset.mem_cons_of_mem hz
    · exact ⟨h.1, ih he h.2⟩

mutual
  private theorem kh_step (p : ClockLevel) (N : Y → Prop) (x : Y) (u a : ClockLevel)
      (T : CompactTree Y) {s : Step (CompactTree Y)} (hs : s ∈ steps x u a T) (hu : u ≠ p)
      (hj : ∀ k, s.draw ≠ .join p k) (hT : KH p N T) : KH p N s.result := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨fun e => (hu e).elim, trivial, trivial, trivial⟩
    | fork q cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨e, he, rfl⟩ | rfl | rfl
      · exact ⟨fun eq => allHave_step N x u q cs he (hT.1 eq),
          khf_step p N x u q cs he hu hj hT.2⟩
      · refine ⟨fun eq => (hj cs.length (by rw [eq])).elim, trivial, hT.2⟩
      · exact ⟨fun e => (hu e).elim, hT, trivial, trivial⟩
  termination_by structural T

  private theorem khf_step (p : ClockLevel) (N : Y → Prop) (x : Y) (u a : ClockLevel)
      (cs : CompactForest Y) {s : Step (CompactForest Y)} (hs : s ∈ forestSteps x u a cs)
      (hu : u ≠ p) (hj : ∀ k, s.draw ≠ .join p k) (h : KHF p N cs) : KHF p N s.result := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨kh_step p N x u a T he hu hj h.1, h.2⟩
      · exact ⟨h.1, khf_step p N x u a cs he hu hj h.2⟩
  termination_by structural cs
end

private theorem kh_route (p : ClockLevel) (N : Y → Prop) {a : ClockLevel}
    {l : List (Y × ClockLevel)} {T : CompactTree Y} {R : Route Y} (hR : R ∈ routes a l T)
    (hl : ∀ z ∈ l, z.2 ≠ p) (hj : ∀ dr ∈ R.draws, ∀ k, dr ≠ .join p k) (hT : KH p N T) :
    KH p N R.tree := by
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
    have hu : u ≠ p := hl _ List.mem_cons_self
    have hj0 : ∀ k, s.draw ≠ .join p k := hj _ List.mem_cons_self
    exact ih (R := r) hr (fun j hj' => hl j (List.mem_cons_of_mem _ hj'))
      (fun dr hd => hj dr (List.mem_cons_of_mem _ hd)) (kh_step p N x u a T hs hu hj0 hT)

private theorem khf_append (p : ClockLevel) (N : Y → Prop) (L R : CompactForest Y) :
    KHF p N (L.append R) ↔ KHF p N L ∧ KHF p N R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => simp [CompactForest.append, KHF]
  | cons T cs _ ih => simp only [CompactForest.append, KHF, ih, and_assoc]

private theorem kh_plug (p : ClockLevel) (N : Y → Prop) (S : Spine Y) (V : CompactTree Y)
    (h : KH p N (S.plug V)) : KH p N V := by
  induction S with
  | hole => exact h
  | fork q L S R ih => exact ih ((khf_append p N _ _).mp h.2).2.1

private theorem allHave_indexed (N : Y → Prop) {n : ℕ} (T : Fin n → CompactTree Y)
    (h : AllHave N (indexedForest T)) (i : Fin n) : ∃ z ∈ (T i).labels, N z := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact ih (fun j => T j.succ) h.2 j

private theorem allHave_trees (N : Y → Prop) (cs : CompactForest Y) (h : AllHave N cs)
    (t : CompactTree Y) (ht : t ∈ cs.trees) : ∃ z ∈ t.labels, N z := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => simp [CompactForest.trees] at ht
  | cons T cs _ ih =>
    simp only [CompactForest.trees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact ih h.2 ht

private theorem fork_labels_split (z : ClockLevel) (L R : CompactForest Y) (M : CompactTree Y) :
    (CompactTree.fork z (L.append (.cons M R))).labels =
      forestLabels L + (M.labels + forestLabels R) := by
  simp only [labels, Spine.append_labels, forestLabels]

private theorem level_departure (S : Spine Y) (V : CompactTree Y)
    (hN : (S.plug V).labels.Nodup) {h x : Y} (hh : h ∈ V.labels) (hx : x ∈ S.labels)
    (c : ClockLevel) : (S.plug V).sharedLevel h x = exteriorDeparture c S x := by
  induction S generalizing c with
  | hole => simp [Spine.labels] at hx
  | fork z L S R ih =>
    have hN' := hN
    simp only [Spine.plug] at hN' ⊢
    rw [fork_labels_split] at hN'
    obtain ⟨_, hNM, hd1⟩ := Multiset.nodup_add.mp hN'
    obtain ⟨hNM', _, hd2⟩ := Multiset.nodup_add.mp hNM
    have hhM : h ∈ (S.plug V).labels := Spine.mem_plug S V hh
    have hNf : (forestLabels (L.append (.cons (S.plug V) R))).Nodup := by
      rw [Spine.append_labels]; exact hN'
    rw [exteriorDeparture]
    by_cases hxs : x ∈ forestLabels L ∨ x ∈ forestLabels R
    · simp only [hxs, ↓reduceIte]
      change sharedLevelForest h x z _ = z
      apply CompactForest.noSameChild_level
      intro T hT ⟨h1, h2⟩
      rw [Spine.forestTrees_append] at hT
      simp only [List.mem_append, CompactForest.trees, List.mem_cons] at hT
      rcases hT with hT | rfl | hT
      · exact Multiset.disjoint_left.mp hd1
          ((CompactForest.label_mem_trees L h).mpr ⟨T, hT, h1⟩) (Multiset.mem_add.mpr (.inl hhM))
      · rcases hxs with hxs | hxs
        · exact Multiset.disjoint_left.mp hd1 hxs (Multiset.mem_add.mpr (.inl h2))
        · exact Multiset.disjoint_left.mp hd2 h2 hxs
      · exact Multiset.disjoint_left.mp hd2 hhM
          ((CompactForest.label_mem_trees R h).mpr ⟨T, hT, h1⟩)
    · simp only [hxs, ↓reduceIte]
      have hxS : x ∈ S.labels := by
        simp only [Spine.labels, Multiset.mem_add] at hx
        tauto
      have hMem : S.plug V ∈ (L.append (.cons (S.plug V) R)).trees := by
        rw [Spine.forestTrees_append]
        exact List.mem_append.mpr (.inr List.mem_cons_self)
      have hxM : x ∈ (S.plug V).labels := by
        rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl hxS)
      change sharedLevelForest h x z _ = _
      rw [CompactForest.sameChild_level hNf z hMem hhM hxM]
      exact ih hNM' hxS z

private theorem departure_split (S : Spine Y) (c : ClockLevel) (x : Y) (hx : x ∈ S.labels) :
    ∃ (S1 : Spine Y) (L : CompactForest Y) (S2 : Spine Y) (R : CompactForest Y),
      (∀ V, S.plug V =
        S1.plug (.fork (exteriorDeparture c S x) (L.append (.cons (S2.plug V) R)))) ∧
      (x ∈ forestLabels L ∨ x ∈ forestLabels R) := by
  induction S generalizing c with
  | hole => simp [Spine.labels] at hx
  | fork z l S r ih =>
    by_cases h : x ∈ forestLabels l ∨ x ∈ forestLabels r
    · refine ⟨.hole, l, S, r, fun V => ?_, h⟩
      simp only [exteriorDeparture, h, ↓reduceIte]
      rfl
    · have hxS : x ∈ S.labels := by
        simp only [Spine.labels, Multiset.mem_add] at hx
        tauto
      obtain ⟨S1, L, S2, R, hV, hLR⟩ := ih z hxS
      refine ⟨.fork z l S1 r, L, S2, R, fun V => ?_, hLR⟩
      simp only [exteriorDeparture, h, ↓reduceIte]
      change CompactTree.fork z (l.append (.cons (S.plug V) r)) = _
      rw [hV V]
      rfl

private theorem idx_unique {n : ℕ} (T : Fin n → CompactTree Y)
    (hN : (forestLabels (indexedForest T)).Nodup) {x : Y} {i j : Fin n}
    (hi : x ∈ (T i).labels) (hj : x ∈ (T j).labels) : i = j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change ((T 0).labels + forestLabels (indexedForest fun k : Fin n => T k.succ)).Nodup at hN
    obtain ⟨_, hN2, hd⟩ := Multiset.nodup_add.mp hN
    have hmem (k : Fin n) (hk : x ∈ (T k.succ).labels) :
        x ∈ forestLabels (indexedForest fun k : Fin n => T k.succ) :=
      (mem_indexedForest_labels _ x).mpr ⟨k, hk⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (Multiset.disjoint_left.mp hd hi (hmem j hj)).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Multiset.disjoint_left.mp hd hj (hmem i hi)).elim
      | succ j => rw [ih (fun k => T k.succ) hN2 hi hj]

private theorem level_same_idx (q : ClockLevel) {n : ℕ} (T : Fin n → CompactTree Y)
    (hN : (forestLabels (indexedForest T)).Nodup) {x y : Y} {i : Fin n}
    (hx : x ∈ (T i).labels) (hy : y ∈ (T i).labels) :
    (indexedFork q T).sharedLevel x y = (T i).sharedLevel x y :=
  sharedLevel_indexedFork_of_same q x y T i ⟨hx, hy⟩
    (fun _ hj hxy => hj (idx_unique T hN hxy.1 hx))

private theorem level_diff_idx (q : ClockLevel) {n : ℕ} (T : Fin n → CompactTree Y)
    (hN : (forestLabels (indexedForest T)).Nodup) {x y : Y} {i j : Fin n} (hij : i ≠ j)
    (hx : x ∈ (T i).labels) (hy : y ∈ (T j).labels) :
    (indexedFork q T).sharedLevel x y = q :=
  sharedLevel_forest_separate x y q _ (separatedAtFork_indexed x y T
    (fun _ hk => hij ((idx_unique T hN hx hk.1).trans (idx_unique T hN hk.2 hy))))

private theorem forks_of_tree (cs : CompactForest Y) (t : CompactTree Y) (ht : t ∈ cs.trees) :
    t.forkNodes ⊆ forestForkNodes cs := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf | fork => trivial
  | nil => simp [CompactForest.trees] at ht
  | cons T cs _ ih =>
    simp only [CompactForest.trees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Finset.subset_union_left
    · exact (ih ht).trans Finset.subset_union_right

private theorem excludes_of_outer (S : Spine Y) (o : ClockLevel) (h : o ∉ outerSlots S) :
    S.excludesClock o := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    simp only [outerSlots, Multiset.mem_cons, Multiset.mem_add, not_or] at h
    refine ⟨h.1, fun hm => h.2.1 ((CompactForest.mem_windowForks _ _ _).mpr ⟨trivial, hm⟩),
      ih h.2.2.1, fun hm => h.2.2.2 ((CompactForest.mem_windowForks _ _ _).mpr ⟨trivial, hm⟩)⟩

private theorem plug_window (S : Spine Y) (o : ClockLevel) (cs : CompactForest Y)
    (h : ((S.plug (.fork o cs)).windowForks univ).Nodup) :
    o ∉ forestForkNodes cs ∧ S.excludesClock o := by
  rw [plug_slots] at h
  have he : (CompactTree.fork o cs).windowForks univ = o ::ₘ cs.windowForks univ := by
    simp [CompactTree.windowForks]
  rw [he] at h
  obtain ⟨_, h2, hd⟩ := Multiset.nodup_add.mp h
  refine ⟨fun hm => (Multiset.nodup_cons.mp h2).1
    ((CompactForest.mem_windowForks _ _ _).mpr ⟨trivial, hm⟩), excludes_of_outer S o ?_⟩
  exact fun hm => Multiset.disjoint_left.mp hd hm (Multiset.mem_cons_self _ _)

mutual
  private theorem gt_tree (q : ClockLevel) (t : CompactTree Y)
      (h1 : ∀ r cs, t = .fork r cs → q < r) (h2 : t.orderedForks) :
      ∀ p ∈ t.forkNodes, q < p := by
    cases t with
    | leaf => simp [forkNodes]
    | fork r cs =>
      intro p hp
      simp only [forkNodes, Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact h1 _ _ rfl
      · exact (h1 _ _ rfl).trans (gt_forest r cs h2 p hp)
  termination_by structural t

  private theorem gt_forest (q : ClockLevel) (cs : CompactForest Y) (h : orderedForest q cs) :
      ∀ p ∈ forestForkNodes cs, q < p := by
    cases cs with
    | nil => simp [forestForkNodes]
    | cons t ts =>
      intro p hp
      simp only [forestForkNodes, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact gt_tree q t h.1 h.2.1 p hp
      · exact gt_forest q ts h.2.2 p hp
  termination_by structural cs
end

private theorem ordered_child (q : ClockLevel) {n : ℕ} (T : Fin n → CompactTree Y)
    (h : orderedForest q (indexedForest T)) (i : Fin n) : q ∉ (T i).forkNodes := by
  intro hm
  have hf : q ∈ forestForkNodes (indexedForest T) := by
    clear h
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      change q ∈ (T 0).forkNodes ∪ forestForkNodes (indexedForest fun k : Fin n => T k.succ)
      induction i using Fin.cases with
      | zero => exact Finset.mem_union_left _ hm
      | succ i => exact Finset.mem_union_right _ (ih (fun k => T k.succ) i hm)
  exact lt_irrefl q (gt_forest q _ h q hf)

end Invariant

private theorem kh_base (f : Panel) (p : ClockLevel) :
    KH p (fun z => z ∈ f.base.labels) f.base := by
  rw [base_eq]
  simp [KH, KHF, AllHave, twig, labels, forestLabels]

private theorem lt_one_of_ne (q : ClockLevel) (h : q ≠ 1) : q < 1 :=
  lt_of_le_of_ne (Subtype.coe_le_coe.mp q.property.2) h

private theorem base_labels_cases (f : Panel) (z : X) (hz : z ∈ f.base.labels) :
    z = .inl (side false) ∨ z = .inl (side true) ∨ z = .inl a ∨ z = .inl b := by
  rw [base_eq] at hz
  simp [twig, labels, forestLabels] at hz
  tauto

private theorem side_ne_a (c : Bool) : (.inl (side c) : X) ≠ .inl a := by
  simp [side, current]

private theorem side_ne_b (c : Bool) : (.inl (side c) : X) ≠ .inl b := by
  simp [side, current]

private theorem side_mem (f : Panel) (c : Bool) : (.inl (side c) : X) ∈ f.base.labels := by
  rw [base_eq]; cases c <;> simp [twig, labels, forestLabels]

private theorem idx_forks {Y : Type} {n : ℕ} (T : Fin n → CompactTree Y) (i : Fin n) :
    (T i).forkNodes ⊆ forestForkNodes (indexedForest T) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    intro q hm
    change q ∈ (T 0).forkNodes ∪ forestForkNodes (indexedForest fun k : Fin n => T k.succ)
    induction i using Fin.cases with
    | zero => exact Finset.mem_union_left _ hm
    | succ i => exact Finset.mem_union_right _ (ih (fun k => T k.succ) i hm)

section Geometry
variable {w : Job} {S : Spine X} {k : ℕ} {T : Fin k → Tree}

private theorem frame_split (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T) :
    (S.plug (.fork w.f.pivot (indexedForest T))).labels.Nodup ∧
    (forestLabels (indexedForest T)).Nodup ∧
      ∀ z ∈ S.labels, z ∉ forestLabels (indexedForest T) := by
  have h := hf.names
  rw [hf.plug] at h
  refine ⟨h, ?_⟩
  rw [Spine.plug_labels] at h
  obtain ⟨_, h2, hd⟩ := Multiset.nodup_add.mp h
  exact ⟨h2, fun z hz hz' => Multiset.disjoint_left.mp hd hz hz'⟩

private theorem pivot_children
    (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    (hjp : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.pivot k) {r s : Fin k} (hrs : r ≠ s) :
    ∃ hb : Bool, (.inl (current hb) : X) ∈ (T r).labels ∧
      (.inl (current (!hb)) : X) ∈ (T s).labels := by
  let N : X → Prop := fun z => z ∈ w.f.base.labels
  have hKH : KH w.f.pivot N w.r.tree := kh_route w.f.pivot N (route_mem w)
    (fun z hz e => (w.f.comb.fresh.2 z hz).2 (by rw [e]; exact pivot_mem w.f)) hjp
    (kh_base w.f w.f.pivot)
  rw [hf.plug] at hKH
  have hA : AllHave N (indexedForest T) := (kh_plug _ _ S _ hKH).1 rfl
  obtain ⟨_, hN, hS⟩ := frame_split hf
  have cur (i : Fin k) : ∃ c : Bool, (.inl (current c) : X) ∈ (T i).labels := by
    obtain ⟨z, hz, hzN⟩ := allHave_indexed N T hA i
    have hzF : z ∈ forestLabels (indexedForest T) := (mem_indexedForest_labels T z).mpr ⟨i, hz⟩
    rcases base_labels_cases w.f z hzN with rfl | rfl | rfl | rfl
    · exact (hS _ (hf.exterior _ hzN (side_ne_a false) (side_ne_b false)) hzF).elim
    · exact (hS _ (hf.exterior _ hzN (side_ne_a true) (side_ne_b true)) hzF).elim
    · exact ⟨false, hz⟩
    · exact ⟨true, hz⟩
  obtain ⟨c1, h1⟩ := cur r
  obtain ⟨c2, h2⟩ := cur s
  refine ⟨c1, h1, ?_⟩
  have : c2 = !c1 := by
    cases c1 <;> cases c2
    · exact (hrs (idx_unique T hN h1 h2)).elim
    · rfl
    · rfl
    · exact (hrs (idx_unique T hN h1 h2)).elim
  rw [← this]; exact h2

private theorem level_x (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    {x : X} (hx : x ∈ S.labels) (hdx : exteriorDeparture 0 S x = w.f.old) {z : X}
    (hz : z ∈ forestLabels (indexedForest T)) : w.r.tree.sharedLevel z x = w.f.old := by
  have h := level_departure S (.fork w.f.pivot (indexedForest T)) (frame_split hf).1 hz hx 0
  rw [← hf.plug] at h
  rw [h, hdx]

private theorem level_piv_same
    (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    {i : Fin k} {y z : X} (hy : y ∈ (T i).labels) (hz : z ∈ (T i).labels) :
    w.r.tree.sharedLevel y z ≠ w.f.pivot := by
  obtain ⟨hN, hN', _⟩ := frame_split hf
  have hy' : y ∈ (CompactTree.fork w.f.pivot (indexedForest T)).labels :=
    (mem_indexedForest_labels T y).mpr ⟨i, hy⟩
  have hz' : z ∈ (CompactTree.fork w.f.pivot (indexedForest T)).labels :=
    (mem_indexedForest_labels T z).mpr ⟨i, hz⟩
  rw [hf.plug, Spine.level_in_plug S _ hN hy' hz']
  rw [show CompactTree.fork w.f.pivot (indexedForest T) = indexedFork w.f.pivot T from rfl,
    level_same_idx _ T hN' hy hz]
  exact CompactTree.sharedLevel_ne_noClock _ (lt_one_of_ne _ (pivot_ne_one w.f)) y z (T i)
    (fun hm => hf.late _ (pivot_mem w.f) (idx_forks T i hm))

private theorem level_piv_diff
    (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    {i j : Fin k} (hij : i ≠ j) {y z : X} (hy : y ∈ (T i).labels) (hz : z ∈ (T j).labels) :
    w.r.tree.sharedLevel y z = w.f.pivot := by
  obtain ⟨hN, hN', _⟩ := frame_split hf
  have hy' : y ∈ (CompactTree.fork w.f.pivot (indexedForest T)).labels :=
    (mem_indexedForest_labels T y).mpr ⟨i, hy⟩
  have hz' : z ∈ (CompactTree.fork w.f.pivot (indexedForest T)).labels :=
    (mem_indexedForest_labels T z).mpr ⟨j, hz⟩
  rw [hf.plug, Spine.level_in_plug S _ hN hy' hz']
  exact level_diff_idx _ T hN' hij hy hz

private theorem old_split (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    {x : X} (hx : x ∈ S.labels) (hdx : exteriorDeparture 0 S x = w.f.old) :
    ∃ (S1 : Spine X) (cs : CompactForest X), w.r.tree = S1.plug (.fork w.f.old cs) ∧
      x ∈ forestLabels cs ∧ (∀ z ∈ forestLabels (indexedForest T), z ∈ forestLabels cs) ∧
      (forestLabels cs).Nodup ∧ w.f.old ∉ forestForkNodes cs ∧ S1.excludesClock w.f.old ∧
      ∀ z ∈ w.r.tree.labels, z ∉ forestLabels cs → z ∈ S1.labels := by
  obtain ⟨S1, L, S2, R, hV, hLR⟩ := departure_split S 0 x hx
  rw [hdx] at hV
  have hRt : w.r.tree = S1.plug (.fork w.f.old (L.append (.cons (S2.plug
      (.fork w.f.pivot (indexedForest T))) R))) := hf.plug.trans (hV _)
  refine ⟨S1, _, hRt, ?_, fun z hz => ?_, ?_, ?_, ?_, fun z hz hz' => ?_⟩
  · rw [Spine.append_labels]
    simp only [forestLabels, Multiset.mem_add]
    tauto
  · rw [Spine.append_labels]
    simp only [forestLabels, Multiset.mem_add]
    exact .inr (.inl (Spine.mem_plug S2 _ hz))
  · have h := hf.names
    rw [hRt, Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  · exact (plug_window S1 _ _ (hRt ▸ hf.levels)).1
  · exact (plug_window S1 _ _ (hRt ▸ hf.levels)).2
  · rw [hRt, Spine.plug_labels] at hz
    exact (Multiset.mem_add.mp hz).resolve_right hz'

private theorem arms_bits {i : ℕ} {r : Fin k} {x : X} (h : OutsideOne S T i r x) :
    ∃ bx : Bool, x = mark i bx ∧ mark i (!bx) ∈ (T r).labels := by
  rcases h.arms with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨false, h1.symm, h2⟩
  · exact ⟨true, h1.symm, h2⟩

private theorem in_cs {S1 : Spine X} {cs : CompactForest X}
    (hRt : w.r.tree = S1.plug (.fork w.f.old cs)) (hexcl : S1.excludesClock w.f.old)
    (hsub : ∀ z ∈ w.r.tree.labels, z ∉ forestLabels cs → z ∈ S1.labels)
    {h y : X} (hyR : y ∈ w.r.tree.labels)
    (hlev : w.r.tree.sharedLevel h y = w.f.old) : y ∈ forestLabels cs := by
  by_contra hyc
  have hyS := hsub y hyR hyc
  have hne : S1 ≠ .hole := by
    rintro rfl
    simp [Spine.labels] at hyS
  rw [hRt] at hlev
  exact Spine.sharedLevel_ne_plug_of_absent _ (lt_one_of_ne _ (old_ne_one w.f)) S1
    (.fork w.f.old cs) h y hexcl (fun hh' => hyc hh'.2) hne hlev

private theorem level_old_tree {S1 : Spine X} {cs : CompactForest X}
    (hRt : w.r.tree = S1.plug (.fork w.f.old cs)) (hNR : w.r.tree.labels.Nodup)
    (hNc : (forestLabels cs).Nodup) (hold : w.f.old ∉ forestForkNodes cs)
    {t : CompactTree X} (ht : t ∈ cs.trees) {u v : X} (hu : u ∈ t.labels) (hv : v ∈ t.labels) :
    w.r.tree.sharedLevel u v ≠ w.f.old := by
  have hu' : u ∈ (CompactTree.fork w.f.old cs).labels :=
    (CompactForest.label_mem_trees cs u).mpr ⟨t, ht, hu⟩
  have hv' : v ∈ (CompactTree.fork w.f.old cs).labels :=
    (CompactForest.label_mem_trees cs v).mpr ⟨t, ht, hv⟩
  rw [hRt] at hNR ⊢
  rw [Spine.level_in_plug S1 _ hNR hu' hv']
  change sharedLevelForest u v w.f.old cs ≠ w.f.old
  rw [CompactForest.sameChild_level hNc _ ht hu hv]
  exact CompactTree.sharedLevel_ne_noClock _ (lt_one_of_ne _ (old_ne_one w.f)) u v t
    (fun hm => hold (forks_of_tree cs t ht hm))

private theorem level_old_diff {S1 : Spine X} {cs : CompactForest X}
    (hRt : w.r.tree = S1.plug (.fork w.f.old cs)) (hNR : w.r.tree.labels.Nodup)
    (hNc : (forestLabels cs).Nodup) {t t' : CompactTree X} (ht : t ∈ cs.trees)
    (ht' : t' ∈ cs.trees) (hne : t ≠ t') {u v : X} (hu : u ∈ t.labels) (hv : v ∈ t'.labels) :
    w.r.tree.sharedLevel u v = w.f.old := by
  have hu' : u ∈ (CompactTree.fork w.f.old cs).labels :=
    (CompactForest.label_mem_trees cs u).mpr ⟨t, ht, hu⟩
  have hv' : v ∈ (CompactTree.fork w.f.old cs).labels :=
    (CompactForest.label_mem_trees cs v).mpr ⟨t', ht', hv⟩
  rw [hRt] at hNR ⊢
  rw [Spine.level_in_plug S1 _ hNR hu' hv']
  exact CompactForest.distinctChildren_level hNc _ ht ht' hne hu hv

private theorem current_mem {r s : Fin k} {hb : Bool}
    (hh : (.inl (current hb) : X) ∈ (T r).labels) (hk : (.inl (current (!hb)) : X) ∈ (T s).labels) :
    (.inl a : X) ∈ forestLabels (indexedForest T) ∧ (.inl b : X) ∈ forestLabels (indexedForest T) := by
  have h1 := (mem_indexedForest_labels T _).mpr ⟨r, hh⟩
  have h2 := (mem_indexedForest_labels T _).mpr ⟨s, hk⟩
  cases hb
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

private theorem hit_case (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    (hjo : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.old k)
    (hjp : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.pivot k) {r s : Fin k} (hrs : r ≠ s)
    {x y : X} (hx : OutsideOne S T w.f.i r x) (hy : OutsideOne S T w.f.j s y)
    (hdx : exteriorDeparture 0 S x = w.f.old) (hdy : exteriorDeparture 0 S y = w.f.old)
    (hxy : w.r.tree.sharedLevel x y ≠ w.f.old) : False := by
  obtain ⟨hb, hh, hk⟩ := pivot_children hf hjp hrs
  have hxS := hx.exterior
  have hyS := hy.exterior
  obtain ⟨bx, rfl, hx'⟩ := arms_bits hx
  obtain ⟨by', rfl, hy'⟩ := arms_bits hy
  obtain ⟨S1, cs, hRt, hxcs, hFcs, hNc, hold, hexcl, hsub⟩ := old_split hf hxS hdx
  have hNR := hf.names
  have hFh : (.inl (current hb) : X) ∈ forestLabels (indexedForest T) :=
    (mem_indexedForest_labels T _).mpr ⟨r, hh⟩
  have hyR : mark w.f.j by' ∈ w.r.tree.labels := by
    rw [hf.plug, Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl hyS)
  have hycs := in_cs hRt hexcl hsub hyR (level_x hf hyS hdy hFh)
  obtain ⟨t, ht, hxt⟩ := (CompactForest.label_mem_trees cs _).mp hxcs
  obtain ⟨t', ht', hyt⟩ := (CompactForest.label_mem_trees cs _).mp hycs
  have htt : t' = t := by
    by_contra hne
    exact hxy (level_old_diff hRt hNR hNc ht ht' (Ne.symm hne) hxt hyt)
  subst htt
  let N : X → Prop := fun z => z ∈ w.f.base.labels
  have hKH : KH w.f.old N w.r.tree := kh_route w.f.old N (route_mem w)
    (fun z hz e => (w.f.comb.fresh.2 z hz).2 (by rw [e]; exact old_mem w.f)) hjo
    (kh_base w.f w.f.old)
  rw [hRt] at hKH
  have hA : AllHave N cs := (kh_plug _ _ S1 _ hKH).1 rfl
  obtain ⟨c0, hc0, hc0N⟩ := allHave_trees N cs hA t' ht'
  have hab := current_mem hh hk
  obtain ⟨cb, rfl⟩ : ∃ cb : Bool, c0 = .inl (side cb) := by
    rcases base_labels_cases w.f c0 hc0N with rfl | rfl | rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
    · exact (level_old_tree hRt hNR hNc hold ht' hc0 hxt (level_x hf hxS hdx hab.1)).elim
    · exact (level_old_tree hRt hNR hNc hold ht' hc0 hxt (level_x hf hxS hdx hab.2)).elim
  have hno : ¬∃ u, w.f.hit w.r u := (of_decide_eq_true (List.mem_filter.mp w.mem).2).2
  apply hno
  refine ⟨(cb, hb, bx, by'), ?_⟩
  unfold Panel.hit
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact level_old_tree hRt hNR hNc hold ht' hc0 hxt
  · exact level_x hf hxS hdx hFh
  · exact level_old_tree hRt hNR hNc hold ht' hc0 hyt
  · exact level_x hf hyS hdy hFh
  · exact level_piv_same hf hh hx'
  · exact level_piv_diff hf (Ne.symm hrs) hk hx'
  · exact level_piv_same hf hk hy'
  · exact level_piv_diff hf hrs hh hy'

private theorem keep_card {Y : Type} (m : Multiset Y) (hm : m.Nodup) (x : Y) (hx : x ∈ m)
    (h : ∀ u ∈ m, u = x) : m.card = 1 := by
  rw [Multiset.card_eq_one]
  refine ⟨x, (Multiset.Nodup.ext hm (Multiset.nodup_singleton x)).mpr fun u =>
    ⟨fun hu => Multiset.mem_singleton.mpr (h u hu), fun hu => (Multiset.mem_singleton.mp hu) ▸ hx⟩⟩

private theorem idx_nodup {Y : Type} {n : ℕ} (T : Fin n → CompactTree Y)
    (hN : (forestLabels (indexedForest T)).Nodup) (i : Fin n) : (T i).labels.Nodup := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change ((T 0).labels + forestLabels (indexedForest fun k : Fin n => T k.succ)).Nodup at hN
    obtain ⟨h1, h2, _⟩ := Multiset.nodup_add.mp hN
    induction i using Fin.cases with
    | zero => exact h1
    | succ i => exact ih (fun k => T k.succ) h2 i

private theorem mark_cases (i : ℕ) (bx c : Bool) :
    (mark i c : X) = mark i bx ∨ (mark i c : X) = mark i (!bx) := by
  cases bx <;> cases c <;> simp

private theorem scalar_geom (d : Row)
    (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    (hjp : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.pivot k) {r s : Fin k} (hrs : r ≠ s)
    {x y : X} (hx : OutsideOne S T w.f.i r x) (hy : OutsideOne S T w.f.j s y)
    (hdx : exteriorDeparture 0 S x = w.f.old) (hdy : exteriorDeparture 0 S y = w.f.old)
    (hxy : w.r.tree.sharedLevel x y = w.f.old) (τ : Times) (hτ1 : τ 1 = 1)
    (hstrict : StrictAt 0 (w.r.tree.retimeClocks τ)) {vb : ℝ}
    (hvo : (d.Q.levelClock (τ w.f.old) : ℝ) ≤ vb) (hvp : (d.Q.levelClock (τ w.f.pivot) : ℝ) ≤ vb)
    (hq1 : d.Q.levelClock (τ w.f.old) ≠ 1) (hmono : StrictMono d.Q.levelClock) :
    |scalarFactor d.Q d.D.profile.val (pair a b) {w.f.i, w.f.j} (w.r.tree.retimeClocks τ)| ≤
      6 * (d.Q.scalarRate * vb) := by
  obtain ⟨hb, hh, hk⟩ := pivot_children hf hjp hrs
  have hxS := hx.exterior
  have hyS := hy.exterior
  obtain ⟨bx, rfl, hx'⟩ := arms_bits hx
  obtain ⟨by', rfl, hy'⟩ := arms_bits hy
  obtain ⟨S1, cs, hRt, hxcs, _, _, _, hexcl, hsub⟩ := old_split hf hxS hdx
  have hNR := hf.names
  have hFh : (.inl (current hb) : X) ∈ forestLabels (indexedForest T) :=
    (mem_indexedForest_labels T _).mpr ⟨r, hh⟩
  have hyR : mark w.f.j by' ∈ w.r.tree.labels := by
    rw [hf.plug, Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl hyS)
  have hycs := in_cs hRt hexcl hsub hyR (level_x hf hyS hdy hFh)
  have hΦ1 : d.Q.levelClock 1 = 1 := Subtype.ext d.Q.clock_one
  have hlev (u u' : X) : ((w.r.tree.retimeClocks τ).retimeClocks d.Q.levelClock).sharedLevel u u' =
      d.Q.levelClock (τ (w.r.tree.sharedLevel u u')) := by
    rw [CompactTree.retime_sharedLevel _ hΦ1, CompactTree.retime_sharedLevel _ hτ1]
  have hshare (u u' : X) : ((w.r.tree.retimeClocks τ).retimeClocks d.Q.levelClock).shareLeaf u u' ↔
      w.r.tree.shareLeaf u u' := by
    rw [CompactTree.retime_shareLeaf, CompactTree.retime_shareLeaf]
  obtain ⟨n', T', hT'⟩ := ((cs.retimeClocks τ).retimeClocks d.Q.levelClock).exists_indexedForest
  have he : (w.r.tree.retimeClocks τ).retimeClocks d.Q.levelClock =
      ((S1.retimeClocks τ).retimeClocks d.Q.levelClock).plug
        (indexedFork (d.Q.levelClock (τ w.f.old)) T') := by
    rw [hRt, Spine.retime_plug, Spine.retime_plug, indexedFork, hT']
    rfl
  have hN2 : (((S1.retimeClocks τ).retimeClocks d.Q.levelClock).plug
      (indexedFork (d.Q.levelClock (τ w.f.old)) T')).labels.Nodup := by
    rw [← he, CompactTree.retime_labels, CompactTree.retime_labels]; exact hNR
  have hNT' : (forestLabels (indexedForest T')).Nodup := by
    have h := hN2
    rw [Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  have hmemT' (u : X) (hu : u ∈ forestLabels cs) : ∃ i, u ∈ (T' i).labels :=
    (mem_indexedForest_labels T' u).mp (by
      rw [hT', CompactForest.retime_labels, CompactForest.retime_labels]; exact hu)
  have hord : ((w.r.tree.retimeClocks τ).retimeClocks d.Q.levelClock).orderedForks :=
    CompactTree.ordered_retime hmono _ hstrict.2
  have hchild : orderedForest (d.Q.levelClock (τ w.f.old)) (indexedForest T') :=
    Spine.strict_plug_split _ (indexedFork _ T') (he ▸ hord)
  have hq1' := lt_one_of_ne _ hq1
  have sep (u u' : X) (i : Fin n') (hu : u ∈ (T' i).labels) (hu' : u' ∈ (T' i).labels)
      (hl : w.r.tree.sharedLevel u u' = w.f.old) : False := by
    have h1 := hlev u u'
    rw [hl] at h1
    have hm : u ∈ (indexedFork (d.Q.levelClock (τ w.f.old)) T').labels :=
      (mem_indexedForest_labels T' u).mpr ⟨i, hu⟩
    have hm' : u' ∈ (indexedFork (d.Q.levelClock (τ w.f.old)) T').labels :=
      (mem_indexedForest_labels T' u').mpr ⟨i, hu'⟩
    rw [he, Spine.level_in_plug _ _ hN2 hm hm', level_same_idx _ T' hNT' hu hu'] at h1
    exact CompactTree.sharedLevel_ne_noClock _ hq1' u u' (T' i) (ordered_child _ T' hchild i) h1
  obtain ⟨r', hxr⟩ := hmemT' _ hxcs
  obtain ⟨s', hys⟩ := hmemT' _ hycs
  have hrs' : r' ≠ s' := fun e => sep _ _ r' hxr (e ▸ hys) hxy
  have hFx (u : X) (hu : u ∈ forestLabels (indexedForest T)) :
      w.r.tree.sharedLevel (mark w.f.i bx) u = w.f.old := by
    rw [CompactTree.sharedLevel_comm]; exact level_x hf hxS hdx hu
  have hFy (u : X) (hu : u ∈ forestLabels (indexedForest T)) :
      w.r.tree.sharedLevel (mark w.f.j by') u = w.f.old := by
    rw [CompactTree.sharedLevel_comm]; exact level_x hf hyS hdy hu
  have hab := current_mem hh hk
  have hx'F : mark w.f.i (!bx) ∈ forestLabels (indexedForest T) :=
    (mem_indexedForest_labels T _).mpr ⟨r, hx'⟩
  have hy'F : mark w.f.j (!by') ∈ forestLabels (indexedForest T) :=
    (mem_indexedForest_labels T _).mpr ⟨s, hy'⟩
  have hkeep (u : X) (hu : ((keepPair (Sum.inl a) (Sum.inl b) u ||
      keepPair (markLeft w.f.i) (markRight w.f.i) u) ||
      keepPair (markLeft w.f.j) (markRight w.f.j) u) = true) :
      u = mark w.f.i bx ∨ u = mark w.f.j by' ∨ u ∈ forestLabels (indexedForest T) := by
    simp only [keepPair, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert,
      Finset.mem_singleton] at hu
    rcases hu with (hu | hu) | hu
    · rcases hu with rfl | rfl
      · exact .inr (.inr hab.1)
      · exact .inr (.inr hab.2)
    · rcases hu with rfl | rfl
      · rcases mark_cases w.f.i bx false with h | h
        · exact .inl h
        · exact .inr (.inr ((congrArg (· ∈ forestLabels (indexedForest T)) h).mpr hx'F))
      · rcases mark_cases w.f.i bx true with h | h
        · exact .inl h
        · exact .inr (.inr ((congrArg (· ∈ forestLabels (indexedForest T)) h).mpr hx'F))
    · rcases hu with rfl | rfl
      · rcases mark_cases w.f.j by' false with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr ((congrArg (· ∈ forestLabels (indexedForest T)) h).mpr hy'F))
      · rcases mark_cases w.f.j by' true with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr ((congrArg (· ∈ forestLabels (indexedForest T)) h).mpr hy'F))
  have hab' : (a : O) ≠ b := by simp [current]
  have hV : (w.r.tree.retimeClocks τ).forward 0 :=
    SKSharp.Heat.Sites.forward 0 _ (SKSharp.Heat.Deletion.from_strict hstrict.2)
  have hn : (w.r.tree.retimeClocks τ).labels = (active {w.f.i, w.f.j}).val := by
    rw [CompactTree.retime_labels]; exact w.f.comb.route_labels (route_mem w)
  obtain ⟨hS, hO⟩ := Spine.ordered_plug_split 0 _ _
    (he ▸ SKSharp.Heat.Deletion.from_strict hord)
  have habl : w.r.tree.sharedLevel (.inl a) (.inl b) = w.f.pivot := by
    cases hb
    · exact level_piv_diff hf hrs hh hk
    · exact level_piv_diff hf (Ne.symm hrs) hk hh
  have hIl : w.r.tree.sharedLevel (markLeft w.f.i) (markRight w.f.i) = w.f.old := by
    cases bx
    · exact hFx _ hx'F
    · exact level_x hf hxS hdx hx'F
  have hJl : w.r.tree.sharedLevel (markLeft w.f.j) (markRight w.f.j) = w.f.old := by
    cases by'
    · exact hFy _ hy'F
    · exact level_x hf hyS hdy hy'F
  have hOld := fun (u u' : X) (lv : ClockLevel) (hl : w.r.tree.sharedLevel u u' = lv)
      (hl1 : lv ≠ 1) (hb' : (d.Q.levelClock (τ lv) : ℝ) ≤ vb) =>
    (⟨fun hsh => hl1 (hl.symm.trans (CompactTree.sharedLevel_eq_one_of_share _ _ _ hNR
      ((hshare _ _).mp hsh))), by rw [hlev, hl]; exact hb'⟩ :
      ¬((w.r.tree.retimeClocks τ).retimeClocks d.Q.levelClock).shareLeaf u u' ∧
      ((((w.r.tree.retimeClocks τ).retimeClocks d.Q.levelClock).sharedLevel u u' : ℝ) ≤ vb))
  have key := scalarFactor_distinct_prescribed_price d.Q d.D.profile.val a b hab' w.f.i w.f.j
    w.f.ne (w.r.tree.retimeClocks τ) hV hn hord _ hS _ hO.1 T' he hrs' hvo
    (hOld _ _ _ habl (pivot_ne_one w.f) hvp) (hOld _ _ _ hIl (old_ne_one w.f) hvo)
    (hOld _ _ _ hJl (old_ne_one w.f) hvo)
  refine key ?_ ?_
  · refine keep_card _ (Multiset.Nodup.filter _ (idx_nodup T' hNT' r')) _
      (Multiset.mem_filter.mpr ⟨hxr, by cases bx <;> simp [keepPair]⟩) fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := Multiset.mem_filter.mp hu
    by_contra hne
    rcases hkeep u hu2 with h | h | h
    · exact hne h
    · exact sep _ _ r' hxr hu1 (by rw [h]; exact hxy)
    · exact sep _ _ r' hxr hu1 (hFx u h)
  · refine keep_card _ (Multiset.Nodup.filter _ (idx_nodup T' hNT' s')) _
      (Multiset.mem_filter.mpr ⟨hys, by cases by' <;> simp [keepPair]⟩) fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := Multiset.mem_filter.mp hu
    by_contra hne
    rcases hkeep u hu2 with h | h | h
    · exact sep _ _ s' hys hu1 (by rw [h, CompactTree.sharedLevel_comm]; exact hxy)
    · exact hne h
    · exact sep _ _ s' hys hu1 (hFy u h)

private theorem caseB (d : Row) (t : ℝ) (hd : Data d t) (z : LongList) (hz : Good d z)
    (σ : Times)
    (hstrict : StrictAt 0 (w.r.tree.retimeClocks (Function.update (w.start z σ) w.f.pivot z.1)))
    (hf : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T)
    (hjp : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.pivot k) {r s : Fin k} (hrs : r ≠ s)
    {x y : X} (hx : OutsideOne S T w.f.i r x) (hy : OutsideOne S T w.f.j s y)
    (hdx : exteriorDeparture 0 S x = w.f.old) (hdy : exteriorDeparture 0 S y = w.f.old)
    (hxy : w.r.tree.sharedLevel x y = w.f.old) :
    |Exterior.coefficient d w.f w.r (Function.update (w.start z σ) w.f.pivot z.1)| ≤
      t^2 * d.v := by
  set τ := Function.update (w.start z σ) w.f.pivot z.1 with hτ
  obtain ⟨ho, hpv, h1⟩ : τ w.f.old = z.2 ∧ τ w.f.pivot = z.1 ∧ τ 1 = 1 := tau_facts w z σ
  have hΦ : d.Q.levelClock = varianceMap d.D := CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  have hmono : StrictMono d.Q.levelClock := by rw [hΦ]; exact SKSharp.WeakClock.monotone d.hc
  have hΦ1 : d.Q.levelClock 1 = 1 := Subtype.ext d.Q.clock_one
  have hz2 : z.2 < 1 := hz.1.2.1.trans hz.1.2.2
  have hq1 : d.Q.levelClock (τ w.f.old) ≠ 1 := by
    rw [ho]; exact ne_of_lt (hΦ1 ▸ hmono hz2)
  have hvo : (d.Q.levelClock (τ w.f.old) : ℝ) ≤ d.K.far * d.v := by
    rw [ho, hΦ]; exact (near_facts d _ hz.2.2.1).2
  have hvp : (d.Q.levelClock (τ w.f.pivot) : ℝ) ≤ d.K.far * d.v := by
    rw [hpv, hΦ]; exact (near_facts d _ hz.2.1).2
  have hsf := scalar_geom d hf hjp hrs hx hy hdx hdy hxy τ h1 hstrict hvo hvp hq1 hmono
  obtain ⟨hlen, hdeg⟩ := draws_facts w
  have hm : |(w.r.draws.map (Draw.coeff (WW d) τ)).prod| ≤ 15 ^ 4 := by
    rw [← hlen]
    exact prod_le _ _ 15 (by norm_num) (fun x hx => coeff_le d τ x (hdeg x hx))
  have hrate : d.Q.scalarRate ≤ d.β ^ 2 := by
    have h := SKSharp.Heat.Sites.scalarRate_le d.Q
    have hb : d.Q.beta = d.β := d.hDB
    rw [hb] at h
    exact h
  have hfv : 0 ≤ d.K.far * d.v :=
    le_trans (d.Q.levelClock (τ w.f.pivot)).property.1 hvp
  have hpar : d.β ^ 2 * d.K.far ≤ t := hd.scale.par.2.2.1
  have hv : 0 < d.v := hd.scale.pos.2.1
  have ht : (10:ℝ)^12 ≤ t := hd.scale.large
  have hr0 : 0 ≤ d.Q.scalarRate := d.Q.scalarRate_pos.le
  have h2 : d.Q.scalarRate * (d.K.far * d.v) ≤ t * d.v := by
    calc d.Q.scalarRate * (d.K.far * d.v) ≤ d.β ^ 2 * (d.K.far * d.v) :=
          mul_le_mul_of_nonneg_right hrate hfv
      _ = (d.β ^ 2 * d.K.far) * d.v := by ring
      _ ≤ t * d.v := mul_le_mul_of_nonneg_right hpar hv.le
  unfold Exterior.coefficient panelCoefficient Route.multiplier
  rw [abs_mul]
  calc _ ≤ 15 ^ 4 * (6 * (d.Q.scalarRate * (d.K.far * d.v))) :=
        mul_le_mul hm hsf (abs_nonneg _) (by positivity)
    _ ≤ 15 ^ 4 * (6 * (t * d.v)) := by gcongr
    _ ≤ t ^ 2 * d.v := by
      have htv : 0 ≤ t * d.v := by positivity
      nlinarith

end Geometry

public theorem ExteriorPrescribedGain : SKSharp.Long.Exterior.PrescribedGainStatement := by
  intro d t hd w hw z hz σ
  show StrictAt 0 (w.r.tree.retimeClocks (Function.update (w.start z σ) w.f.pivot z.1)) →
    |Exterior.coefficient d w.f w.r (Function.update (w.start z σ) w.f.pivot z.1)| ≤ t^2 * d.v
  intro hstrict
  obtain ⟨S, k, T, hf, r, s, x, y, hrs, hx, hy, hdx, hdy⟩ := hw
  by_cases hJ : ∃ dr ∈ w.r.draws, ∃ k, dr = .join w.f.old k ∨ dr = .join w.f.pivot k
  · obtain ⟨dr, hdr, k, hk⟩ := hJ
    rcases hk with rfl | rfl
    · exact caseA d t hd w z hz σ _ (.inl rfl) k hdr
    · exact caseA d t hd w z hz σ _ (.inr rfl) k hdr
  · have hjo : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.old k :=
      fun dr h k e => hJ ⟨dr, h, k, .inl e⟩
    have hjp : ∀ dr ∈ w.r.draws, ∀ k, dr ≠ .join w.f.pivot k :=
      fun dr h k e => hJ ⟨dr, h, k, .inr e⟩
    by_cases hxy : w.r.tree.sharedLevel x y = w.f.old
    · exact caseB d t hd z hz σ hstrict hf hjp hrs hx hy hdx hdy hxy
    · exact (hit_case hf hjo hjp hrs hx hy hdx hdy hxy).elim

end SKSharp.Long.Proofs
