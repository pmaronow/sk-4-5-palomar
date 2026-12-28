module
public import SX.Short.Statements.ShiftPaths
public import EnergyThermalSpineSlot
public import EnergySpineTrialRead

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

private lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    (1 + t) ^ N ≤ 2 ^ N * (1 + t ^ N) := by
  rcases le_total t 1 with h | h
  · have h1 : (1 + t) ^ N ≤ (2:ℝ) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    have h2 : (0:ℝ) ≤ t ^ N := pow_nonneg ht N
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) N]
  · have h1 : (1 + t) ^ N ≤ (2 * t) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    rw [mul_pow] at h1
    have h3 : t ^ N ≤ 1 + t ^ N := by linarith
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) N, pow_nonneg ht N]

private lemma prod_sq_le_sum {l r : ℕ} (x : Fin l → ℝ) (hx : ∀ j, 0 ≤ x j) (hl : l ≤ r) :
    (∏ j, (1 + x j)) ^ 2 ≤ (2:ℝ) ^ (2 * r) * (1 + ∑ j, (x j) ^ (2 * r)) := by
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
    have : (1:ℝ) ≤ (2:ℝ) ^ (2 * r) := one_le_pow₀ (by norm_num)
    nlinarith
  · have : Nonempty (Fin l) := ⟨⟨0, hpos⟩⟩
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin l)) x
      Finset.univ_nonempty
    have hP0 : 0 ≤ ∏ j, (1 + x j) := Finset.prod_nonneg fun j _ => by linarith [hx j]
    have h1 : ∏ j, (1 + x j) ≤ (1 + x j0) ^ l := by
      calc ∏ j, (1 + x j) ≤ ∏ _j : Fin l, (1 + x j0) := by
            apply Finset.prod_le_prod₀
            · intro j _
              linarith [hx j]
            · intro j _
              linarith [hj0 j (Finset.mem_univ _)]
        _ = (1 + x j0) ^ l := by simp
    have h2 : (∏ j, (1 + x j)) ^ 2 ≤ (1 + x j0) ^ (2 * r) := by
      calc (∏ j, (1 + x j)) ^ 2 ≤ ((1 + x j0) ^ l) ^ 2 := pow_le_pow_left₀ hP0 h1 2
        _ = (1 + x j0) ^ (2 * l) := by rw [← pow_mul]; ring_nf
        _ ≤ (1 + x j0) ^ (2 * r) :=
            pow_le_pow_right₀ (by linarith [hx j0]) (by omega)
    have h3 : (1 + x j0) ^ (2 * r) ≤ (2:ℝ) ^ (2 * r) * (1 + (x j0) ^ (2 * r)) :=
      one_add_pow_le (x j0) (hx j0) (2 * r)
    have h4 : (x j0) ^ (2 * r) ≤ ∑ j, (x j) ^ (2 * r) :=
      Finset.single_le_sum (f := fun j => (x j) ^ (2 * r))
        (fun j _ => pow_nonneg (hx j) _) (Finset.mem_univ j0)
    have h5 : (2:ℝ) ^ (2 * r) * (1 + (x j0) ^ (2 * r)) ≤
        (2:ℝ) ^ (2 * r) * (1 + ∑ j, (x j) ^ (2 * r)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

private lemma exponent_bound (a m k : ℕ) (hk : 2 * a + 4 ≤ k) :
    (2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (2:ℝ) ^ (2 * (m + 2)) ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) := by
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h4 : 2 * (m + 2) ≤ 4 * (m + 1) ^ 2 := by nlinarith
  have h5 : (2 * a + 4) * (m + 1) ^ 2 ≤ k * (m + 1) ^ 2 := Nat.mul_le_mul_right _ hk
  have h6 : (2 * a + 4) * (m + 1) ^ 2 = 2 * (a * (m + 1) ^ 2) + 4 * (m + 1) ^ 2 := by ring
  omega

private theorem sideSlot_exists {X : Type} :
    ∀ (b : List (SKSharp.Heat.ClockLevel × X × X)) (e : SKSharp.Heat.ClockLevel × X × X),
    e ∈ b → Nonempty (SKSharp.Heat.Spine.SideSlot e.1 (SKSharp.Heat.Spine.two e.2.1 e.2.2)
      (SKSharp.Heat.Placement.comb b))
  | [], _, h => nomatch h
  | (q, c, d) :: rest, e, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact ⟨SKSharp.Heat.Spine.SideSlot.left _ _⟩
      · obtain ⟨sl⟩ := sideSlot_exists rest e hr
        exact ⟨SKSharp.Heat.Spine.SideSlot.step sl⟩

private theorem sideLabels_comb {X : Type} : ∀ b : List (SKSharp.Heat.ClockLevel × X × X),
    SKSharp.Heat.CompactShape.forestShapeLabels (SKSharp.Heat.Placement.comb b).sideShape =
      ((b.flatMap fun z => [z.2.1, z.2.2] : List X) : Multiset X)
  | [] => by
      simp [SKSharp.Heat.Placement.comb, SKSharp.Heat.Spine.sideShape,
        SKSharp.Heat.CompactShape.forestShapeLabels]
  | (q, c, d) :: rest => by
      have ih := sideLabels_comb rest
      simp [SKSharp.Heat.Placement.comb, SKSharp.Heat.Spine.sideShape,
        SKSharp.Heat.CompactShape.forestShapeLabels, SKSharp.Heat.CompactTree.twig,
        SKSharp.Heat.CompactShape.shapeLabels,
        SKSharp.Heat.CompactShape.forestShapeOf, SKSharp.Heat.CompactShape.shapeOf,
        ih, Multiset.singleton_add, Multiset.cons_coe]

private theorem two_forward {X : Type} (a : SKSharp.Heat.ClockLevel) (c d : X) :
    (SKSharp.Heat.Spine.two c d).forward a := by
  simp [SKSharp.Heat.Spine.two, SKSharp.Heat.CompactForest.forward,
    SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactShape.forestShapeOf,
    SKSharp.Heat.CompactShape.shapeOf, SKSharp.Heat.CompactShape.forestClockOrdered,
    SKSharp.Heat.CompactShape.clockOrdered]

private theorem two_count {X : Type} (c d : X) (hcd : c ≠ d) :
    ∀ x ∈ ({c, d} : Finset X),
      (SKSharp.Heat.CompactShape.forestShapeLabels
        (SKSharp.Heat.CompactShape.forestShapeOf (SKSharp.Heat.Spine.two c d)).1).count x = 1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · simp [SKSharp.Heat.Spine.two, SKSharp.Heat.CompactTree.twig,
      SKSharp.Heat.CompactShape.forestShapeOf, SKSharp.Heat.CompactShape.shapeOf,
      SKSharp.Heat.CompactShape.shapeLabels, SKSharp.Heat.CompactShape.forestShapeLabels, hcd]
  · simp [SKSharp.Heat.Spine.two, SKSharp.Heat.CompactTree.twig,
      SKSharp.Heat.CompactShape.forestShapeOf, SKSharp.Heat.CompactShape.shapeOf,
      SKSharp.Heat.CompactShape.shapeLabels, SKSharp.Heat.CompactShape.forestShapeLabels, hcd.symm]

private theorem two_trim {X : Type} (c d : X) :
    (SKSharp.Heat.Spine.two c d).trimKeep (fun x => x ∈ ({c, d} : Finset X)) =
      SKSharp.Heat.Spine.two c d := by
  simp [SKSharp.Heat.Spine.two, SKSharp.Heat.CompactForest.trimKeep,
    SKSharp.Heat.CompactTree.trimKeep, SKSharp.Heat.CompactTree.twig,
    Multiset.filter_singleton]

private theorem pairSlot_exists {X : Type} (b : List (SKSharp.Heat.ClockLevel × X × X))
    (e : SKSharp.Heat.ClockLevel × X × X) (he : e ∈ b) (hcd : e.2.1 ≠ e.2.2) :
    ∃ s : SKSharp.Heat.Spine.SidePairSlot e.1 e.1 (SKSharp.Heat.Placement.comb b),
      s.leftName = e.2.1 ∧ s.rightName = e.2.2 := by
  obtain ⟨sl⟩ := sideSlot_exists b e he
  have sl' : SKSharp.Heat.Spine.SideSlot (min e.1 e.1) (SKSharp.Heat.Spine.two e.2.1 e.2.2)
      (SKSharp.Heat.Placement.comb b) := by
    rw [min_self]; exact sl
  let s : SKSharp.Heat.Spine.SidePairSlot e.1 e.1 (SKSharp.Heat.Placement.comb b) :=
    { forest := SKSharp.Heat.Spine.two e.2.1 e.2.2
      slot := sl'
      ordered := two_forward _ _ _
      leftName := e.2.1
      rightName := e.2.2
      distinct := hcd
      count := two_count _ _ hcd
      trim := Or.inr ⟨min_self _, two_trim _ _⟩ }
  exact ⟨s, rfl, rfl⟩

private def clocksLE {X : Type} (u : SKUpper.Level) : SKSharp.Heat.Spine X → Prop
  | .hole => True
  | .fork q _ s _ => q ≤ u ∧ clocksLE u s

private theorem clocksLE_comb {X : Type} (u : SKUpper.Level) :
    ∀ b : List (SKSharp.Heat.ClockLevel × X × X), (∀ e ∈ b, e.1 ≤ u) →
      clocksLE u (SKSharp.Heat.Placement.comb b)
  | [], _ => trivial
  | (q, c, d) :: rest, h => by
      exact ⟨h _ List.mem_cons_self, clocksLE_comb u rest fun e he => h e (List.mem_cons_of_mem _ he)⟩

private theorem vecObs_observed (D : SKUpper.Trial) (q u : SKUpper.Level) (hqu : q ≤ u) :
    Measurable[observedPast D u]
      (vectorTrialObservation D q ∘ Prod.fst : Sample D → VectorState D.N) := by
  have hD : Measurable[observedPast D u] (fun z : Sample D => z.1.1) :=
    measurable_iff_comap_le.mpr le_sup_left
  have hF : Measurable[observedPast D u] (fun z : Sample D =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal z.1) := by
    apply measurable_iff_comap_le.mpr
    exact (le_iSup (fun (r : {r : SKUpper.Level // r ≤ u}) => MeasurableSpace.comap
      (fun z : Sample D => vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (r.val:ℝ).toNNReal z.1) inferInstance) ⟨q, hqu⟩).trans le_sup_right
  exact hD.prodMk hF

private theorem obs_le_past (D : SKUpper.Trial) (q : SKUpper.Level) :
    observedPast D q ≤ Path.past D q := by
  have hm (a b : SKUpper.Level) (hab : a ≤ b) : observedPast D a ≤ observedPast D b := by
    unfold observedPast
    refine sup_le_sup_left (iSup_le fun r' => ?_) _
    exact le_iSup_of_le (ι := {r : SKUpper.Level // r ≤ b}) ⟨r'.1, r'.2.trans hab⟩ le_rfl
  unfold Path.past augmentedPast
  split_ifs
  · exact le_sup_left
  · exact le_iInf fun r => le_sup_of_le_left (hm q r.1 r.2.le)

private theorem singleton_obs {X : Type} (D : SKUpper.Trial) (u : SKUpper.Level) :
    ∀ (S : SKSharp.Heat.Spine X), clocksLE u S → ∀ z : SKSharp.Heat.Spine.SideOutcome D.N S,
      Measurable[observedPast D u] (fun ω => S.trialSideKernel D ω {z})
  | .hole, _, _ => measurable_const
  | .fork q l s r, hS, z => by
    let L := trialForestKernel D q (forestShapeOf l).1 (forestShapeOf l).2
    let R := trialForestKernel D q (forestShapeOf r).1 (forestShapeOf r).2
    let _ : IsMarkovKernel L := trialForestKernel_markov D q _ _
    let _ : IsMarkovKernel R := trialForestKernel_markov D q _ _
    let _ := s.trialSideKernel_markov D
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf l).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf r).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) s.sideShape
    let Xq := vectorTrialObservation D q ∘ (Prod.fst : Sample D → VectorDisorderBrownianSample D.N)
    have hXq : Measurable Xq := (vectorTrialObservation_measurable D q).comp
      (measurable_fst (α := VectorDisorderBrownianSample D.N) (β := Configuration D.N))
    have hX : Measurable[observedPast D u] Xq := vecObs_observed D q u hS.1
    have hL : Measurable[observedPast D u] (fun ω => L (Xq ω) {z.1}) :=
      (L.measurable_coe (measurableSet_singleton _)).comp hX
    have hR : Measurable[observedPast D u] (fun ω => R (Xq ω) {z.2.1}) :=
      (R.measurable_coe (measurableSet_singleton _)).comp hX
    have he (ω : Sample D) :
        (SKSharp.Heat.Spine.fork q l s r : SKSharp.Heat.Spine X).trialSideKernel D ω {z} =
          L (Xq ω) {z.1} * (R (Xq ω) {z.2.1} * s.trialSideKernel D ω {z.2.2}) := by
      change (L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ s.trialSideKernel D)) ω {z} = _
      rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply,
        ← show {z.1} ×ˢ {z.2} = {z} from Set.singleton_prod_singleton, Measure.prod_prod,
        ← show {z.2.1} ×ˢ {z.2.2} = {z.2} from Set.singleton_prod_singleton, Measure.prod_prod]
    have hP : Measurable[observedPast D u]
        (fun ω => L (Xq ω) {z.1} * (R (Xq ω) {z.2.1} * s.trialSideKernel D ω {z.2.2})) :=
      hL.mul (hR.mul (singleton_obs D u s hS.2 z.2.2))
    simpa only [he] using hP

private theorem side_integral_adapted {X : Type} (D : SKUpper.Trial) (u : SKUpper.Level)
    (S : SKSharp.Heat.Spine X) (hS : clocksLE u S) (F : SKSharp.Heat.Spine.SideOutcome D.N S → ℝ) :
    Measurable[Path.past D u] (fun ω : Path.Point D => ∫ z, F z ∂S.trialSideKernel D ω) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  have he (ω : Sample D) :
      (∫ z, F z ∂S.trialSideKernel D ω) = ∑ z, (S.trialSideKernel D ω {z}).toReal * F z :=
    integral_fintype Integrable.of_finite
  have hm : Measurable[observedPast D u] (fun ω => ∫ z, F z ∂S.trialSideKernel D ω) := by
    rw [show (fun ω => ∫ z, F z ∂S.trialSideKernel D ω) =
      fun ω => ∑ z, (S.trialSideKernel D ω {z}).toReal * F z from funext he]
    exact Finset.measurable_sum _ fun z _ =>
      (singleton_obs D u S hS z).ennreal_toReal.mul measurable_const
  exact hm.mono (obs_le_past D u) le_rfl

private theorem nodup_flatMap_of {α β : Type} (f : α → List β) :
    ∀ (l : List α), l.Pairwise (fun a b => ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) →
      (∀ a ∈ l, (f a).Nodup) → (l.flatMap f).Nodup
  | [], _, _ => by simp
  | a :: l, hp, hn => by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hn a List.mem_cons_self,
      nodup_flatMap_of f l (List.pairwise_cons.1 hp).2 fun b hb => hn b (List.mem_cons_of_mem _ hb),
      ?_⟩
    intro x hx y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hyb⟩ := hy
    exact fun hxy => (List.pairwise_cons.1 hp).1 b hb x hx y hyb hxy

private theorem jointPast_nodup {l : ℕ} (τ : Fin l → SKUpper.Level) :
    ((SKSharp.jointPast τ).flatMap fun z => [z.2.1, z.2.2]).Nodup := by
  unfold SKSharp.jointPast
  apply nodup_flatMap_of
  · rw [List.pairwise_ofFn]
    intro i j hij x hx y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
    have hne : i ≠ j := Fin.ne_of_lt hij
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hne]
  · intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    simp

private theorem sidePair_memLp_top (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : SKUpper.Level) (W : ℝ) (N : ℕ) :
    MemLp (SKSharp.Path.sidePair D q W N) ⊤ (SKSharp.Path.law D) := by
  have hm : Measurable (SKSharp.Path.sidePair D q W N) :=
    (SKSharp.Sides.side_known hN hρ q W N).mono (SKSharp.Path.pastLe hN hρ q) le_rfl
  refine MemLp.of_bound hm.aestronglyMeasurable ((2 / |W|) ^ N)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D q W N ω)]
  exact SKSharp.Path.sidePair_bound D q W N ω

private theorem diag_pair_eq (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : SKUpper.Level) (W : ℝ) (N : ℕ) :
    SKSharp.Heat.Sites.pairProjection D q q W N =ᵐ[SKSharp.Path.law D]
      SKSharp.Path.sidePair D q W N := by
  have h := SKSharp.Energy.pairProjection_eq_cut D hN hρ q q W N
  rw [min_self] at h
  have hsm : StronglyMeasurable[SKSharp.Path.past D q] (SKSharp.Path.sidePair D q W N) :=
    (SKSharp.Sides.side_known hN hρ q W N).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (SKSharp.Path.pastLe hN hρ q) hsm
    ((sidePair_memLp_top D hN hρ q W N).integrable le_top)] at h
  exact h

private theorem pointwise_bound {X : Type} {l : ℕ} (D : SKUpper.Trial)
    (S : SKSharp.Heat.Spine X)
    (hnd : (SKSharp.Heat.CompactShape.forestShapeLabels S.sideShape).Nodup)
    (ι : SKSharp.JointName l → X) (τ : Fin l → SKUpper.Level) (W : ℝ) (hW : 0 < W)
    (m a : ℕ) (hl : l ≤ m + 2)
    (sl : (j : Fin l) → SKSharp.Heat.Spine.SidePairSlot (τ j) (τ j) S)
    (hsl : ∀ j, (sl j).leftName = ι (some j, false) ∧ (sl j).rightName = ι (some j, true))
    (G : (SKSharp.JointName l → Configuration D.N) → ℝ)
    (hG : ∀ y, |G y| ≤ (2:ℝ) ^ (a * (m + 1) ^ 2) *
      ∏ j, (1 + |(overlap D.N (y (some j, false)) (y (some j, true))
        - expectedSelfOverlap D (τ j))| / W))
    (ω : SKUpper.Sample D) :
    (∫ e, |G (fun o => SKSharp.Heat.Spine.readSideName D S e (ι o))| ∂(S.trialSideKernel D ω)) ^ 2 ≤
      ((2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (2:ℝ) ^ (2 * (m + 2))) *
        (1 + ∑ j, ∫ e, |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| ^ (2 * (m + 2))
          ∂(S.trialSideKernel D ω)) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  have hbound : ∀ e : SKSharp.Heat.Spine.SideOutcome D.N S,
      |G (fun o => SKSharp.Heat.Spine.readSideName D S e (ι o))| ^ 2 ≤
        ((2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (2:ℝ) ^ (2 * (m + 2))) *
          (1 + ∑ j, |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| ^ (2 * (m + 2))) := by
    intro e
    have hx : ∀ j, |(overlap D.N (SKSharp.Heat.Spine.readSideName D S e (ι (some j, false)))
        (SKSharp.Heat.Spine.readSideName D S e (ι (some j, true))) - expectedSelfOverlap D (τ j))| / W
        = |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| := by
      intro j
      rw [SKSharp.Heat.Spine.SidePairSlot.charge_eq_names D (sl j) W e hnd, (hsl j).1, (hsl j).2,
        abs_div, abs_of_pos hW]
    have hb := hG (fun o => SKSharp.Heat.Spine.readSideName D S e (ι o))
    beta_reduce at hb
    simp only [hx] at hb
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : (∏ j, (1 + |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e|)) ^ 2 ≤
        (2:ℝ) ^ (2 * (m + 2)) * (1 + ∑ j, |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| ^
          (2 * (m + 2))) :=
      prod_sq_le_sum (fun j => |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e|)
        (fun j => abs_nonneg _) hl
    have hB : ((2:ℝ) ^ (a * (m + 1) ^ 2)) ^ 2 = (2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) := by
      rw [← pow_mul, mul_comm]
    have hB0 : (0:ℝ) ≤ (2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hB0
    have h4 : ((2:ℝ) ^ (a * (m + 1) ^ 2) * ∏ j, (1 + |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e|)) ^ 2
        = (2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (∏ j, (1 + |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e|)) ^ 2 := by
      rw [← hB]; ring
    nlinarith [h1, h3, h4]
  have hJ := SKSharp.Heat.Spine.trialSideRead_sq_le D S
    (fun e => |G (fun o => SKSharp.Heat.Spine.readSideName D S e (ι o))|) ω
  have hI := integral_mono (μ := S.trialSideKernel D ω) Integrable.of_finite Integrable.of_finite hbound
  have hcalc : ∫ e, ((2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (2:ℝ) ^ (2 * (m + 2))) *
      (1 + ∑ j, |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| ^ (2 * (m + 2)))
      ∂(S.trialSideKernel D ω) =
      ((2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (2:ℝ) ^ (2 * (m + 2))) *
        (1 + ∑ j, ∫ e, |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| ^ (2 * (m + 2))
          ∂(S.trialSideKernel D ω)) := by
    rw [integral_const_mul, integral_add (integrable_const _) Integrable.of_finite,
      integral_finsetSum _ (fun j _ => Integrable.of_finite), integral_const]
    simp
  calc (∫ e, |G (fun o => SKSharp.Heat.Spine.readSideName D S e (ι o))| ∂(S.trialSideKernel D ω)) ^ 2
      ≤ ∫ e, |G (fun o => SKSharp.Heat.Spine.readSideName D S e (ι o))| ^ 2 ∂(S.trialSideKernel D ω) := hJ
    _ ≤ _ := hI
    _ = _ := hcalc

private noncomputable def sideFun {l : ℕ} (D : SKUpper.Trial) (τ : Fin l → SKUpper.Level)
    (G : (SKSharp.JointName l → Configuration D.N) → ℝ) (ω : SKSharp.Path.Point D) : ℝ :=
  ∫ e, |G (fun o => SKSharp.Heat.Spine.readSideName D
      (SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)) e (Sum.inl o))|
    ∂((SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)).trialSideKernel D ω)

private theorem side_pointwise {l : ℕ} (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (lo : SKUpper.Level) (τ : Fin l → SKUpper.Level) (hτ : ∀ j, τ j ≤ lo)
    (W : ℝ) (hW : 0 < W) (m a k : ℕ) (hl : l ≤ m + 2) (hk : 2 * a + 4 ≤ k)
    (G : (SKSharp.JointName l → Configuration D.N) → ℝ)
    (hG : ∀ y, |G y| ≤ (2:ℝ) ^ (a * (m + 1) ^ 2) *
      ∏ j, (1 + |(overlap D.N (y (some j, false)) (y (some j, true))
        - expectedSelfOverlap D (τ j))| / W)) :
    StronglyMeasurable[SKSharp.Path.past D lo] (sideFun D τ G) ∧
    MemLp (sideFun D τ G) ⊤ (SKSharp.Path.law D) ∧
    0 ≤ᵐ[SKSharp.Path.law D] sideFun D τ G ∧
    ∀ᵐ ω ∂SKSharp.Path.law D, (sideFun D τ G ω) ^ 2 ≤ SKSharp.Sides.price m k *
      (1 + ∑ j, SKSharp.Path.sidePair D (τ j) W (2 * (m + 2)) ω) := by
  classical
  have hnd : (SKSharp.Heat.CompactShape.forestShapeLabels
      (SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)).sideShape).Nodup := by
    rw [sideLabels_comb]
    exact Multiset.coe_nodup.2 (jointPast_nodup τ)
  have hmem : ∀ j : Fin l, ((τ j, Sum.inl (some j, false), Sum.inl (some j, true)) :
      SKSharp.Heat.ClockLevel × SKSharp.Heat.MarkedNames.Name (SKSharp.JointName l) ×
        SKSharp.Heat.MarkedNames.Name (SKSharp.JointName l)) ∈ SKSharp.jointPast τ := by
    intro j
    unfold SKSharp.jointPast
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  have hne : ∀ j : Fin l, (Sum.inl (some j, false) : SKSharp.Heat.MarkedNames.Name
      (SKSharp.JointName l)) ≠ Sum.inl (some j, true) := fun j h => by simp at h
  choose sl hsl using fun j => pairSlot_exists (SKSharp.jointPast τ) _ (hmem j) (hne j)
  have hsl' : ∀ j, (sl j).leftName = Sum.inl (some j, false) ∧
      (sl j).rightName = Sum.inl (some j, true) := fun j => hsl j
  have hclo : clocksLE lo (SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)) := by
    refine clocksLE_comb lo _ ?_
    intro e he
    unfold SKSharp.jointPast at he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact hτ j
  have hmeas : Measurable[SKSharp.Path.past D lo] (sideFun D τ G) :=
    side_integral_adapted D lo _ hclo
      (fun e => |G (fun o => SKSharp.Heat.Spine.readSideName D
        (SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)) e (Sum.inl o))|)
  have hmarg : ∀ᵐ ω : SKSharp.Path.Point D ∂SKSharp.Path.law D, ∀ j : Fin l,
      ∫ e, |SKSharp.Heat.Spine.SidePairSlot.charge D (sl j) W e| ^ (2 * (m + 2)) ∂
        ((SKSharp.Heat.Placement.comb (SKSharp.jointPast τ)).trialSideKernel D ω) =
        SKSharp.Path.sidePair D (τ j) W (2 * (m + 2)) ω := by
    rw [ae_all_iff]
    intro j
    exact (SKSharp.Heat.Spine.SidePairSlot.charge_marginal D hN hρ (sl j) W (2 * (m + 2))).trans
      (diag_pair_eq D hN hρ (τ j) W (2 * (m + 2)))
  have hsq : ∀ᵐ ω ∂SKSharp.Path.law D, (sideFun D τ G ω) ^ 2 ≤
      ((2:ℝ) ^ (2 * (a * (m + 1) ^ 2)) * (2:ℝ) ^ (2 * (m + 2))) *
        (1 + ∑ j, SKSharp.Path.sidePair D (τ j) W (2 * (m + 2)) ω) := by
    filter_upwards [hmarg] with ω hω
    have hpt := pointwise_bound D _ hnd Sum.inl τ W hW m a hl sl hsl' G hG ω
    rw [Finset.sum_congr rfl (fun j _ => hω j)] at hpt
    exact hpt
  have hC := exponent_bound a m k hk
  have hsq' : ∀ᵐ ω ∂SKSharp.Path.law D, (sideFun D τ G ω) ^ 2 ≤ SKSharp.Sides.price m k *
      (1 + ∑ j, SKSharp.Path.sidePair D (τ j) W (2 * (m + 2)) ω) := by
    filter_upwards [hsq] with ω hω
    refine hω.trans (mul_le_mul_of_nonneg_right hC ?_)
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => SKSharp.Path.sidePair_nonneg D (τ j) W _ ω)
  have hB : ∀ᵐ ω ∂SKSharp.Path.law D, ‖sideFun D τ G ω‖ ≤
      Real.sqrt (SKSharp.Sides.price m k * (1 + ∑ j : Fin l, (2 / |W|) ^ (2 * (m + 2)))) := by
    filter_upwards [hsq'] with ω hω
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    refine hω.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have hs : ∑ j, SKSharp.Path.sidePair D (τ j) W (2 * (m + 2)) ω ≤
          ∑ j : Fin l, (2 / |W|) ^ (2 * (m + 2)) :=
        Finset.sum_le_sum fun j _ => SKSharp.Path.sidePair_bound D (τ j) W _ ω
      linarith
    · exact (SKSharp.Sides.price_pos m k).le
  refine ⟨hmeas.stronglyMeasurable, ?_, ?_, hsq'⟩
  · exact MemLp.of_bound (hmeas.mono (SKSharp.Path.pastLe hN hρ lo) le_rfl).aestronglyMeasurable _ hB
  · exact Filter.Eventually.of_forall fun ω => integral_nonneg fun e => abs_nonneg _

private theorem width_pos (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    0 < SKSharp.UpperFlank.width (SKSharp.radius D.N) (D.ρ / SKUpper.hardStart D.N) := by
  have hN0 : (0:ℕ) < D.N := by omega
  have hr : 0 < SKSharp.radius D.N := SKSharp.radius_pos hN0
  have hH0 : 0 < SKUpper.hardStart D.N := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN0) _) 2
  have hA0 : 0 < D.ρ / SKUpper.hardStart D.N := div_pos hρ hH0
  unfold SKSharp.UpperFlank.width
  exact mul_pos hr (Real.rpow_pos_of_pos hA0 _)

public theorem ShortShiftDom : SKSharp.ShortShiftDomStatement := by
  intro Z _ s a
  filter_upwards [Filter.eventually_ge_atTop (2 * a + 4)] with k hk
  refine Filter.Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hL
  have hN : 2 ≤ x.D.N := by
    rw [f.size]
    have := f.hm
    omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hW : 0 < x.W := width_pos x.D hN hρ
  have hl : u.len w ≤ w.length + 2 := by
    simp only [SKSharp.ShortRun.len, SKSharp.ShortRun.seed]
    split_ifs <;> omega
  obtain ⟨hMarks, hStage, -, -, hTwig, -⟩ := hL
  change u.SideDom f w k
  simp only [SKSharp.ShortRun.SideDom]
  filter_upwards [hTwig, hMarks.2.2.2.2, hStage.2.2] with z hz hm hs
  have hτ : ∀ j, u.past w z j ≤ u.lo w z := fun j => (hm.2.2 j).trans hs.2.1.le
  obtain ⟨-, hb, -⟩ := hz
  exact side_pointwise x.D hN hρ (u.lo w z) (u.past w z) hτ x.W hW w.length a k hl hk
    (u.centered f w z) hb

end SKSharp.Short.Proofs
