module
public import SX.Short.Statements.OrderedFresh

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.Placement
  SKSharp.Heat.Sites SKSharp.Heat.Cubic

namespace SKSharp.Short.Proofs

private noncomputable def fixedCostMid (x y : Level) : Level :=
  ⟨((x : ℝ) + (y : ℝ)) / 2,
    ⟨by have := x.2.1; have := y.2.1; linarith,
     by have := x.2.2; have := y.2.2; linarith⟩⟩

private theorem fixedCostMid_left {x y : Level} (h : x < y) : x < fixedCostMid x y := by
  change (x : ℝ) < ((x : ℝ) + (y : ℝ)) / 2
  have hx : (x : ℝ) < (y : ℝ) := h
  linarith

private theorem fixedCostMid_right {x y : Level} (h : x < y) : fixedCostMid x y < y := by
  change ((x : ℝ) + (y : ℝ)) / 2 < (y : ℝ)
  have hx : (x : ℝ) < (y : ℝ) := h
  linarith

mutual
  private noncomputable def fixedCostOrderTree {X : Type} : (T : CompactTree X) → Level → Level → Times
    | .leaf _, _, _ => fun _ => 0
    | .fork p cs, lo, hi => fun q =>
        if q = p then fixedCostMid lo hi
        else fixedCostOrderForest cs (fixedCostMid lo hi) hi q

  private noncomputable def fixedCostOrderForest {X : Type} : (cs : CompactForest X) → Level → Level → Times
    | .nil, _, _ => fun _ => 0
    | .cons T ts, lo, hi => fun q =>
        if q ∈ T.forkNodes then fixedCostOrderTree T lo hi q
        else fixedCostOrderForest ts lo hi q
end

mutual
  private theorem fixedCostOrderTree_spec {X : Type} (T : CompactTree X) :
      ∀ lo hi : Level, lo < hi → (T.windowForks univ).Nodup →
        StrictAt lo (T.retimeClocks (fixedCostOrderTree T lo hi)) ∧
          ∀ q ∈ T.forkNodes, fixedCostOrderTree T lo hi q < hi := by
    intro lo hi hlo hN
    cases T with
    | leaf A =>
      constructor
      · simp [CompactTree.retimeClocks]
      · intro q hq
        simp [CompactTree.forkNodes] at hq
    | fork p cs =>
      have hForkN : (p ::ₘ cs.windowForks univ).Nodup := by
        simpa [CompactTree.windowForks] using hN
      have hpFresh : p ∉ cs.windowForks univ := (Multiset.nodup_cons.mp hForkN).1
      have hNcs : (cs.windowForks univ).Nodup := (Multiset.nodup_cons.mp hForkN).2
      have hmlo : lo < fixedCostMid lo hi := fixedCostMid_left hlo
      have hmhi : fixedCostMid lo hi < hi := fixedCostMid_right hlo
      have hcs := fixedCostOrderForest_spec cs (fixedCostMid lo hi) hi hmhi hNcs
      have hCsEq : cs.retimeClocks (fixedCostOrderTree (.fork p cs) lo hi) =
          cs.retimeClocks (fixedCostOrderForest cs (fixedCostMid lo hi) hi) := by
        apply CompactForest.retime_congr_forkNodes
        intro q hq
        have hqp : q ≠ p := by
          intro he
          subst q
          exact hpFresh ((cs.mem_windowForks univ p).2 ⟨Set.mem_univ _, hq⟩)
        simp [fixedCostOrderTree, hqp]
      have htree : (CompactTree.fork p cs).retimeClocks
          (fixedCostOrderTree (.fork p cs) lo hi) =
          .fork (fixedCostMid lo hi) (cs.retimeClocks (fixedCostOrderForest cs (fixedCostMid lo hi) hi)) := by
        simp only [CompactTree.retimeClocks]
        congr 1
        · simp [fixedCostOrderTree]
      constructor
      · rw [htree, Placement.strict_fork]
        exact ⟨hmlo, hcs.1⟩
      · intro q hq
        simp only [CompactTree.forkNodes, Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · simpa [fixedCostOrderTree] using hmhi
        · have hqp : q ≠ p := by
            intro he
            subst q
            exact hpFresh ((cs.mem_windowForks univ p).2 ⟨Set.mem_univ _, hq⟩)
          have hEq : fixedCostOrderTree (.fork p cs) lo hi q =
              fixedCostOrderForest cs (fixedCostMid lo hi) hi q := by
            have hqp : q ≠ p := by
              intro he
              subst q
              exact hpFresh ((cs.mem_windowForks univ p).2 ⟨Set.mem_univ _, hq⟩)
            simp [fixedCostOrderTree, hqp]
          rw [hEq]
          exact hcs.2 q hq
  termination_by structural T

  private theorem fixedCostOrderForest_spec {X : Type} (cs : CompactForest X) :
      ∀ lo hi : Level, lo < hi → (cs.windowForks univ).Nodup →
        CompactTree.orderedForest lo (cs.retimeClocks (fixedCostOrderForest cs lo hi)) ∧
          ∀ q ∈ CompactTree.forestForkNodes cs, fixedCostOrderForest cs lo hi q < hi := by
    intro lo hi hlo hN
    cases cs with
    | nil =>
      constructor
      · simp [CompactForest.retimeClocks, CompactTree.orderedForest]
      · intro q hq
        simp [CompactTree.forestForkNodes] at hq
    | cons T ts =>
      have hNadd : (T.windowForks univ + ts.windowForks univ).Nodup := by
        simpa [CompactForest.windowForks] using hN
      have hparts := Multiset.nodup_add.mp hNadd
      have hT := fixedCostOrderTree_spec T lo hi hlo hparts.1
      have hts := fixedCostOrderForest_spec ts lo hi hlo hparts.2.1
      have hTmem (q : Level) (hq : q ∈ T.forkNodes) : q ∈ T.windowForks univ :=
        (T.mem_windowForks univ q).2 ⟨Set.mem_univ _, hq⟩
      have htsmem (q : Level) (hq : q ∈ CompactTree.forestForkNodes ts) :
          q ∈ ts.windowForks univ := (ts.mem_windowForks univ q).2 ⟨Set.mem_univ _, hq⟩
      have hdisj : Disjoint (T.windowForks univ) (ts.windowForks univ) := hparts.2.2
      have hTreeEq : T.retimeClocks (fixedCostOrderForest (.cons T ts) lo hi) =
          T.retimeClocks (fixedCostOrderTree T lo hi) := by
        apply T.retime_congr_forkNodes
        intro q hq
        simp [fixedCostOrderForest, hq]
      have hTailEq : ts.retimeClocks (fixedCostOrderForest (.cons T ts) lo hi) =
          ts.retimeClocks (fixedCostOrderForest ts lo hi) := by
        apply CompactForest.retime_congr_forkNodes
        intro q hq
        have hqnot : q ∉ T.forkNodes := by
          intro hqT
          exact (Multiset.disjoint_left.mp hdisj (hTmem q hqT) (htsmem q hq))
        simp [fixedCostOrderForest, hqnot]
      constructor
      · rw [CompactForest.retimeClocks, Placement.ordered_cons, hTreeEq, hTailEq]
        exact ⟨hT.1, hts.1⟩
      · intro q hq
        simp only [CompactTree.forestForkNodes, Finset.mem_union] at hq
        rcases hq with hqT | hqts
        · have hEq : fixedCostOrderForest (.cons T ts) lo hi q = fixedCostOrderTree T lo hi q := by
            simp [fixedCostOrderForest, hqT]
          rw [hEq]
          exact hT.2 q hqT
        · have hqnot : q ∉ T.forkNodes := by
            intro hqT
            exact (Multiset.disjoint_left.mp hdisj (hTmem q hqT) (htsmem q hqts))
          have hEq : fixedCostOrderForest (.cons T ts) lo hi q =
              fixedCostOrderForest ts lo hi q := by
            simp [fixedCostOrderForest, hqnot]
          rw [hEq]
          exact hts.2 q hqts
  termination_by structural cs
end

private theorem fixedCost_exists_ordering {X : Type} (T : CompactTree X)
    (hN : (T.windowForks univ).Nodup) : ∃ σ : Times, StrictAt 0 (T.retimeClocks σ) := by
  exact ⟨fixedCostOrderTree T 0 1,
    (fixedCostOrderTree_spec T 0 1 (by norm_num) hN).1⟩

private theorem fixedCost_moved_exists {a : ℕ} (c : ShortOrderedChart a)
    (R : ShortOrderedRoute) (hFresh : c.allFresh R) : Nonempty (c.Moved R) := by
  obtain ⟨ha, hR, hLive, hFreshSlots⟩ := hFresh
  have hBaseN : ((jointTree (![c.q], c.p)).windowForks univ).Nodup := by
    rw [jointTree, Placement.comb_clocks]
    rw [Multiset.add_comm, Multiset.cons_add, zero_add]
    exact c.panel.unique
  have hRouteN : (R.tree.windowForks univ).Nodup :=
    Placement.route_unique_clocks c.panel.fresh hR hBaseN
  obtain ⟨τ, hτ⟩ := fixedCost_exists_ordering R.tree hRouteN
  have hzero : (0 : Level) ∉ R.tree.forkNodes := by
    intro hz
    rcases (Placement.route_has_slot hR 0).mp hz with hslot | hbase
    · have hn := Placement.freeSlots_disjoint c.panel.fresh hR hslot
      exact hn (Finset.mem_insert_self _ _)
    · exact c.panel.root hbase
  let σ : Times := Function.update τ 0 0
  have hretime : R.tree.retimeClocks σ = R.tree.retimeClocks τ := by
    apply R.tree.retime_congr_forkNodes
    intro q hq
    by_cases he : q = (0 : Level)
    · subst q
      exact (hzero hq).elim
    · exact Function.update_of_ne he _ _
  have hstrict : StrictAt (σ 0) (R.tree.retimeClocks σ) := by
    simp only [σ, Function.update_self]
    rw [hretime]
    exact hτ
  obtain ⟨S, m, T, hf⟩ := c.panel.frame hR (σ := σ) hstrict
  exact ⟨⟨m, S, T, hf⟩⟩

public theorem ShortOrderedFixedCost : SKSharp.ShortOrderedFixedCostStatement := by
  intro st s n d k hGood hRise hEnergy a c R hFresh
  obtain ⟨f⟩ := fixedCost_moved_exists c R hFresh
  let _ : IsFiniteMeasure d.χ := hGood.geom.finite
  have hH : 0 ≤ d.H := by
    have hsweep := hGood.geom.sweep (0 : Level)
    exact le_trans (measureReal_nonneg) hsweep
  have haeLt : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    ae_mono d.pair.history.dominated (d.pair.actual.pair.mono fun z hz => hz.1)
  have haeLe : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 := haeLt.mono fun z hz => hz.le
  have hRiseSlots := hRise c R hFresh f
  have hEnergySlots := hEnergy c R hFresh f
  refine (SlotsAE.and R.freeSlots id hRiseSlots hEnergySlots).mono R.freeSlots id ?_
  intro σ hσ
  obtain ⟨hRσ, hEσ⟩ := hσ
  obtain ⟨hδint, hδrise⟩ := hRσ
  obtain ⟨F, hFmono, hFend, hEnergyRise⟩ := hEσ
  obtain ⟨hFint, hFbound⟩ := st d.χ d.H hH haeLe hGood.geom.sweep F hFmono
  let C : ℝ := (k : ℝ)^2 * d.H
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hH
  have hδdom : ∀ᵐ z ∂d.χ,
      |d.delta c R (Finset.range a) Prod.fst z σ| ≤
        C * (F z.1 - F z.2) := by
    filter_upwards [hδrise, hEnergyRise] with z hz hr
    dsimp only [C]
    calc
      |d.delta c R (Finset.range a) Prod.fst z σ|
          ≤ (k : ℝ)^2 * d.H * d.rise f z σ := hz
      _ ≤ (k : ℝ)^2 * d.H * (F z.1 - F z.2) :=
        mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg _) hH)
  have hDomInt : Integrable
      (fun z => C * (F z.1 - F z.2)) d.χ := hFint.const_mul C
  have hAbsBound :
      (∫ z, |d.delta c R (Finset.range a) Prod.fst z σ| ∂d.χ) ≤
        C * (∫ z, F z.1 - F z.2 ∂d.χ) := by
    calc
      (∫ z, |d.delta c R (Finset.range a) Prod.fst z σ| ∂d.χ)
          ≤ ∫ z, C * (F z.1 - F z.2) ∂d.χ :=
            integral_mono_ae hδint.abs hDomInt hδdom
      _ = C * (∫ z, F z.1 - F z.2 ∂d.χ) := integral_const_mul C _
  have hHsqC : 0 ≤ C * d.H := mul_nonneg hC hH
  have hFinal :
      (∫ z, |d.delta c R (Finset.range a) Prod.fst z σ| ∂d.χ) ≤
        (k : ℝ)^3 * d.H^2 * d.envelope R (Finset.range a) 0 σ := by
    calc
      _ ≤ C * (∫ z, F z.1 - F z.2 ∂d.χ) := hAbsBound
      _ ≤ C * (d.H * (F 1 - F 0)) := mul_le_mul_of_nonneg_left hFbound hC
      _ ≤ C * (d.H * ((k : ℝ) * d.envelope R (Finset.range a) 0 σ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hFend hH) hC
      _ = (k : ℝ)^3 * d.H^2 * d.envelope R (Finset.range a) 0 σ := by
        dsimp [C]
        ring
  change Integrable (fun z => d.delta c R (Finset.range a) Prod.fst z σ) d.χ ∧
      UpperFlank.listAbs d.χ (fun z => d.delta c R (Finset.range a) Prod.fst z σ) ≤
        (k : ℝ)^3 * d.H^2 * d.envelope R (Finset.range a) 0 σ
  exact ⟨hδint, hFinal⟩

end SKSharp.Short.Proofs
