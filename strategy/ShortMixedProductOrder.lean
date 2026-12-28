module
public import WeakClock
public import ShortMixedGridReadout
public import SitesNative
public import SitesRun

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal

set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O] {n : ℕ}

def gatedProductRun (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (F : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels) (q : Level)
    (gs : List (ClockGate (Name O))) (T : CompactTree (Name O)) (xs : List (Name O)) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 xs (fun U =>
    clockGateProduct (hardClockGate q) gs U * (scalarFactor Q D.profile.val L A U * productMoment D ht F A U))

omit [Fintype O] in
theorem gatedProductRun_clipped (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (F : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels) (q : Level)
    (gs : List (ClockGate (Name O))) (T : CompactTree (Name O)) (ho : T.orderedForks) (xs : List (Name O)) :
    gatedProductRun D ht Q F L A q gs T xs =
      T.run (.ofFree D.s (freeMeasure D)) 0 xs (fun U => clockGateProduct (hardClockGate q) gs U *
        (scalarFactor Q D.profile.val L A U * clippedProductMoment D ht D.profile.val F A U)) := by
  unfold gatedProductRun
  apply run_congr (keep := fun _ => False) _ (fun _ _ => id) 0 _ ho
  intro U hU _ _
  rw [clippedProductMoment_eq D ht F A U (forward 0 U (Deletion.from_strict hU))]

theorem gatedProductRun_perm (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ r, freeMeasure D {r}=0)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Labels)
    (q : Level) (hq₀ : 0 < q) (hq₁ : q < 1) (gs : List (ClockGate (Name O)))
    (hgs : ∀ g∈gs, g.1∈active A ∧ g.2.1∈active A)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hT : T.labels=(active (O := O) ∅).val)
    {xs ys : List (Name O)} (hxs : (↑xs : Multiset (Name O)) = (↑(tags (marks (O := O)) A) : Multiset (Name O)))
    (hxy : xs.Perm ys) :
    let Q := ofTrial D hn hρ clock
    gatedProductRun D hρ.1 Q G L A q gs T xs = gatedProductRun D hρ.1 Q G L A q gs T ys := by
  intro Q
  let μ := D.profile.val
  let s := D.s
  let S : Finset ClockLevel := insert q (insert 0 (insert 1 T.forkNodes))
  have h0 : 0 ∈ S := by simp [S]
  have h1 : 1 ∈ S := by simp [S]
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite μ s
  let R := FRSB.preservingRound S
  let profiles := FRSB.preservingMeasure μ S
  let grid k := GridLaw.preserving μ s Q.floor_range D.profile.property (hν 0) (hν 1) S h0 h1 k
  have hS (k : ℕ) : T.forkNodes ⊆ (grid k).nodes := by
    intro z hz
    apply GridLaw.mem_preservingNodes S h0 h1 k
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
  have hEmb (k : ℕ) : ∃ U : GridTree (Name O) ((grid k).steps+2), U.compact (grid k).clock = T := by
    obtain ⟨U,hU⟩ := CompactTree.GridNodes.embed_root (grid k).toGridNodes T (hS k) ho
    refine ⟨cast (congrArg (GridTree (Name O)) (grid k).steps_add_two.symm) U,?_⟩
    exact (GridTree.compact_cast (grid k).clock (grid k).steps_add_two.symm U).trans hU
  choose B hB using hEmb
  have hμ : Tendsto profiles atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  let F := productEndpointTests D hρ.1 Q hμ G hC hG L hL A
  let K := cumulantBound A*(C*2^A.card)
  have hK : 0 ≤ K := mul_nonneg (by unfold cumulantBound; positivity) (by positivity)
  have hb (P : Paper.ParisiMeasure) (U : CompactTree (Name O)) :
      ‖scalarFactor Q P L A U*clippedProductMoment D hρ.1 P G A U‖ ≤ K := by
    rw [norm_mul]
    refine mul_le_mul ?_ (clippedProductMoment_bound D hρ.1 P G hC hG A U) (norm_nonneg _) ?_
    · rw [Real.norm_eq_abs]
      exact abs_scalarFactor Q P L hL A U
    · unfold cumulantBound
      positivity
  have hm : TreeTestMeasurable (fun (_ : Unit) => F.limit) := fun t =>
    (((scalar_admissible Q μ L hL A).meas t).mul
      ((clippedProductMoment_admissible D hρ.1 μ G hC hG A).meas t)).comp measurable_snd
  let f (k : ℕ) (U : Signed.Tree (Name O) ((grid k).steps+2)) :=
    finiteClockGateProduct (grid k) q gs U *
      (cumulant ((Q.schedule (grid k)).scalarMoment L U) A *
        finiteProductMoment D hN Q (grid k) G A U)
  have hf (k : ℕ) (U : GridTree (Name O) ((grid k).steps+2)) (hU : U.expLabels = ↑xs+(B k).expLabels) :
      f k U.expand = clockGateProduct (hardClockGate q) gs (U.compact (grid k).clock)*F.grid k (U.compact (grid k).clock) := by
    have hL' : (B k).expLabels = (active (O := O) ∅).val := by
      change Signed.labels ((grid k).steps+2) (B k).expand = _
      rw [← GridTree.labels_compact (grid k).clock (B k),hB k,hT]
    have hv : valid ((grid k).steps+2) A U.expand := by
      change U.expLabels = (active A).val
      rw [hU,hxs,hL']
      exact tags_labels A
    exact grid_clippedProductPayoff D hn hN hρ clock (grid k) rfl G L A q gs U hv hgs
  rw [gatedProductRun_clipped D hρ.1 Q G L A q gs T ho xs,gatedProductRun_clipped D hρ.1 Q G L A q gs T ho ys]
  exact F.run_perm_clockGate_of_grid hν R (FRSB.measurable_preservingRound S) (FRSB.tendsto_preservingRound S)
    s q hq₀ hq₁ hxy gs T hK (fun k U => hb (profiles k) U) (fun U => hb μ U) hm grid (fun _ => rfl) B hB f hf

end
end SKSharp.Heat.Sites
