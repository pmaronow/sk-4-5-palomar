module
public import HeatGridApprox
public import HeatGridSupported
public import KClockGateLimit

@[expose] public section

open Filter MeasureTheory Set QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem GridTree.signed_run_compact_support (G : GridLaw) (xs : List X) (T : GridTree X (G.steps+2))
    (f : Signed.Tree X (G.steps+2) → ℝ) (F : CompactTree X → ℝ)
    (hf : ∀ U : GridTree X (G.steps+2), U.expLabels = (↑xs : Multiset X)+T.expLabels →
      f U.expand = F (U.compact G.clock)) :
    Signed.many G.mass (G.steps+2) (G.mass (G.steps+2)) xs T.expand f =
      (T.compact G.clock).run G.weight 0 xs F := by
  rw [← GridTree.run_expand]
  have h₀ : G.compactGrid.lower (G.steps+2) = 0 := by
    change G.clock (min (G.steps+2+1) G.height) = 0
    rw [G.steps_add_two,min_eq_right (by omega),G.clock_height]
  have h := GridTree.run_compact G.compactGrid xs T G.steps_add_two.le F
  change GridTree.run G.mass xs T (fun U => F (U.compact G.clock)) =
    (T.compact G.clock).run G.weight (G.compactGrid.lower (G.steps+2)) xs F at h
  rw [h₀] at h
  rw [← h]
  exact GridTree.run_labels G.mass xs T _ _ hf

theorem GridTree.run_perm_compact_support (G : GridLaw) {xs ys : List X} (hxy : xs.Perm ys)
    (T : GridTree X (G.steps+2)) (f : Signed.Tree X (G.steps+2) → ℝ) (F : CompactTree X → ℝ)
    (hf : ∀ U : GridTree X (G.steps+2), U.expLabels = (↑xs : Multiset X)+T.expLabels →
      f U.expand = F (U.compact G.clock)) :
    (T.compact G.clock).run G.weight 0 xs F = (T.compact G.clock).run G.weight 0 ys F := by
  have hL : (↑xs : Multiset X) = (↑ys : Multiset X) := Multiset.coe_eq_coe.mpr hxy
  have hf' (U : GridTree X (G.steps+2)) (hU : U.expLabels = (↑ys : Multiset X)+T.expLabels) :
      f U.expand = F (U.compact G.clock) := hf U (by rwa [hL])
  rw [← T.signed_run_compact_support G xs f F hf,← T.signed_run_compact_support G ys f F hf']
  exact Signed.permute G.mass (G.steps+2) (G.mass (G.steps+2)) hxy T.expand f

theorem TreeTests.run_perm_clockGate_of_grid {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (F : TreeTests atTop X) (hν : ∀ r, ν {r}=0) (round : ℕ → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ r, Tendsto (fun k => round k r) atTop (𝓝 r))
    (s : ℝ) (q : ClockLevel) (hq₀ : 0 < q) (hq₁ : q < 1)
    {xs ys : List X} (hxy : xs.Perm ys) (gs : List (ClockGate X)) (T : CompactTree X)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ k U, ‖F.grid k U‖ ≤ C) (hFlim : ∀ U, ‖F.limit U‖ ≤ C)
    (hm : TreeTestMeasurable (fun _ : Unit => F.limit))
    (G : ℕ → GridLaw) (hWeights : ∀ k, (G k).weight = .ofFree s (ν.map (round k)))
    (B : (k : ℕ) → GridTree X ((G k).steps+2)) (hB : ∀ k, (B k).compact (G k).clock = T)
    (f : (k : ℕ) → Signed.Tree X ((G k).steps+2) → ℝ)
    (hf : ∀ k (U : GridTree X ((G k).steps+2)), U.expLabels = (↑xs : Multiset X)+(B k).expLabels →
      f k U.expand =
        clockGateProduct (hardClockGate q) gs (U.compact (G k).clock)*F.grid k (U.compact (G k).clock)) :
    T.run (.ofFree s ν) 0 xs (fun U => clockGateProduct (hardClockGate q) gs U*F.limit U) =
      T.run (.ofFree s ν) 0 ys (fun U => clockGateProduct (hardClockGate q) gs U*F.limit U) := by
  apply tendsto_nhds_unique (F.run_clockGate_converge hν round hr hrlim s 0 q hq₀ hq₁ xs gs T hC hF hFlim hm)
  apply (F.run_clockGate_converge hν round hr hrlim s 0 q hq₀ hq₁ ys gs T hC hF hFlim hm).congr'
  apply Filter.Eventually.of_forall
  intro k
  have he := GridTree.run_perm_compact_support (G k) hxy (B k) (f k)
    (fun U => clockGateProduct (hardClockGate q) gs U*F.grid k U) (hf k)
  rw [hB k,hWeights k] at he
  exact he.symm

end
end SKSharp.Heat
