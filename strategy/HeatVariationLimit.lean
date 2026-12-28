module
public import HeatMomentExpansion

@[expose] public section

open Set MeasureTheory Filter
open Multiset
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section

open Signed CompactShape Cavity

variable {X : Type}

def CompactTree.parity (T : CompactTree X) : ℝ := (-1:ℝ)^T.leafCount

def CompactTree.variation (w : CompactWeights) (l : List X) (T : CompactTree X) (F : CompactTree X → ℝ) : ℝ :=
  T.parity * T.run w 0 l (fun u => u.parity*F u)

theorem GridTree.parity_compact (q : ℕ → ClockLevel) {h : ℕ} (T : GridTree X h) :
    parity h T.expand = (T.compact q).parity := congrArg ((-1:ℝ)^·) (GridTree.leaves_compact q T)

theorem GridTree.variation_compact (G : GridLaw) (l : List X) (T : GridTree X (G.steps+2))
    (f : Tree X (G.steps+2) → ℝ) (F : CompactTree X → ℝ)
    (hf : ∀ U : GridTree X (G.steps+2), GridTree.expLabels U = (↑l : Multiset X)+GridTree.expLabels T →
      f U.expand = F (U.compact G.clock)) :
    variationSum G.mass (G.steps+2) (G.mass (G.steps+2)) l T.expand f =
      (T.compact G.clock).variation G.weight l F := by
  unfold variationSum turn CompactTree.variation
  rw [GridTree.parity_compact G.clock T,← GridTree.run_expand]
  congr 1
  have h₀ : G.compactGrid.lower (G.steps+2) = 0 := by
    change G.clock (min (G.steps+2+1) G.height) = 0
    rw [G.steps_add_two,min_eq_right (by omega),G.clock_height]
  have h := GridTree.run_compact G.compactGrid l T G.steps_add_two.le (fun U => U.parity*F U)
  change GridTree.run G.mass l T (fun U => (U.compact G.clock).parity*F (U.compact G.clock)) =
    CompactTree.run G.weight (G.compactGrid.lower (G.steps+2)) l (T.compact G.clock) (fun U => U.parity*F U) at h
  rw [h₀] at h
  rw [← h]
  apply GridTree.run_labels
  intro U hU
  rw [GridTree.parity_compact G.clock U,hf U hU]

namespace CompactShape

mutual
  def shapeLeafCount : CompactShape X → ℕ
    | .leaf _ => 1
    | .fork ts => forestShapeLeafCount ts
  def forestShapeLeafCount : CompactForestShape X → ℕ
    | .nil => 0
    | .cons t ts => shapeLeafCount t + forestShapeLeafCount ts
end

mutual
  theorem leafCount_realize (t : CompactShape X) (p : clocks t) :
      (realize t p).leafCount = shapeLeafCount t := by
    cases t with
    | leaf => rfl
    | fork ts => exact leafCount_realizeForest ts p.2
  theorem leafCount_realizeForest (ts : CompactForestShape X) (p : forestClocks ts) :
      (realizeForest ts p).leafCount = forestShapeLeafCount ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      unfold realizeForest CompactForest.leafCount forestShapeLeafCount
      rw [leafCount_realize,leafCount_realizeForest]
end

theorem parity_realize (t : CompactShape X) (q : clocks t) :
    (realize t q).parity = (-1:ℝ)^shapeLeafCount t := by
  rw [CompactTree.parity,leafCount_realize]

end CompactShape

namespace TreeTests

variable {K : Type*} {l : Filter K} [l.IsCountablyGenerated]

def withParity (F : TreeTests l X) : TreeTests l X where
  grid k t := t.parity*F.grid k t
  limit t := t.parity*F.limit t
  measurable k t := by
    simp_rw [parity_realize]
    exact (F.measurable k t).const_mul _
  bounded m := by
    obtain ⟨C,hC,h⟩ := F.bounded m
    refine ⟨C,hC,fun k t ht => ?_⟩
    simpa [norm_mul,CompactTree.parity] using h k t ht
  converge t q Q h := by
    simp_rw [parity_realize]
    exact (F.converge t h).const_mul _

theorem variation_converge (F : TreeTests l X) {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hν : ∀ p, ν {p} = 0) (round : K → ClockLevel → ClockLevel) (hR : ∀ k, Measurable (round k))
    (hRt : ∀ q, Tendsto (fun k => round k q) l (𝓝 q)) (s : ℝ) (xs : List X) (T : CompactTree X) :
    Tendsto (fun k => T.variation (.ofFree s (ν.map (round k))) xs (F.grid k)) l
      (𝓝 (T.variation (.ofFree s ν) xs F.limit)) := by
  have hq : clockTendsto l (shapeOf T).1 (fun _ => (shapeOf T).2) (shapeOf T).2 :=
    (clockTendsto_iff _ _ _).mpr tendsto_const_nhds
  have h := F.withParity.run_converge hν round hR hRt s 0 xs (shapeOf T).1 hq
  simp only [realize_shapeOf] at h
  exact h.const_mul T.parity

end TreeTests
end
end SKSharp.Heat
