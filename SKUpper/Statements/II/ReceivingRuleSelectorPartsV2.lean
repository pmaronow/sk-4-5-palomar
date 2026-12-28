module
public import SKUpper.Statements.II.ReceivingRuleSelectorParts
public import SKUpper.Marked.ChronologyV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper

def ReceivingRuleExteriorSelectorV2Statement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I : Type) [MeasurableSpace I]
    (μ π : Measure I) [IsFiniteMeasure μ],
    ∀ (C b₀ : ℝ), 0 ≤ C → μ ≤ ENNReal.ofReal C • π →
    ∀ (S : Set (I × ℝ)) (k : I → ℝ → ℝ), RankCoefficientOn D S k b₀ →
    ∀ (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ),
      let G := B.prefixLengthsV2
      (∀ h ∈ rankCells u, ∀ b < G.count u h j,
        MeasurableSet {i | G.exterior u h j i = some b} ∧
        MeasurableSet {w | G.rank u h j w = some b}) →
      let Z := fun h => μ.withDensity (fun i => ENNReal.ofReal |rankContrast D.s k u h i|)
      let ix := (rankCells u).flatMap (fun h => (List.range (G.count u h j)).map (h, ·))
      let base := (rankCells u).map Z
      let forward := ix.map fun hb => (Z hb.1).restrict {i | G.exterior u hb.1 j i = some hb.2}
      let reverse := ix.map fun hb =>
        ((Z hb.1).prod (reverseSelectorRank D band G u hb.1 j hb.2)).map Prod.fst
      let bound := ENNReal.ofReal (C * b₀) • π
      base.sum ≤ bound ∧ forward.sum ≤ base.sum ∧ reverse.sum ≤ base.sum

def ReceivingRuleFreeSelectorV2Statement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I : Type) (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ),
    let G := B.prefixLengthsV2
    (∀ h ∈ rankCells u, ∀ b < G.count u h j,
      MeasurableSet {w | G.rank u h j w = some b}) →
    let ix := (rankCells u).flatMap (fun h => (List.range (G.count u h j)).map (h, ·))
    let ν := freeRanks D.s
    let η := freeMeasure D
    let f := fun (hb : ℕ × ℕ) w =>
      if G.rank u hb.1 j w = some hb.2 then rankBasis D band u hb.1 w else 0
    let e := η.real (cdfBand D band)
    (ix.map (fun hb => ∫ w, (f hb w)^2 ∂ν)).sum ≤ e ∧
    ∃ g : ℕ × ℕ → Level → ℝ,
      (∀ hb ∈ ix, Measurable (g hb) ∧ MemLp (g hb) 2 η ∧
        (ν.withDensityᵥ (f hb)).map (freeQuantile D) = η.withDensityᵥ (g hb) ∧
        (g hb ∘ freeQuantile D) =ᵐ[ν]
          ν[f hb | MeasurableSpace.comap (freeQuantile D) inferInstance]) ∧
      (ix.map (fun hb => ∫ q, (g hb q)^2 ∂η)).sum ≤ e

def ReceivingRuleDiagonalSelectorBoundV2Statement : Prop :=
  ReceivingRuleDiagonalOccurrenceStatement ∧ ReceivingRuleExteriorSelectorV2Statement ∧
    ReceivingRuleFreeSelectorV2Statement

end SKUpper
