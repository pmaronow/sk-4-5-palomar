module
public import SKUpper.Definitions.Local.II.RankProjection

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace SKUpper

def covarianceProduct (D : Trial) (u v : Sample D → ℝ) (q : Level) : ℝ :=
  ∫ x, physicalProjection D q u x * physicalProjection D q v x ∂(physicalLaw D)

def ReceivingRuleDiagonalOccurrenceStatement : Prop :=
  (∀ σ : SignedMeasure (Level × Level),
    let σ' : SignedMeasure (Level × Level) := σ.map diagonalMap
    σ'.totalVariation ≤ σ.totalVariation.map diagonalMap ∧
    σ'.totalVariation.map Prod.fst ≤ σ.totalVariation.map Prod.snd ∧
    σ'.totalVariation.map Prod.snd ≤ σ.totalVariation.map Prod.snd) ∧
  ∀ ν : Measure (Level × Level),
    (ν.map diagonalMap).map Prod.fst = ν.map Prod.snd ∧
    (ν.map diagonalMap).map Prod.snd = ν.map Prod.snd

def ReceivingRuleExteriorSelectorStatement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I : Type) [MeasurableSpace I]
    (μ π : Measure I) [IsFiniteMeasure μ],
    ∀ (C b₀ : ℝ), 0 ≤ C → μ ≤ ENNReal.ofReal C • π →
    ∀ (S : Set (I × ℝ)) (k : I → ℝ → ℝ), RankCoefficientOn D S k b₀ →
    ∀ (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ),
      (∀ h ∈ rankCells u, ∀ b < B.count u h j,
        MeasurableSet {i | B.exterior u h j i = some b} ∧
        MeasurableSet {w | B.rank u h j w = some b}) →
      let Z := fun h => μ.withDensity (fun i => ENNReal.ofReal |rankContrast D.s k u h i|)
      let ix := (rankCells u).flatMap (fun h => (List.range (B.count u h j)).map (h, ·))
      let base := (rankCells u).map Z
      let forward := ix.map fun hb => (Z hb.1).restrict {i | B.exterior u hb.1 j i = some hb.2}
      let reverse := ix.map fun hb =>
        ((Z hb.1).prod (reverseSelectorRank D band B u hb.1 j hb.2)).map Prod.fst
      let bound := ENNReal.ofReal (C * b₀) • π
      base.sum ≤ bound ∧ forward.sum ≤ base.sum ∧ reverse.sum ≤ base.sum

def ReceivingRuleFreeSelectorStatement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I : Type) (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ),
    (∀ h ∈ rankCells u, ∀ b < B.count u h j,
      MeasurableSet {w | B.rank u h j w = some b}) →
    let ix := (rankCells u).flatMap (fun h => (List.range (B.count u h j)).map (h, ·))
    let ν := freeRanks D.s
    let η := freeMeasure D
    let f := fun (hb : ℕ × ℕ) w =>
      if B.rank u hb.1 j w = some hb.2 then rankBasis D band u hb.1 w else 0
    let e := η.real (cdfBand D band)
    (ix.map (fun hb => ∫ w, (f hb w)^2 ∂ν)).sum ≤ e ∧
    ∃ g : ℕ × ℕ → Level → ℝ,
      (∀ hb ∈ ix, Measurable (g hb) ∧ MemLp (g hb) 2 η ∧
        (ν.withDensityᵥ (f hb)).map (freeQuantile D) = η.withDensityᵥ (g hb) ∧
        (g hb ∘ freeQuantile D) =ᵐ[ν]
          ν[f hb | MeasurableSpace.comap (freeQuantile D) inferInstance]) ∧
      (ix.map (fun hb => ∫ q, (g hb q)^2 ∂η)).sum ≤ e

def ReceivingRuleDiagonalSelectorBoundStatement : Prop :=
  ReceivingRuleDiagonalOccurrenceStatement ∧ ReceivingRuleExteriorSelectorStatement ∧
    ReceivingRuleFreeSelectorStatement

end SKUpper
