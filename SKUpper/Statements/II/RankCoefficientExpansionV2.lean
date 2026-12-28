module
public import SKUpper.Statements.II.DepartureProjectionV2
public import SKUpper.Statements.II.RankCoefficientExpansionParts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace SKUpper

def ChronologyChoice.completeBlocks {I : Type} (B : ChronologyChoice I)
    (u : Option ℕ) (h j : ℕ) : List ℕ :=
  (List.range (B.prefixLengthsV2.count u h j)).filter
    (fun b => b * 2 ^ (j + 1) + 2 ^ j ≤ B.last u h + 1)

def RankCoefficientExpansionChronologySquaresV2Statement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (P : ProbabilityMeasure Ω)
    (F : Filtration Level m) (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ)
    (U : I → Ω → ℝ) (V : ℝ → Ω → ℝ) (R₁ R₂ ε : ℝ),
    RankCoefficientOn D S k b₀ →
    WeightedPinBound μ (P : Measure Ω) U R₁ →
    RankPinBound D band (P : Measure Ω) V R₂ →
    ∀ (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ),
      let C := B.prefixLengthsV2
      let Z := fun d h => forwardRankTerminal D band d h V
      let Z' := fun d h x => ∫ i, rankContrast D.s k d h i * U i x ∂μ
      let increment := fun (W : Option ℕ → ℕ → Ω → ℝ) h b =>
        prefixChronologyIncrement (P : Measure Ω) F B u h j b (W u h)
      let blocks := (rankCells u).flatMap (fun h => (B.completeBlocks u h j).map (h, ·))
      let normSq := fun X : Ω → ℝ => lpNorm X 2 (P : Measure Ω) ^ 2
      ((∀ hb ∈ blocks, MeasurableSet {i | C.exterior u hb.1 j i = some hb.2}) →
        PrefixChronologyContract P F B ε Z →
        (blocks.map fun hb => normSq (increment Z hb.1 hb.2)).sum ≤ R₂ ^ 2 ∧
        (blocks.map fun hb => normSq (fun x => ∫ i,
          (if C.exterior u hb.1 j i = some hb.2 then rankContrast D.s k u hb.1 i else 0) *
            U i x ∂μ)).sum ≤ (b₀ * R₁) ^ 2) ∧
      ((∀ hb ∈ blocks, MeasurableSet {w | C.rank u hb.1 j w = some hb.2}) →
        PrefixChronologyContract P F B ε Z' →
        (blocks.map fun hb => normSq (increment Z' hb.1 hb.2)).sum ≤ (b₀ * R₁) ^ 2 ∧
        (blocks.map fun hb => normSq (fun x => ∫ w,
          (if C.rank u hb.1 j w = some hb.2 then rankBasis D band u hb.1 w else 0) *
            V w x ∂freeRanks D.s)).sum ≤ R₂ ^ 2)

def RankCoefficientExpansionJointDepthBoundV2Statement : Prop :=
  DepartureProjectionV2Statement →
  RankCoefficientExpansionForwardHaarPartitionStatement →
  RankCoefficientExpansionReverseHaarPartitionStatement →
  RankCoefficientExpansionChronologySquaresV2Statement →
  RankCoefficientExpansionJointDepthBoundStatement

def RankCoefficientExpansionV2Statement : Prop :=
  RankCoefficientExpansionForwardHaarPartitionStatement ∧
  RankCoefficientExpansionReverseHaarPartitionStatement ∧
  RankCoefficientExpansionChronologySquaresV2Statement ∧
  RankCoefficientExpansionJointDepthBoundStatement

end SKUpper
