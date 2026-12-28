module
public import SKUpper.Definitions.Local.II.RankProjection

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace SKUpper

def RankCoefficientHaarWeightsStatement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I : Type) [MeasurableSpace I]
    (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ),
    RankCoefficientOn D S k b₀ →
    (∀ u, ∀ h ∈ rankCells u, Measurable (rankContrast D.s k u h)) ∧
    (∀ u i, ((rankCells u).map fun h => |rankContrast D.s k u h i|).sum ≤ b₀) ∧
    ∀ (J : ℕ) (i : I),
      (∫ w, |(if freeQuantile D w ∈ cdfBand D band then k i w else 0) -
        rankExpansion D band J k i w| ∂freeRanks D.s) ≤ b₀ * (2 : ℝ) ^ (-(J : ℝ))

def RankCoefficientExpansionForwardHaarPartitionStatement : Prop :=
  RankCoefficientHaarWeightsStatement ∧
  ∀ (D : Trial) (band : ℕ) (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration Level m)
    (V : ℝ → Ω → ℝ) (W : ℝ → Level → Ω → ℝ) (B : ℝ),
    Measurable (Function.uncurry V) → (∀ w, ∀ᵐ x ∂P, |V w x| ≤ B) →
    JointProjectionVersion (freeRanks D.s) P F V B W →
    ∀ (u : Option ℕ) (h : ℕ), h ∈ rankCells u → ∀ q,
      (fun x => ∫ w, rankBasis D band u h w * W w q x ∂freeRanks D.s) =ᵐ[P]
        P[forwardRankTerminal D band u h V | F q]

def RankCoefficientExpansionReverseHaarPartitionStatement : Prop :=
  ∀ (D : Trial) (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Level m) (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ),
    RankCoefficientOn D S k b₀ →
    ∀ (U : I → Ω → ℝ) (W : I → Level → Ω → ℝ) (B : ℝ),
    Measurable (Function.uncurry U) → (∀ i, ∀ᵐ x ∂P, |U i x| ≤ B) →
    JointProjectionVersion μ P F U B W →
    ∀ (u : Option ℕ) (h : ℕ), h ∈ rankCells u → ∀ q,
      (fun x => ∫ i, rankContrast D.s k u h i * W i q x ∂μ) =ᵐ[P]
        P[(fun x => ∫ i, rankContrast D.s k u h i * U i x ∂μ) | F q]

def RankCoefficientExpansionChronologySquaresStatement : Prop :=
  ∀ (D : Trial) (band : ℕ) (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (P : ProbabilityMeasure Ω)
    (F : Filtration Level m) (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ)
    (U : I → Ω → ℝ) (V : ℝ → Ω → ℝ) (R₁ R₂ ε : ℝ),
    RankCoefficientOn D S k b₀ →
    WeightedPinBound μ (P : Measure Ω) U R₁ →
    RankPinBound D band (P : Measure Ω) V R₂ →
    ∀ (B : ChronologyChoice I) (u : Option ℕ) (j : ℕ),
      (∀ h ∈ rankCells u, ∀ b < B.count u h j,
        MeasurableSet {i | B.exterior u h j i = some b} ∧
        MeasurableSet {w | B.rank u h j w = some b}) →
      let Z := fun h => forwardRankTerminal D band u h V
      let Z' := fun h x => ∫ i, rankContrast D.s k u h i * U i x ∂μ
      let jp := fun (W : ℕ → Ω → ℝ) h b => chronologyIncrement
        (P : Measure Ω) F B u h j b (W h)
      let ix := (rankCells u).flatMap (fun h => (List.range (B.count u h j)).map (h, ·))
      let initial := fun (W : ℕ → Ω → ℝ) h => (P : Measure Ω)[W h | F (B.level u h 0)]
      let normSq := fun X : Ω → ℝ => lpNorm X 2 (P : Measure Ω) ^ 2
      (ChronologyProjectionContract P F B ε (fun depth h => forwardRankTerminal D band depth h V) →
        ((rankCells u).map fun h => normSq (initial Z h)).sum +
          (ix.map fun hb => normSq (jp Z hb.1 hb.2)).sum ≤ R₂^2 ∧
        (ix.map fun hb => normSq (fun x => ∫ i,
          (if B.exterior u hb.1 j i = some hb.2 then rankContrast D.s k u hb.1 i else 0) *
            U i x ∂μ)).sum ≤ (b₀ * R₁)^2) ∧
      (ChronologyProjectionContract P F B ε (fun depth h x =>
          ∫ i, rankContrast D.s k depth h i * U i x ∂μ) →
        ((rankCells u).map fun h => normSq (initial Z' h)).sum +
          (ix.map fun hb => normSq (jp Z' hb.1 hb.2)).sum ≤ (b₀ * R₁)^2 ∧
        (ix.map fun hb => normSq (fun x => ∫ w,
          (if B.rank u hb.1 j w = some hb.2 then rankBasis D band u hb.1 w else 0) *
            V w x ∂freeRanks D.s)).sum ≤ R₂^2)

def RankCoefficientExpansionJointDepthBoundStatement : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (band : ℕ) (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
      (μ : Measure I) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
      (S : Set (I × ℝ)) (k : I → ℝ → ℝ) (b₀ : ℝ)
      (U : I → Ω → ℝ) (V : ℝ → Ω → ℝ) (Amax Bmax R₁ R₂ : ℝ),
      2 ≤ D.N → RankCoefficientOn D S k b₀ →
      Measurable (Function.uncurry U) → Measurable (Function.uncurry V) →
      (∀ i, ∀ᵐ x ∂P, |U i x| ≤ Amax) → (∀ w, ∀ᵐ x ∂P, |V w x| ≤ Bmax) →
      (∀ w, freeQuantile D w ∉ cdfBand D band → ∀ x, V w x = 0) →
      WeightedPinBound μ P U R₁ → RankPinBound D band P V R₂ →
      let ν := freeRanks D.s
      let price := C * (logSize D.N) ^ (2 : ℕ) * b₀ *
        (R₁ * R₂ + (D.N : ℝ) ^ (-K) * Amax * Bmax * μ.real univ)
      RankProjectionPriceOn μ ν P k (fun i _ => U i) (fun _ => V) price ∧
      ∀ (F : Filtration Level m), UsualProjectionFiltration P F →
        (∀ (d : I → Level), Measurable d →
          ∃ W, JointProjectionVersion ν P F V Bmax W ∧
            RankProjectionPriceOn μ ν P k (fun i _ => U i) (fun i w => W w (d i)) price) ∧
        (∀ (d : ℝ → Level), Measurable d →
          ∃ W, JointProjectionVersion μ P F U Amax W ∧
            RankProjectionPriceOn μ ν P k (fun i w => W i (d w)) (fun _ => V) price)

end SKUpper
