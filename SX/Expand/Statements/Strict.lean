module
public import SX.Expand.Statements.StrictLinear

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

def expStrictSumStatement : Prop :=
  ∀ r : Fin 8 → ℝ, (∑ i, r i) =
    r 0 + (r 1 + r 2) + (r 3 + r 4 + r 5) + r 6 + r 7

def expStrictBaseStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    ∀ (j : ℕ) (x : JointTimes j), ExpStrictChart D x → ∀ G : JointTest j D.N,
    combBaseResponse D ht.1 (ofTrial D hm ht hc) (none,false) (none,true) G (jointTree x) =
      imageGamma D (varianceMap D x.2) * jointExpect D ht.1 (jointTree x) G

def expStrictRawStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m) (hN : D.N = m+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), (∀ q, freeMeasure D {q} = 0) →
    ∀ (j k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
    ∀ (x : JointTimes j), ExpStrictChart D x → ∀ (F : JointTest j m) (G : JointTest j (m+1))
    (G' : JointTest j D.N), Casts D hN G G' → Invariant G →
    let Q := ofTrial D hm ht hc
    let a : JointName j := (none,false)
    let b : JointName j := (none,true)
    let T := jointTree x
    let R := jointTerms D ht.1 Q pool k x G'
    let X := jointExpect D ht.1 T (timesOverlap G' a b)
    let E := combRestorationResidual D ht.1 Q a b G G' T pool k
    X = (∑ i, R i) + E ∧
    |E| ≤ expansionFactor (scalarSpeed D) k T.leafCount *
      (∑ i ∈ pool, singlePrice D Q F T i (k+1)) +
      siteBudget Q (freeMeasure D) k T.size (siteError Q D.profile.val F G T)

def expStrictSignedAlgebraStatement : Prop :=
  ∀ (r : Fin 8 → ℝ) (X E : ℝ), X = (∑ i, r i) + E →
    let high := r 3 + r 4 + r 5 + r 6 + r 7
    (∀ Γ : ℝ, r 0 = Γ → r 1 = 0 → r 2 = 0 → X - Γ = high + E) ∧
    (∀ κ rN k δ : ℝ, r 0 = 0 → r 2 = κ * k * X → κ - rN = δ →
      (1 - κ * k) * X = r 1 + high + E ∧
      (1 - rN * k) * X = r 1 + high + E + δ * k * X)

def expStrictSignedRowsStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m) (hN : D.N = m+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
    ∀ x ∈ jointDomain D j (· < ·), ∀ (F₀ F : JointTest j m) (G : JointTest j (m+1))
    (G' : JointTest j D.N), Casts D hN G G' → Invariant G →
    IgnoresMovingPair (D := D) G' (none,false) (none,true) →
    let Q := ofTrial D hm ht hc
    let a : JointName j := (none,false)
    let b : JointName j := (none,true)
    let T := jointTree x
    let g := expectedSelfOverlap D x.2
    let Y := jointExpect D ht.1 T G'
    let X := jointExpect D ht.1 T (timesOverlap G' a b)
    let C := X - g * Y
    let G₀ : JointTest j (m+1) := fun _ => 1
    let G₀' : JointTest j D.N := fun _ => 1
    let K : JointTest j (m+1) := fun z => G z - Y
    let K' : JointTest j D.N := fun z => G' z - Y
    let R₀ := jointTerms D ht.1 Q pool k x G₀'
    let R := jointTerms D ht.1 Q pool k x K'
    let E₀ := combRestorationResidual D ht.1 Q a b G₀ G₀' T pool k
    let E := combRestorationResidual D ht.1 Q a b K K' T pool k
    let price := fun (L : JointTest j m) (J : JointTest j (m+1)) =>
      expansionFactor (scalarSpeed D) k T.leafCount *
        (∑ i ∈ pool, singlePrice D Q L T i (k+1)) +
        siteBudget Q (freeMeasure D) k T.size (siteError Q D.profile.val L J T)
    let high := fun r : Fin 8 → ℝ => r 3 + r 4 + r 5 + r 6 + r 7
    R₀ 1 = 0 ∧ R₀ 2 = 0 ∧
    g - imageGamma D (varianceMap D x.2) = high R₀ + E₀ ∧ |E₀| ≤ price F₀ G₀ ∧
    jointExpect D ht.1 T K' = 0 ∧
    jointExpect D ht.1 T (timesOverlap K' a b) = C ∧
    R 0 = 0 ∧ R 1 = jointTerms D ht.1 Q pool k x G' 1 ∧
    R 2 = blend D * imageMultiplier D (varianceMap D x.2) * C ∧
    oneSpinGap D x.2 * C = R 1 + high R + E ∧
    multiplierGap D x.2 * C = R 1 + high R + E +
      blend D / D.N * imageMultiplier D (varianceMap D x.2) * C ∧
    |E| ≤ price F K

def expStrictResultStatement : Prop :=
  StrictExpansionStatement ∧ expStrictSignedRowsStatement

end
end SKSharp
