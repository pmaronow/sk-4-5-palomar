module
public import SX.Short.Statements.TiesTrace

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

structure ShortTieWindow (D : Trial) (η : Measure Level) (r A H : ℝ) (z : Level × Level) : Prop where
  earlier : z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D
  later : z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport D
  pair : z.2 < z.1
  span : (varianceMap D z.1 : ℝ) - (varianceMap D z.2 : ℝ) ∈ Ioc 0 H
  marks : ∀ m ≤ 1, ∀ c, shortTieMark η r A z m c ∈ Ioo (0:Level) 1 ∩ freeSupport D
  first : ∀ c, z.1 < shortTieMark η r A z 0 c
  next : ∀ c b, shortTieMark η r A z 0 c < shortTieMark η r A z 1 b
  gap : ∀ m ≤ 1, let p := shortTieMark η r A z m
                 let δ := shortClockGap D η (pairRank η) r A m z
                 0 < δ ∧ δ = (varianceMap D (p true) : ℝ) - (varianceMap D (p false) : ℝ)

def ShortTieWindowStatement : Prop :=
  ∀ (d : ShortTieData) (η : Measure Level) [IsFiniteMeasure η] (π : Measure (Level × Level))
    (S : Set Level) (B r A : ℝ) (depth : ℕ), 0 < r → 16 ≤ A → 1 ≤ depth →
    let H := rankWidth r A
    let W := UpperFlank.width r A
    let χ := selectedPairList π (pairRank η) η r A depth 0
    (∀ᵐ q ∂η, q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D) →
    ActualOrderedGeometry d.D η S H W B π →
    SelectedHistoryGeometry η π χ r A W depth 0 →
    (∀ᵐ z ∂χ,
      let p := shortTieMark η r A z
      z.1 < p 0 false ∧ p 0 true < p 1 false) →
    (∀ i ≤ 1, ∀ᵐ z ∂χ, upperShift r A i ≤ shortClockGap d.D η (pairRank η) r A i z) →
    IsFiniteMeasure χ ∧ 0 < H ∧ 0 < W ∧ (∀ᵐ z ∂χ, ShortTieWindow d.D η r A H z)

structure ShortTieEnds (D : Trial) {n : ℕ} (v : Fin (n+1) → Level) (G : JointTest (n+1) D.N)
    (s : Level) (p : Bool → Level) (δ : ℝ) : Prop where
  bottom : (v,s) ∈ jointDomain D (n+1) (· ≤ ·)
  last : v (Fin.last n) = s
  ignores : shortTieIgnores D G
  top : ∀ c, (v,p c) ∈ jointDomain D (n+1) (· ≤ ·)
  gap : 0 < δ ∧ δ = (varianceMap D (p true) : ℝ) - (varianceMap D (p false) : ℝ)

def ShortTieStart (D : Trial) {n : ℕ} (v : Fin (n+1) → Level) (G : JointTest (n+1) D.N)
    (s t : Level) : Prop :=
  (v,s) ∈ jointDomain D (n+1) (· ≤ ·) ∧ v (Fin.last n) = s ∧ shortTieIgnores D G ∧ s ≤ t

def ShortTieSeedsStatement : Prop :=
  ∀ (D : Trial) (H W : ℝ) (q t : Level),
    q ∈ Ioo (0:Level) 1 ∩ freeSupport D → t ∈ Ioo (0:Level) 1 ∩ freeSupport D → q < t →
    let F := shortTieClip D H q
    ShortTieStart D ![q] (fun w => F w/H) q t ∧ shortTieIgnores D F ∧
    ∀ u ∈ ({q,t} : Set Level),
      (![q],u) ∈ jointDomain D 1 (· ≤ ·) ∧
      ShortTieStart D ![q,u] (shortTieMixed D H W q u) u t

def ShortTieNestStatement : Prop :=
  ∀ (d : ShortTieData) (η : Measure Level) (r A H W : ℝ) (z : Level × Level),
    ShortTieWindow d.D η r A H z →
    ∀ (n : ℕ) (v : Fin (n+1) → Level) (G : JointTest (n+1) d.D.N) (s : Level),
    ShortTieStart d.D v G s z.1 →
    let p := shortTieMark η r A z
    let δ := fun i => shortClockGap d.D η (pairRank η) r A i z
    let P := shortTieCenter d.D d.ht.1 (v,s) G
    ShortTieEnds d.D v G s (p 0) (δ 0) ∧
      ∀ b, let t := p 0 b
           ShortTieEnds d.D (shortTieAppend (v,t)) (shortTieChild d.D P t W) t (p 1) (δ 1)

def ShortTiePrimitiveStatement : Prop :=
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D) (j : ℕ) (v : Fin j → Level)
    (G : JointTest j d.D.N) (s p p' : Level),
    ShortTieIntegral d.D d.hc T v G s p → ShortTieIntegral d.D d.hc T v G s p' →
    T.off j ((v,p'),G) - T.off j ((v,p),G) =
      ((varianceMap d.D p' : ℝ) - (varianceMap d.D p : ℝ))*T.slope j ((v,s),G) +
        shortTieVariation d.D d.hc T v G s p p'

def ShortTieStepStatement : Prop :=
  SpineReadoutStatement → ∀ (d : ShortTieData) (T : ShortTieCharts d.D), d.ready T →
    ∀ (n : ℕ) (v : Fin (n+1) → Level) (G : JointTest (n+1) d.D.N) (s : Level)
      (p : Bool → Level) (δ W : ℝ), ShortTieEnds d.D v G s p δ → 0 < W →
    ShortTieStep d.D d.ht.1 d.hc T v G s p δ W

def ShortTieAverage (D : Trial) (H W : ℝ) (q u : Level) : Prop :=
  (jointSideAverage D (![q],u) (shortTieClip D H q) =ᵐ[Path.law D] projectedClipAt D H q) ∧
  (jointSideAverage D (![q,u],u) (shortTieMixed D H W q u) =ᵐ[Path.law D]
    fun ω => projectedClipAt D H q ω * centeredSelf D u ω / (H*W))

def ShortTieAverageStatement : Prop :=
  ∀ (d : ShortTieData) (H W : ℝ), 0 < H → 0 < W → ∀ (q u : Level),
    (![q],u) ∈ jointDomain d.D 1 (· ≤ ·) → ShortTieAverage d.D H W q u

def ShortTieMoments (d : ShortTieData) (H W : ℝ) (q u : Level) : Prop :=
  let F := shortTieClip d.D H q
  jointExpect d.D d.ht.1 (jointTree (![q],u)) F = 0 ∧
  jointExpect d.D d.ht.1 (jointTree (![q],u)) (timesOverlap F (none,false) (none,true)) =
    clippedCovarianceAt d.D H u q ∧
  jointExpect d.D d.ht.1 (jointTree (![q,u],u)) (shortTieMixed d.D H W q u) =
    clippedCovarianceAt d.D H u q / (H*W)

def ShortTieMomentsStatement : Prop :=
  SpineReadoutStatement → ∀ (d : ShortTieData) (H W : ℝ), 0 < H → 0 < W → ∀ (q u : Level),
    (![q],u) ∈ jointDomain d.D 1 (· ≤ ·) →
    (![q,u],u) ∈ jointDomain d.D 2 (· ≤ ·) →
    shortTieIgnores d.D (shortTieClip d.D H q) → shortTieIgnores d.D (shortTieMixed d.D H W q u) →
    ShortTieAverage d.D H W q u → ShortTieMoments d H W q u

def ShortTieRetainedStatement : Prop :=
  StrictExpansionStatement → OrderedTraceStatement →
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D), d.ready T →
  ∀ (H W : ℝ), 0 < H → ∀ (q u : Level), (![q],u) ∈ jointDomain d.D 1 (· ≤ ·) →
    shortTieIgnores d.D (shortTieClip d.D H q) → ShortTieMoments d H W q u →
    let R := T.terms 1 ((![q],u),shortTieClip d.D H q)
    R 0 = 0 ∧ R 2 = blend d.D * imageMultiplier d.D (varianceMap d.D u) *
      clippedCovarianceAt d.D H u q

def ShortTieClipGate (D : Trial) (T : ShortTieCharts D) (H W : ℝ) (q u : Level) : Prop :=
  let F := shortTieClip D H q
  T.terms 1 ((![q],u),F) 4 = blend D * (H*W) * shortTieMixedValue D T H W q u +
    shortTieError D T 1 ((![q],u),F)

def ShortTieClipBalance (D : Trial) (T : ShortTieCharts D) (H W : ℝ) (q u : Level) : Prop :=
  multiplierGap D u * clippedCovarianceAt D H u q =
    H * T.off 1 ((![q],u),fun w => shortTieClip D H q w / H) +
      blend D * (H*W) * shortTieMixedValue D T H W q u + shortTieRemainder D T H q u

def ShortTieBalanceStatement : Prop :=
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D), d.ready T →
  ∀ (H W : ℝ), 0 < H → 0 < W → ∀ (q u : Level), (![q],u) ∈ jointDomain d.D 1 (· ≤ ·) →
    shortTieIgnores d.D (shortTieClip d.D H q) →
    let R := T.terms 1 ((![q],u),shortTieClip d.D H q)
    R 0 = 0 → R 2 = blend d.D * imageMultiplier d.D (varianceMap d.D u) *
      clippedCovarianceAt d.D H u q →
    ShortTieClipGate d.D T H W q u ∧ ShortTieClipBalance d.D T H W q u

def ShortTiePointStatement : Prop :=
  ExpandStatement → ∀ (d : ShortTieData) (T : ShortTieCharts d.D), d.ready T →
    ∀ (η : Measure Level) (r A H W : ℝ), 0 < H → 0 < W →
    ∀ z, ShortTieWindow d.D η r A H z → ShortTiePairAt d.D d.ht.1 d.hc T η r A H W z

end
end SKSharp
