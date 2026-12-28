module
public import SX.EarlyLong.Tests.Seed
public import PlacementWeight

@[expose] public section
open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
namespace SKSharp.EL
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Cavity

def TripleFreshTestStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ (s : Site), s.D.β = β →
    ∀ j : ℕ, j ≤ 1 → ∀ x ∈ jointDomain s.D j (· < ·),
    ∀ A : Labels, A.card = 3 →
    ∀ l : List (Name (JointName j) × Level), l.map Prod.fst = tags marks A →
    Unused 0 (jointTree x) l → ∀ R ∈ routes 0 l (jointTree x), ∀ σ : Times,
    σ 0 = 0 → (jointTree x).retimeClocks σ = jointTree x →
    let U := R.tree.retimeClocks σ
    U.orderedForks → ∀ z : Level, cdf s.D z < cdf s.D x.2 →
    (∀ i, cdf s.D z < cdf s.D (x.1 i)) →
    U.windowForks {z} = {z} →
    (∀ i ∈ A, ¬U.shareLeaf (mark i false) (mark i true) ∧
      U.sharedLevel (mark i false) (mark i true) = z) →
    let w := CompactWeights.ofFree s.D.s (freeMeasure s.D)
    let b := R.multiplier w σ *
      scalarFactor s.Q s.D.profile.val (pair (none,false) (none,true)) A U
    let g := cdf s.D z + (varianceMap s.D z : ℝ)
    |b| ≤ C*g ∧ ∀ (G : JointTest j s.D.N) (H : ℝ), 0 ≤ H → (∀ u, |G u| ≤ H) →
      |b * productMoment s.D s.time.1 G A U| ≤ C*g*H*momentPower s.D z .overlap 3

abbrev ClipTrace (s : Site) := JointTimes 1 × JointTest 1 s.D.N → Fin 8 → ℝ

def clipTraceOn (s : Site) (R : ClipTrace s) : Prop :=
  ContinuousOn R (jointDomain s.D 1 (· ≤ ·) ×ˢ univ) ∧
    ∀ x ∈ jointDomain s.D 1 (· < ·), ∀ G, R (x,G) = jointTerms s.D s.time.1 s.Q pool 3 x G

def clipInput (s : Site) (H : ℝ) (z : LongList) : JointTimes 1 × JointTest 1 s.D.N :=
  ((fun _ => z.2,z.1),fun w => centeredPairClipAt s.D H z.2 (w (some 0,false)) (w (some 0,true)))

def clipCubic (s : Site) (H : ℝ) (R : ClipTrace s) (z : LongList) : ℝ :=
  R (clipInput s H z) 6

def clipRest (s : Site) (H : ℝ) (R : ClipTrace s) (z : LongList) : ℝ :=
  let y := clipInput s H z
  jointExpect s.D s.time.1 (jointTree y.1) (timesOverlap y.2 (none,false) (none,true)) -
    ∑ i, R y i

def diagonalDifference (f : LongList → ℝ) (z : LongList) := f (z.2,z.2) - f z

def cubicMeanPrice (s : Site) (i : ℕ) (P : ℝ) : Prop :=
  ∀ η : Measure Level, η ≤ (freeMeasure s.D).restrict (cdfBand s.D i) →
    Integrable (s.term 6) η ∧ Integrable s.rest η ∧
    (∫ q, (|s.term 6 q| + |s.rest q|) ∂η) ≤ P

def cubicClipPrice (s : Site) (i : ℕ) (C P : ℝ) : Prop :=
  ∀ (R : ClipTrace s), clipTraceOn s R → ∀ H ∈ Ioc (0:ℝ) 1, ∀ π : Measure LongList,
    π.map Prod.fst ≤ (2:ℝ≥0∞) • (freeMeasure s.D).restrict (cdfBand s.D i) →
    π.map Prod.snd ≤ (freeMeasure s.D).restrict (cdfBand s.D i) →
    (∀ᵐ z ∂π, z.2 ≤ z.1) →
    let U := clipCubic s H R
    let E := clipRest s H R
    Integrable U π ∧ Integrable E π ∧
    Integrable (fun z => U (z.2,z.2)) π ∧ Integrable (fun z => E (z.2,z.2)) π ∧
    (∫ z, (|U (z.2,z.2)| + |U z|) ∂π) ≤ H*P ∧
    (∫ z, (|E (z.2,z.2)| + |E z|) ∂π) ≤ H*P + C/s.D.N ∧
    Integrable (diagonalDifference (U+E)) π ∧
    (∫ z, |diagonalDifference (U+E) z| ∂π) ≤ H*P + C/s.D.N

def CubicDecisionStatement : Prop :=
  ExpandStatement → ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 1 ≤ C ∧ 0 ≤ k ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    ∀ s : Site, s.D = atProfile O μ →
      (∃ R : ClipTrace s, clipTraceOn s R) ∧
      ∀ i : ℕ, bandValue s.D.s i ≤ 1 →
        let P := C*s.L^k * (1 + pressureWidth s.D / bandValue s.D.s i) / s.M
        cubicMeanPrice s i P ∧ cubicClipPrice s i C P

end
end SKSharp.EL
