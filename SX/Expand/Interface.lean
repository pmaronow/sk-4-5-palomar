module
public import SX.Normalize.Interface
public import SitesCombReadout
public import SitesStar
public import KSitesDiagonalRow
public import EnergySpineStemKernel
public import PlacementComb
public import UShortClip
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Heat.Spine Cavity Thermal UpperFlank

abbrev JointName (j : ℕ) := Option (Fin j) × Bool
abbrev JointTimes (j : ℕ) := (Fin j → Level) × Level
abbrev JointTest (j N : ℕ) := (JointName j → Configuration N) → ℝ

def jointPast {j : ℕ} (u : Fin j → Level) : Observations (Name (JointName j)) :=
  List.ofFn fun i => (u i, .inl (some i, false), .inl (some i, true))

def jointTree {j : ℕ} (x : JointTimes j) : CompactTree (Name (JointName j)) :=
  combTree (.inl (none,false)) (.inl (none,true)) x.2 (jointPast x.1)

def jointDomain (D : Trial) (j : ℕ) (rel : Level → Level → Prop) : Set (JointTimes j) :=
  {x | let ts := List.ofFn x.1 ++ [x.2]
       ts.Pairwise rel ∧ ∀ p ∈ ts, p ∈ Ioo (0:Level) 1 ∩ freeSupport D}

def jointExpect (D : Trial) (ht : 0 < D.ρ) {O : Type}
    (T : CompactTree (Name O)) (G : (O → Configuration D.N) → ℝ) : ℝ :=
  T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => G (old w))

def jointSideAverage (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Path.Point D) : ℝ :=
  let S := comb (jointPast x.1)
  ∫ y, G (fun o => readSideName D S y (.inl o)) ∂S.trialSideKernel D ω

def SpineReadoutStatement : Prop :=
  ∀ (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1), 2 ≤ D.N → WeakClock D →
    VarianceClockMassTransport D → ∀ j : ℕ, ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let H := jointSideAverage D x G
    let T := jointTree x
    let Y := jointExpect D ht.1 T G
    let X := jointExpect D ht.1 T (timesOverlap G (none,false) (none,true))
    Integrable H (Path.law D) ∧ Y = (∫ ω, H ω ∂Path.law D) ∧
    X - expectedSelfOverlap D x.2 * Y = (∫ ω, H ω * centeredSelf D x.2 ω ∂Path.law D)

def jointClipTree (p q : Level) : CompactTree (Name (Fin 4)) :=
  if p = q then starTree id q
  else combTree (.inl 2) (.inl 3) p [(q, .inl 0, .inl 1)]

def MeanSeedStatement : Prop :=
  ∀ (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1), 2 ≤ D.N → WeakClock D →
    VarianceClockMassTransport D → ∀ q ∈ Ioo (0:Level) 1 ∩ freeSupport D,
    let T : CompactTree (Name (Fin 2)) := combTree (.inl 0) (.inl 1) q []
    jointExpect D ht.1 T (fun w => overlap D.N (w 0) (w 1)) = expectedSelfOverlap D q

def ClipSeedStatement : Prop :=
  ∀ (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1), 2 ≤ D.N → WeakClock D →
    VarianceClockMassTransport D → ∀ H : ℝ, 0 < H →
    ∀ q ∈ Ioo (0:Level) 1 ∩ freeSupport D, ∀ p ∈ Ioo (0:Level) 1 ∩ freeSupport D, q ≤ p →
    let T := jointClipTree p q
    let F := fun w : Fin 4 → Configuration D.N => centeredPairClipAt D H q (w 0) (w 1)
    Invariant F ∧ IgnoresMovingPair (D := D) F 2 3 ∧
    jointExpect D ht.1 T F = 0 ∧
    jointExpect D ht.1 T (timesOverlap F 2 3) = clippedCovarianceAt D H p q

def jointTerms (D : Trial) (ht : 0 < D.ρ) {m j : ℕ} (Q : CompactRow m)
    (pool : Labels) (k : ℕ) (x : JointTimes j) (G : JointTest j D.N) : Fin 8 → ℝ :=
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  let T := jointTree x
  ![combBaseResponse D ht Q a b G T,
    combLinear D ht Q a b G T x.2 pool,
    combLinearTie D ht Q a b G T x.2 pool,
    combZeroCurrent D ht Q a b G T x.2 pool,
    combOneCurrent D ht Q a b G T x.2 pool,
    combTwoCurrent D ht Q a b G T x.2 pool,
    combCubic D ht Q a b G T pool,
    combHigherResponse D ht Q a b G T pool k]

def StrictExpansionStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m) (hN : D.N = m+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
    ∀ x ∈ jointDomain D j (· < ·), ∀ (F : JointTest j m) (G : JointTest j (m+1))
    (G' : JointTest j D.N), Casts D hN G G' → Invariant G →
    IgnoresMovingPair (D := D) G' (none,false) (none,true) →
    let Q := ofTrial D hm ht hc
    let a : JointName j := (none,false)
    let b : JointName j := (none,true)
    let T := jointTree x
    let R := jointTerms D ht.1 Q pool k x G'
    let Y := jointExpect D ht.1 T G'
    let X := jointExpect D ht.1 T (timesOverlap G' a b)
    let E := combRestorationResidual D ht.1 Q a b G G' T pool k
    T.orderedForks ∧ T.occupied ∧ T.labels = (emptyNames (JointName j)).val ∧
    (∀ q ∈ T.forkNodes, q ∈ freeSupport D) ∧
    R 0 = imageGamma D (varianceMap D x.2) * Y ∧
    ((∀ w, G' w = 1) → R 1 = 0) ∧
    R 2 = blend D * imageMultiplier D (varianceMap D x.2) *
      (X - expectedSelfOverlap D x.2 * Y) ∧
    X = (∑ i, R i) + E ∧
    |E| ≤ expansionFactor (scalarSpeed D) k T.leafCount *
      (∑ i ∈ pool, singlePrice D Q F T i (k+1)) +
      siteBudget Q (freeMeasure D) k T.size (siteError Q D.profile.val F G T)

def OrderedTraceStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
    let V := jointDomain D j (· ≤ ·)
    let U := jointDomain D j (· < ·)
    let Q := ofTrial D hm ht hc
    V ⊆ closure U ∧
    ContinuousOn (fun z : JointTimes j × JointTest j D.N =>
      jointExpect D ht.1 (jointTree z.1) z.2) (V ×ˢ univ) ∧
    ∃ R : JointTimes j × JointTest j D.N → Fin 8 → ℝ,
      ContinuousOn R (V ×ˢ univ) ∧
      ∀ x ∈ U, ∀ G, R (x,G) = jointTerms D ht.1 Q pool k x G

def ExpandStatement : Prop :=
  MeanSeedStatement ∧ ClipSeedStatement ∧ SpineReadoutStatement ∧
    StrictExpansionStatement ∧ OrderedTraceStatement

theorem expand_of_parts (a : MeanSeedStatement) (b : ClipSeedStatement)
    (h : SpineReadoutStatement) (c : StrictExpansionStatement)
    (d : OrderedTraceStatement) : ExpandStatement :=
  ⟨a,b,h,c,d⟩

end
end SKSharp
