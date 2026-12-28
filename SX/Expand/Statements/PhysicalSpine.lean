module
public import SX.Expand.Statements.PhysicalBase
public import ShortMixedPrefixTrim
public import ShortMixedForkMean
public import EnergySpineTrialFactor
public import EnergySpineNamedPlacement

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine Heat.CompactShape Thermal

def expPhysOrdered {j : ℕ} (x : JointTimes j) : Prop :=
  (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·)

def expPhysChart {O : Type} (S : Spine (Name O)) (a b : O) (p : Level) : Prop :=
  let T := S.pairChart (.inl a) (.inl b) p
  a ≠ b ∧ clockOrdered 0 (shapeOf T).1 (shapeOf T).2 ∧ T.labels.Nodup ∧
    S.sideOrdered ∧ S.labels.Nodup ∧ ∀ o, o ≠ a → o ≠ b → Sum.inl o ∈ S.labels

def ExpPhysJointDataStatement : Prop :=
  ∀ (j : ℕ) (x : JointTimes j), expPhysOrdered x →
    (jointTree x).labels = (emptyNames (JointName j)).val →
    expPhysChart (comb (jointPast x.1)) (none,false) (none,true) x.2

def ExpPhysForkSplitStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (O : Type) [Fintype O] (S : Spine (Name O))
    (a b : O) (p : Level), expPhysChart S a b p →
    ∀ G : (O → Configuration D.N) → ℝ, IgnoresMovingPair (D := D) G a b →
    ∀ F : Path.PairSpin D → ℝ,
    let T := S.pairChart (.inl a) (.inl b) p
    let W := fun ω : Sample D => rawPrefixRead D S G ω * pathPairRead D p F ω
    Integrable W (physicalLaw D) ∧
      jointExpect D ht T (fun z => G z * F (z a,z b)) = ∫ ω, W ω ∂physicalLaw D

def ExpPhysOverlapTransferStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (p : Level) (H : Sample D → ℝ), Measurable H →
    let Y := fun ω : Sample D => H ω * pathPairRead D p (fun _ => 1) ω
    let X := fun ω : Sample D => H ω * pathPairRead D p (fun z => overlap D.N z.1 z.2) ω
    Integrable Y (physicalLaw D) → Integrable X (physicalLaw D) →
    let B := fun ω : Path.Point D => H ω * centeredSelf D p ω
    Integrable (fun ω : Path.Point D => H ω) (Path.law D) ∧ Integrable B (Path.law D) ∧
    (∫ ω, Y ω ∂physicalLaw D) = (∫ ω, H ω ∂Path.law D) ∧
    (∫ ω, X ω ∂physicalLaw D) - expectedSelfOverlap D p * (∫ ω, Y ω ∂physicalLaw D) =
      ∫ ω, B ω ∂Path.law D

def ExpPhysReadoutStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (x : JointTimes j), expPhysOrdered x →
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let H := jointSideAverage D x G
    let T := jointTree x
    let Y := jointExpect D ht T G
    let X := jointExpect D ht T (timesOverlap G (none,false) (none,true))
    Integrable H (Path.law D) ∧
    Integrable (fun ω => H ω * centeredSelf D x.2 ω) (Path.law D) ∧
    Y = (∫ ω, H ω ∂Path.law D) ∧
    X - expectedSelfOverlap D x.2 * Y = (∫ ω, H ω * centeredSelf D x.2 ω ∂Path.law D)

def ExpPhysContinuationStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (u : Fin j → Level) (p r : Level),
    expPhysOrdered (u,p) → expPhysOrdered (u,r) →
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    jointExpect D ht (jointTree (u,p)) G = jointExpect D ht (jointTree (u,r)) G

def ExpPhysPruneStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (x : JointTimes j), expPhysOrdered x →
    ∀ (G : JointTest j D.N) (R : Finset (JointName j)),
    (∀ o ∈ R, o ≠ (none,false) ∧ o ≠ (none,true)) →
    (∀ f g, (∀ o ∈ R, f o = g o) → G f = G g) →
    ∀ keep : Name (JointName j) → Prop, (∀ o ∈ R, keep (.inl o)) →
    let S := (comb (jointPast x.1)).trimSide keep
    let H := fun ω : Path.Point D => rawPrefixRead D S G ω
    let Y := jointExpect D ht (jointTree x) G
    let X := jointExpect D ht (jointTree x) (timesOverlap G (none,false) (none,true))
    jointSideAverage D x G =ᵐ[Path.law D] H ∧
    Integrable H (Path.law D) ∧
    Integrable (fun ω => H ω * centeredSelf D x.2 ω) (Path.law D) ∧
    Y = (∫ ω, H ω ∂Path.law D) ∧
    X - expectedSelfOverlap D x.2 * Y = (∫ ω, H ω * centeredSelf D x.2 ω ∂Path.law D)

def ExpPhysSpineStatement : Prop :=
  ExpPhysReadoutStatement ∧ SpineReadoutStatement ∧
    ExpPhysContinuationStatement ∧ ExpPhysPruneStatement

end
end SKSharp
