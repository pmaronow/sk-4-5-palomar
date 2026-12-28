module
public import SX.Expand.Statements.PhysicalSpine

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine Thermal UpperFlank

def expPhysFirst (D : Trial) (F : Path.PairSpin D → ℝ) (z : Fin 4 → Configuration D.N) : ℝ :=
  F (z 0,z 1)

def expPhysOne (q : Level) : Spine (Name (Fin 4)) :=
  comb [(q,.inl 0,.inl 1)]

def expPhysFour (D : Trial) (q p : Level) (F G : Path.PairSpin D → ℝ) (ω : Sample D) : ℝ :=
  pathPairRead D q F ω * pathPairRead D p G ω

def expPhysSampleClip (D : Trial) (H : ℝ) (q : Level) (z : Path.PairSpin D) : ℝ :=
  centeredPairClipAt D H q z.1 z.2

def ExpPhysOneSideStatement : Prop :=
  ∀ (D : Trial) (q p : Level), q ≤ p →
    expPhysChart (expPhysOne q) 2 3 p ∧
    ∀ F : Path.PairSpin D → ℝ,
      IgnoresMovingPair (D := D) (expPhysFirst D F) 2 3 ∧
      ∀ ω : Sample D,
        rawPrefixRead D (expPhysOne q) (expPhysFirst D F) ω = pathPairRead D q F ω

def ExpPhysFourCombStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (q p : Level), q ≤ p →
    ∀ F G : Path.PairSpin D → ℝ,
    let T := (expPhysOne q).pairChart (.inl 2) (.inl 3) p
    Integrable (expPhysFour D q p F G) (physicalLaw D) ∧
    jointExpect D ht T (fun z => expPhysFirst D F z * G (z 2,z 3)) =
      ∫ ω, expPhysFour D q p F G ω ∂physicalLaw D

def ExpPhysFourStarStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (q : Level) (F G : Path.PairSpin D → ℝ),
    jointExpect D ht (starTree (id : Fin 4 → Fin 4) q)
        (fun z => expPhysFirst D F z * G (z 2,z 3)) =
      ∫ ω, expPhysFour D q q F G ω ∂physicalLaw D

def ExpPhysFourStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (q p : Level), q ≤ p →
    ∀ F G : Path.PairSpin D → ℝ,
    Integrable (expPhysFour D q p F G) (physicalLaw D) ∧
    jointExpect D ht (jointClipTree p q) (fun z => expPhysFirst D F z * G (z 2,z 3)) =
      ∫ ω, expPhysFour D q p F G ω ∂physicalLaw D

def ExpPhysClipProjectionStatement : Prop :=
  ∀ (D : Trial) (H : ℝ) (q : Level) (ω : Sample D),
    pathPairRead D q (expPhysSampleClip D H q) ω = projectedClipAt D H q ω

def ExpPhysClipCenterStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ H : ℝ, 0 < H → ∀ q : Level,
    Integrable (projectedClipAt D H q) (physicalLaw D) ∧
    (∫ ω, projectedClipAt D H q ω ∂physicalLaw D) = 0

def ExpPhysClipMomentsStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ H : ℝ, 0 < H → ∀ (q p : Level), q ≤ p →
    let F := expPhysSampleClip D H q
    (∫ ω, expPhysFour D q p F (fun _ => 1) ω ∂physicalLaw D) = 0 ∧
    (∫ ω, expPhysFour D q p F (fun z => overlap D.N z.1 z.2) ω ∂physicalLaw D) =
      clippedCovarianceAt D H p q

def ExpPhysClipStatement : Prop :=
  ExpPhysFourStatement ∧ ClipSeedStatement

end
end SKSharp
