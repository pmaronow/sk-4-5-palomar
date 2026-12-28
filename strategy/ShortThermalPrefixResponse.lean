module
public import WeakClock
public import ShortThermalNormalized
public import ShortThermalWeightedStar

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

abbrev NativeMarkedSample (D : Trial) := AnisotropicDisorderBrownianSample D.N × Configuration D.N

def prefixForestPhysicalResponse (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactForest FourNames) : ℝ :=
  let t := (forestShapeOf T).1
  let c := (forestShapeOf T).2
  ∫ ω, H ω * (∫ σ, thermalSpinTest (expectedSelfOverlap D q) (readName (.fork t) σ) ∂
    forestKernel (trialCompleted D ht) D.profile.val p t c (trialState D ht p ω)) ∂trialNativeLaw D ht

def prefixPhysicalNamedResponse (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) : CompactTree FourNames → ℝ
  | .leaf _ => 0
  | .fork _ T => prefixForestPhysicalResponse D ht p q H T

def prefixSixNameThermalCharge (D : Trial) (h : WeakClock D) (ht : 0 < D.ρ) (p : Level)
    (H : NativeMarkedSample D → ℝ) (T : CompactTree FourNames) : ℝ :=
  if T.shareLeaf 4 5 then 0 else
    sixNameScalarCovariance D h T 0 1 4 5 *
      prefixPhysicalNamedResponse D ht p (T.sharedLevel 4 5) H T

end
end SKSharp.Thermal
