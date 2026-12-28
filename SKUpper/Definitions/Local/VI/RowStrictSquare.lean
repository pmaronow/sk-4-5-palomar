module
public import SKUpper.Definitions.Restarts
public import SKUpper.Definitions.Local.VI.StableRestarts

@[expose] public section
noncomputable section
open MeasureTheory QuantitativeFollowup QuantitativePaper FourPapersCommon
open scoped BigOperators

namespace SKUpper

def rowStrictSquare {m : ℕ} (R : CascadeRow m) (r z : Level) (g : Couplings m)
    (x : Fin m → ℝ) (f : (Fin m → ℝ) → ℝ) : ℝ :=
  if r < z then ∫ y, f y ∂edgeEndpoint R g r z x else 0

def stableScalarRestartRow (D : Trial) : CascadeRow 1 where
  μ := D.profile.val
  s := D.s
  bondVar := fun _ => 0
  bondShift := fun _ => 0
  clock := fun _ q => stableScalarSpeed D * (q : ℝ)

def stableRestRestartRow (D : Trial) : CascadeRow (stableRestSize D) where
  μ := D.profile.val
  s := D.s
  bondVar := fun _ => D.β^2 * oldTime D / (D.N : ℝ)
  bondShift := fun _ => 0
  clock := fun _ q => fieldSpeed D.β D.ρ * (q : ℝ)

def stableScalarRestartSquare (D : Trial) (r z : Level) (ω : Paper.BrownianSample) : ℝ :=
  rowStrictSquare (stableScalarRestartRow D) r z 0
    (fun _ => parisiPhysicalSplitState (stableScalarBeta D) 0 D.profile.val r ω)
    (fun y => Paper.parisiGradient (stableScalarBeta D) D.profile.val (z, y 0) ^ 2)

def stableRestRestartSquare (D : Trial) (ht : D.ρ ∈ Set.Ioc (0 : ℝ) 1) (r z : Level)
    (ω : stableRestSample D) : ℝ :=
  let R := stableRestRow D ht
  rowStrictSquare (stableRestRestartRow D) r z (fun e => ω.1 ⟨e.val, e.property.le⟩)
    (fun i => anisotropicMeasureState R D.profile.val r ω i)
    (fun y => (∑ i : Fin (stableRestSize D),
      anisotropicMeasureTailMagnetization R D.profile.val z
        (anisotropicParameterPoint ω.1 (WithLp.toLp 2 y)) i ^ 2) / (stableRestSize D : ℝ))

end SKUpper
