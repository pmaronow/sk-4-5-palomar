module
public import SX.Short.Interface

@[expose] public section

open MeasureTheory Set SKUpper
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

def shortProbeMark (ζ : Measure Level) (r A : ℝ) (m : ℕ) (b : Bool) (q : Level) : Level :=
  let l := upperRankShift r A m
  rankMark ζ (if b then 2*l else l) (retainedRank ζ q)

def shortProbeHistory (D : Trial) (ζ : Measure Level) (r A : ℝ)
    (first : Option Bool) (q : Level) (z : Sample D) : ℝ :=
  let W := UpperFlank.width r A
  let F := fun y => centeredSelf D q y/W
  match first with
  | none => F z
  | some b => (F z - ∫ y, F y ∂physicalLaw D) *
      (centeredSelf D (shortProbeMark ζ r A 0 b q) z/W)

def shortProbeLeft (D : Trial) (ζ : Measure Level) (r A : ℝ)
    (first : Option Bool) (b : Bool) (q : Level) : ℝ :=
  let p := shortProbeMark ζ r A (if first.isSome then 1 else 0) b q
  let F := shortProbeHistory D ζ r A first q
  multiplierGap D p * ∫ z, centeredSelf D p z * (F z - ∫ y, F y ∂physicalLaw D) ∂physicalLaw D

def ShortHeightProbeStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ L G : ℝ, 16 ≤ L ∧ 0 < G ∧
      ShortBandFamily K B top C Cw Q Cv L (fun O D i U =>
        ShortBandGeometry O D top i K.far Cv U →
        let r := radius D.N
        let A := D.ρ/hardStart D.N
        let ζ := (earlyLongOriginal O D top i K.far U).restrict
          (varianceMap D ⁻¹' earlyHeightTest D i K.far)
        let θ := shortMeanSelected ζ r A (shortResponseDepth D.N) 0
        ∀ first : Option Bool, ∀ b : Bool,
          let f := shortProbeLeft D ζ r A first b
          Integrable f θ ∧ listAbs θ f ≤ G*r^3*A^2001)

def ShortCappedProbeStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ L G : ℝ, 16 ≤ L ∧ 0 < G ∧
      ShortBandFamily K B top C Cw Q Cv L (fun O D i U =>
        ShortBandGeometry O D top i K.far Cv U →
        let r := radius D.N
        let A := D.ρ/hardStart D.N
        ∀ j : ℕ, (j:ℝ) ≤ 2*(Cv+1)*ell D.N →
        ∀ ζ : Measure Level, ζ ≤ earlyLongOriginal O D top i K.far U →
        (∀ᵐ q ∂ζ, |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ*(shortDyadic j)^2) →
        let θ := shortMeanSelected ζ r A (shortResponseDepth D.N) j
        ∀ first : Option Bool, ∀ b : Bool,
          let f := shortProbeLeft D ζ r A first b
          Integrable f θ ∧ listAbs θ f ≤ G*r^3*A^2*(shortDyadic j)^2)

end
end SKSharp
