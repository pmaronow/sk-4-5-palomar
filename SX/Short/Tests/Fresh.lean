module
public import SX.Short.Tests.Height
public import SX.Errors.Interface

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank Heat Heat.CompactShape Heat.Sites Heat.MarkedNames Cavity

def shortFreshTerm (D : Trial) (ht : 0 < D.ρ) {n j : ℕ} (Q : CompactRow n)
    (x : JointTimes j) (G : JointTest j D.N) (a : ℕ) : ℝ :=
  let L := pair (none,false) (none,true) (O := JointName j)
  let T := jointTree x
  let A := Finset.range a
  (Q.alpha/2)^a / (a.factorial : ℝ) *
    T.run (.ofFree D.s (freeMeasure D)) 0 (tags marks A) (fun U =>
      if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ (List.ofFn x.1 ++ [x.2])
      then scalarFactor Q D.profile.val L A U * productMoment D ht G A U else 0)

def ShortPrimitiveProbeStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ L G : ℝ, 16 ≤ L ∧ 0 < G ∧
      ShortBandFamily K B top C Cw Q Cv L (fun O D i U =>
        ShortBandGeometry O D top i K.far Cv U →
        ∀ n : ℕ, ∀ hn : 0 < n, D.N = n+1 → ∀ ht : D.ρ ∈ Ioo (0:ℝ) 1, ∀ hc : WeakClock D,
        let Q' := CompactRow.ofTrial D hn ht hc
        ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun q => |P q|) ∧
          eVariationOn P univ < ⊤ ∧
          scalarPrimitiveBV P ≤ G*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) ∧
          ∀ p ∈ physicalInterior ∩ freeSupport D,
            P (varianceMap D p) =
              -∑ a ∈ Finset.Icc 2 4, shortFreshTerm D ht.1 Q'
                ((fun _ : Fin 0 => p),p) (fun _ => 1) a)

def ShortCubicProbeStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ L G : ℝ, 16 ≤ L ∧ 0 < G ∧
      ShortBandFamily K B top C Cw Q Cv L (fun O D i U =>
        ShortBandGeometry O D top i K.far Cv U →
        ∀ n : ℕ, ∀ hn : 0 < n, D.N = n+1 → ∀ ht : D.ρ ∈ Ioo (0:ℝ) 1, ∀ hc : WeakClock D,
        let Q' := CompactRow.ofTrial D hn ht hc
        let r := radius D.N
        let A := D.ρ/hardStart D.N
        let W := UpperFlank.width r A
        ∀ ζ : Measure Level, ζ ≤ earlyLongOriginal O D top i K.far U →
        let θ := shortMeanSelected ζ r A (shortResponseDepth D.N) 0
        ∀ a ∈ Finset.Icc 3 4,
          let T := fun b q => ((fun _ : Fin 1 => q),shortProbeMark ζ r A 0 b q)
          let F := fun q (w : JointName 1 → Configuration D.N) =>
            (overlap D.N (w (some 0,false)) (w (some 0,true)) - expectedSelfOverlap D q)/W
          let J := fun b q => shortFreshTerm D ht.1 Q' (T b q) (F q) a
          let R := fun b q => combTaylorTerm D ht.1 Q' (none,false) (none,true)
            (F q) (jointTree (T b q)) (Finset.range a) a - J b q
          (∀ b, Integrable (J b) θ ∧ Integrable (R b) θ ∧
            listAbs θ (R b) ≤ G*A^10/clockMass D.N D.β D.ρ) ∧
          listAbs θ (J true - J false) ≤ G*r^(1/200:ℝ)/clockMass D.N D.β D.ρ)

def ShortOddProbeStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v y : Ω → ℝ) (L t : ℝ), 0 ≤ L →
    Measurable u → Measurable v → Integrable (fun ω => (y ω)^2) μ →
    (∀ᵐ ω ∂μ, |u ω| ≤ L*|y ω| ∧ |v ω| ≤ L*|y ω|) →
    (∫ ω, (y ω)^2 ∂μ) ≤ t →
    Integrable (fun ω => u ω*v ω) μ ∧ |∫ ω, u ω*v ω ∂μ| ≤ L^2*t

end
end SKSharp
