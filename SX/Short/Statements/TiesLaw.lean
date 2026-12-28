module
public import SX.Short.Statements.TiesPair

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

def ShortTieSecondBoundStatement : Prop :=
  ∀ (d : ShortTieData) (j : ℕ) (K : ℝ), 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ jointDomain d.D j (· < ·), ∀ G : JointTest j d.D.N, (∀ w, |G w| ≤ K) →
    |jointSecond d.D d.ht.1 d.row G (none,false) (none,true) (jointPast x.1) 0 1 x.2| ≤ C

def ShortTieBorelInput (D : Trial) (χ : Measure (Level × Level)) {j : ℕ}
    (f : Level × Level → JointTimes j × JointTest j D.N) : Prop :=
  Measurable f ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂χ,
    (f z).1 ∈ jointDomain D j (· ≤ ·) ∧ shortTieIgnores D (f z).2 ∧ ∀ w, |(f z).2 w| ≤ K

def shortTieLinearInput (D : Trial) (H : ℝ) (z : Level × Level) :
    JointTimes 1 × JointTest 1 D.N :=
  ((![z.2],z.2),fun w => shortTieClip D H z.2 w / H)

def shortTieMixedInput (D : Trial) (H W : ℝ) (u : Level × Level → Level)
    (z : Level × Level) : JointTimes 2 × JointTest 2 D.N :=
  ((![z.2,u z],u z),shortTieMixed D H W z.2 (u z))

def ShortTieBorelStatement : Prop :=
  ∀ (d : ShortTieData) (H W : ℝ), 0 < H → 0 < W →
  ∀ χ : Measure (Level × Level),
    (∀ᵐ z ∂χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ z.2 < z.1) →
    ShortTieBorelInput d.D χ (shortTieLinearInput d.D H) ∧
    ShortTieBorelInput d.D χ (shortTieMixedInput d.D H W Prod.snd) ∧
    ShortTieBorelInput d.D χ (shortTieMixedInput d.D H W Prod.fst)

def ShortTieIntegrateStatement : Prop :=
  ∀ (d : ShortTieData) (χ : Measure (Level × Level)) [IsFiniteMeasure χ] (j : ℕ)
    (f : Level × Level → JointTimes j × JointTest j d.D.N)
    (Z : JointTimes j × JointTest j d.D.N → ℝ),
    ShortTieBorelInput d.D χ f →
    jointDomain d.D j (· ≤ ·) ⊆ closure (jointDomain d.D j (· < ·)) →
    ContinuousOn Z (jointDomain d.D j (· ≤ ·) ×ˢ univ) →
    (∀ x ∈ jointDomain d.D j (· < ·), ∀ G, shortTieIgnores d.D G →
      Z (x,G) = jointSecond d.D d.ht.1 d.row G (none,false) (none,true) (jointPast x.1) 0 1 x.2) →
    (∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ jointDomain d.D j (· < ·),
      ∀ G : JointTest j d.D.N, (∀ w, |G w| ≤ K) →
        |jointSecond d.D d.ht.1 d.row G (none,false) (none,true) (jointPast x.1) 0 1 x.2| ≤ C) →
    Integrable (fun z => Z (f z)) χ

def ShortTiePaymentStatement : Prop :=
  ∀ (d : ShortTieData) (χ : Measure (Level × Level)) [IsFiniteMeasure χ] (H W : ℝ),
    0 < H → 0 < W → ∀ (a b J : Level × Level → ℝ), Integrable a χ → Integrable b χ →
    (∀ᵐ z ∂χ,
      let Δ := (varianceMap d.D z.1 : ℝ) - (varianceMap d.D z.2 : ℝ)
      Δ ∈ Ioc 0 H ∧ shortCovarianceDifference d.D H (multiplierGap d.D) z =
        -(H*Δ)*a z + blend d.D * (H*W)*b z + J z) →
    Integrable J χ ∧
    (∫ z, shortCovarianceDifference d.D H (multiplierGap d.D) z ∂χ) ≤
      H*(H*listAbs χ a)+(H*W)*listAbs χ b+(∫ z, J z ∂χ)

def ShortTieLawStatement : Prop :=
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D), d.ready T →
    ∀ (χ : Measure (Level × Level)) [IsFiniteMeasure χ] (η : Measure Level) (r A H W : ℝ),
    0 < H → 0 < W →
    (∀ᵐ z ∂χ, ShortTieWindow d.D η r A H z) →
    (∀ᵐ z ∂χ, ShortTiePairAt d.D d.ht.1 d.hc T η r A H W z) →
    let a := fun z : Level × Level => shortTieLinearValue d.D T H z.2
    let b := shortTieSignedValue d.D T H W
    let J := shortTieSignedRemainder d.D d.hc T H
    Integrable a χ ∧ Integrable b χ ∧ Integrable J χ ∧
    (∫ z, shortCovarianceDifference d.D H (multiplierGap d.D) z ∂χ) ≤
      H*(H*listAbs χ a)+(H*W)*listAbs χ b+(∫ z, J z ∂χ)

end
end SKSharp
