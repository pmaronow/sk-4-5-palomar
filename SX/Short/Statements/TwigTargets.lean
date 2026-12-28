module
public import SX.Short.Interface
public import SX.Expand.Interface
public import UQClipExterior
public import KSitesLinearRows
public import UShortHistoryMarks

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

def ShortTwigScalarStatement : Prop :=
  ∀ (X : Type) (D : Trial), VarianceClockGeometry D → VarianceClockMassTransport D →
    ∀ (q : Level) (keep : X → Bool) (old x y : X),
    keep old = false → keep x = true → keep y = true → ∀ z : ℝ,
    let t := varianceMap D q
    let μ := imageProfile D
    let a := cdf D q
    let βₛ := siteScalarBeta D
    let F := fun U : CompactTree X =>
      maskedScalarTree βₛ μ t keep (U.retimeClocks (varianceMap D)) z
    let S := (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y] F
    S = a * Paper.parisiHessian βₛ μ (t,z) + a^2 * scalarMagnetization βₛ μ t z ^ 2 ∧
      S ∈ Icc 0 a

def shortTwigTree {l : ℕ} (τ : Fin l → Level) (slot : Fin l) (side : Bool)
    (U : CompactTree (Name (JointName l))) (p : Level)
    (L R : CompactTree (Name (JointName l))) : CompactTree (Name (JointName l)) :=
  let c := fun (i : Fin l) (b : Bool) =>
    if i = slot ∧ b = side then U else CompactTree.twig (.inl (some i,b))
  (List.finRange l).foldr (fun i T =>
    .fork (τ i) (.cons (c i false) (.cons (c i true) (.cons T .nil))))
    (.fork p (.cons L (.cons R .nil)))

def shortTwigGroup {l n : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (τ : Fin l → Level) (G : JointTest l D.N) (slot : Fin l)
    (i j : ℕ) (side swap ex ey : Bool) (s p : Level) : ℝ :=
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let a : JointName l := (none,false)
  let b : JointName l := (none,true)
  let e : JointName l := (some slot,side)
  let l₀ : Name (JointName l) := if swap then mark j (!ey) else mark i (!ex)
  let r₀ : Name (JointName l) := if swap then mark i (!ex) else mark j (!ey)
  (CompactTree.twig (.inl e)).run w (τ slot) [mark i ex,mark j ey] fun U =>
    let T := shortTwigTree τ slot side U
    let P := productMoment D ht G {i,j}
      (T p (.leaf (l₀ ::ₘ Sum.inl a ::ₘ 0)) (.leaf (r₀ ::ₘ Sum.inl b ::ₘ 0)))
    let C := (CompactTree.twig (.inl a)).choose w l₀ s fun L =>
      (CompactTree.twig (.inl b)).choose w r₀ s fun R =>
        scalarFactor Q D.profile.val (pair a b) {i,j} (T s L R)
    C * P

def ShortTwigOrderedStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ L₀ G₀ : ℝ, 16 ≤ L₀ ∧ 0 ≤ G₀ ∧
    ShortBandFamily K B top C Cw Q Cv L₀ (fun O D h U =>
      ShortBandGeometry O D top h K.far Cv U →
      ∀ (n : ℕ) (hn : 0 < n), D.N = n+1 → ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1)
        (hc : WeakClock D),
      let r := radius D.N
      let A := D.ρ / hardStart D.N
      let H := rankWidth r A
      let W := UpperFlank.width r A
      let S := earlyLongKeep D h K.far C
      let η := earlyLongBand O D top C h K.far U
      let cells := actualCurvaturePairCell D h S (3*C) K.far Cv H W (nativeNearHeight D)
      ∀ g < recoveryDepth A,
      let π := orderedGeneration η cells g
      let χ := selectedPairList π (pairRank η) η r A (shortResponseDepth D.N) 0
      ActualOrderedGeometry D η S H W (nativeNearHeight D) π →
      ∀ i j : ℕ, i ≠ j → ∀ side swap ex ey : Bool,
      let F := fun z : Level × Level =>
        let G : JointTest 1 D.N := fun y =>
          centeredPairClipAt D H z.2 (y (some 0,false)) (y (some 0,true))
        let V := shortTwigGroup D ht.1 (CompactRow.ofTrial D hn ht hc)
          (fun _ => z.2) G 0 i j side swap ex ey
        V z.2 z.2 - V z.1 z.1
      Integrable F χ ∧ listAbs χ F ≤
        G₀ * (1 + Real.log A)^2 * (r^4 * A^(-(3/100:ℝ)) + H / clockMass D.N D.β D.ρ))

def shortTwigTest {l : ℕ} (D : Trial) (τ : Fin l → Level) (G : JointTest l D.N)
    (m a : ℕ) (W S Θ : ℝ) : Prop :=
  let X := fun (j : Fin l) (y : JointName l → Configuration D.N) =>
    overlap D.N (y (some j,false)) (y (some j,true)) - expectedSelfOverlap D (τ j)
  IgnoresMovingPair (D := D) G (none,false) (none,true) ∧
  (∀ y, |G y| ≤ (2:ℝ)^(a*(m+1)^2) * ∏ j, (1 + |X j y|/W)) ∧
  (m = 0 → ∃ j : Fin l, ∀ y, S * |G y| ≤ (2:ℝ)^a * Θ *
    (|X j y| + replicaMoment D (τ j) 1 1))

def ShortTwigShiftStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] {β : ℝ}, 1 < β →
    ∀ (K : Constants β) (B a : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ (L₀ C₀ : ℝ) (k : ℕ), 16 ≤ L₀ ∧ 0 ≤ C₀ ∧
    ShortBandFamily K B top C Cw Q Cv L₀ (fun O D h U =>
      ShortBandGeometry O D top h K.far Cv U →
      ∀ (n : ℕ) (hn : 0 < n), D.N = n+1 → ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1)
        (hc : WeakClock D),
      let r := radius D.N
      let A := D.ρ / hardStart D.N
      let W := UpperFlank.width r A
      let d := shortResponseDepth D.N
      let v := bandValue D.s h
      ∀ (ζ : Measure Level) [IsFiniteMeasure ζ] (χ : Measure Z) [IsFiniteMeasure χ],
      ζ ≤ earlyLongOriginal O D top h K.far U →
      ∀ (x : Z → ℝ) (q : Z → Level) (b m l : ℕ),
      Measurable x → Measurable q → χ.map x ≤ scheduledRankLaw ζ r A d b → χ.map q ≤ ζ →
      (b:ℝ) ≤ (2*(Cv+1))*ell D.N → m ≤ d → l ≤ m+2 →
      (∀ᵐ z ∂χ, q z ≤ rankMark ζ 0 (x z) ∧
        cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
      ∀ u : Fin l → Option ℝ, (∀ i s, u i = some s → s ∈ Icc 0 (upperRankShift r A m / 2)) →
      let τ := fun z i => rankHistoryMark ζ x q (u i) z
      let p := rankMark ζ (upperRankShift r A m) ∘ x
      let p' := rankMark ζ (2*upperRankShift r A m) ∘ x
      let δ := shortClockGap D ζ x r A m
      (∀ᵐ z ∂χ, Monotone (τ z) ∧
        ∀ i, upperShift r A m ≤ fineDensity A v * ((p z:ℝ) - τ z i) ∧
          (p' z:ℝ) - τ z i ≤ upperTotalSpan r A b m) →
      ∀ S Θ : ℝ, 0 < S → 0 < Θ →
      ∀ G : Z → JointTest l D.N, (∀ y, Measurable (fun z => G z y)) →
      (∀ᵐ z ∂χ, shortTwigTest D (τ z) (G z) m a W S Θ) →
      ∀ (slot : Fin l) (i j : ℕ), i ≠ j → ∀ side swap ex ey : Bool,
      let V := fun z => shortTwigGroup D ht.1 (CompactRow.ofTrial D hn ht hc)
        (τ z) (G z) slot i j side swap ex ey
      let E := fun z => V z (p' z) (p' z) - V z (p' z) (p z)
      let L := fun z => (V z (p' z) (p z) - V z (p z) (p z)) / δ z
      let Kₘ := (2:ℝ)^(k*(m+1)^2)*shortPolynomial b
      Integrable E χ ∧ Integrable L χ ∧
      listAbs χ E ≤ Kₘ*A^100 / clockMass D.N D.β D.ρ ∧
      (m = 0 → S * listAbs χ L ≤ C₀ * Θ * r^3 * A^(-(1/10:ℝ))) ∧
      (1 ≤ m → listAbs χ L ≤ Kₘ * A^4 * r^2))

end
end SKSharp
