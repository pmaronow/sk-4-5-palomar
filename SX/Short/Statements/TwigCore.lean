module
public import SX.Short.Statements.TwigData
public import UPhysicalTailBins
public import HeatChartFactor
public import EnergySpineNamedPlacement

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

namespace SKSharp.Twig
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

variable {f : Fixed} {l : ℕ} (b : Band f)

abbrev Pay {Z : Type} [MeasurableSpace Z] (χ : Measure Z) (g : Z → ℝ) (c : ℝ) :=
  Integrable g χ ∧ listAbs χ g ≤ c

def Trim : Prop :=
  ∀ᵐ q ∂b.η, ∀ k : ℕ, 2 ≤ k → k ≤ 20*(b.d+2) →
    replicaMoment b.D q b.W k ≤ (momentConstant f.top f.C*(k:ℝ)^7)^k

def Therm (C : ℝ) : Prop :=
  ∀ η : Measure Level, η ≤ b.η →
    Pay η (physicalThermalSquare b.D) (C*b.L/(b.M*b.v))

def Shell (C : ℝ) : Prop :=
  ∀ η : Measure Level, η ≤ b.η →
    ∀ y ∈ Icc (b.r*(b.A*b.v)^(-(1/3:ℝ))) (b.W*b.A),
      Pay η (fun q => 2*y*physicalSquareShellAt b.D y q) (C*b.L/b.M)

def Cube (C : ℝ) : Prop :=
  ∀ η : Measure Level, η ≤ b.η →
    Pay η (fun q => replicaMoment b.D q 1 3) (C*b.L^2/b.M)

def Predictor (C : ℝ) : Prop :=
  ∀ η : Measure Level, η ≤ b.η →
    Pay η (fun q => ∫ ω, |centeredSelf b.D q ω|^3 ∂physicalLaw b.D) (C*b.L^2/b.M)

def TrimStatement : Prop := ∀ f, Often f Trim

def ThermStatement : Prop := ∀ f, ∃ C : ℝ, 1 ≤ C ∧ Often f (fun b => Therm b C)

def ShellStatement : Prop := ∀ f, ∃ C : ℝ, 1 ≤ C ∧ Often f (fun b => Shell b C)

def PredictorStatement : Prop :=
  ∀ f, ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ, 1 ≤ C' ∧
    Often f (fun b => Trim b → Shell b C → Predictor b C')

def CubeStatement : Prop :=
  ∀ f, ∀ C K : ℝ, 1 ≤ C → 1 ≤ K → ∃ C' : ℝ, 1 ≤ C' ∧
    Often f (fun b => Trim b → Therm b C → Predictor b K → Cube b C')

abbrev Record (D : Trial) (l : ℕ) :=
  ((Fin l × Bool) → Configuration D.N) × (Bool → Configuration D.N)

abbrev Weight (D : Trial) (l : ℕ) := Kernel (Point D) (Record D l)
abbrev lifted {D : Trial} (y : Record D l) : JointName l → Configuration D.N :=
  fun z => match z.1 with
  | none => y.2 z.2
  | some i => y.1 (i,z.2)

abbrev Y (D : Trial) (τ : Fin l → Level) (i : Fin l) (y : Record D l) :=
  overlap D.N (y.1 (i,false)) (y.1 (i,true)) - expectedSelfOverlap D (τ i)

abbrev proj (D : Trial) (q p : Level) (j : Bool) (ω : Point D) (y : Record D l) :=
  ⟪unitSpin D (y.2 j),Path.x D p ω⟫_ℝ - expectedSelfOverlap D q

def PastLaw (D : Trial) (e : Arm l) (τ : Fin l → Level) (K : Weight D l) : Prop :=
  IsMarkovKernel K ∧
  (∀ t, (∀ i, τ i ≤ t) → ∀ y, Measurable[past D t] fun ω => (K ω).real {y}) ∧
  ∀ᵐ ω ∂Path.law D,
    (∀ j, (K ω).map (fun y => y.2 j) = draw D (τ e.slot) ω) ∧
    (∀ i, (K ω).map (fun y => (y.1 (i,false),y.1 (i,true))) =
      (draw D (τ i) ω).prod (draw D (τ i) ω)) ∧
    (∀ i, i ≠ e.slot → ∀ j,
      (K ω).map (fun y => (y.2 j,y.1 (i,false),y.1 (i,true))) =
        (draw D (τ e.slot) ω).prod ((draw D (τ i) ω).prod (draw D (τ i) ω)))

abbrev integrated {D : Trial} (K : Weight D l) (g : Point D → Record D l → ℝ) :=
  ∫ ω, ∫ y, g ω y ∂K ω ∂Path.law D

def Stencil (e : Arm l) (τ : Fin l → Level) (U : Tree l) (K : Weight b.D l) : Prop :=
  PastLaw b.D e τ K ∧ ∀ G : JointTest l b.D.N,
    IgnoresMovingPair (D := b.D) G (none,false) (none,true) →
    ∀ p, (∀ i, τ i ≤ p) →
      raw b e τ G p U = integrated K (fun ω y =>
        G (lifted y) * proj b.D (τ e.slot) p false ω y * proj b.D (τ e.slot) p true ω y)

def Increment : Prop :=
  ∀ (l : ℕ) (e : Arm l) (τ : Fin l → Level) (K : Weight b.D l), PastLaw b.D e τ K →
    ∀ G : JointTest l b.D.N, ∀ p p' : Level, (∀ i, τ i ≤ p) → p ≤ p' →
      let Z := fun s => integrated K (fun ω y =>
        G (lifted y) * proj b.D (τ e.slot) s false ω y * proj b.D (τ e.slot) s true ω y)
      let σ := fun (j : Bool) (ω : Point b.D) (y : Record b.D l) =>
        ⟪unitSpin b.D (y.2 j),Path.x b.D p' ω-Path.x b.D p ω⟫_ℝ
      Z p' - Z p = integrated K (fun ω y => G (lifted y)*σ false ω y*σ true ω y)

def IncrementStatement : Prop := ∀ (f : Fixed) (b : Band f), Increment b

def Pruned : Prop :=
  ∀ (l : ℕ) (e : Arm l) (τ : Fin l → Level) (K : Weight b.D l), PastLaw b.D e τ K →
    ∀ k : ℕ, 1 ≤ k →
    (∀ i, integrated K (fun _ y => |Y b.D τ i y|^k) = replicaMoment b.D (τ i) 1 k) ∧
    (∀ p, τ e.slot ≤ p → ∀ j,
      integrated K (fun ω y => |proj b.D (τ e.slot) p j ω y|^k) ≤
        replicaMoment b.D (τ e.slot) 1 k)

def PrunedStatement : Prop := ∀ (f : Fixed) (b : Band f), Pruned b

def Borel : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (l : ℕ) (e : Arm l) (τ : Z → Fin l → Level)
    (G : Z → JointTest l b.D.N) (s p : Z → Level), (∀ i, Measurable fun z => τ z i) →
    (∀ y, Measurable fun z => G z y) → Measurable s → Measurable p →
    ∀ χ : Measure Z, (∀ᵐ z ∂χ, Monotone (τ z) ∧ ∀ i, τ z i ≤ s z ∧ τ z i ≤ p z) →
      AEStronglyMeasurable (fun z => group b e (τ z) (G z) (s z) (p z)) χ

def BorelStatement : Prop := ∀ (f : Fixed) (b : Band f), Borel b

def Slope (k : ℕ) : Prop :=
  ∀ m l : ℕ, l ≤ m+2 → ∀ (e : Arm l) (τ : Fin l → Level), Monotone τ →
    ∀ U, e.valid (τ e.slot) U → ∀ s s' : Level, (∀ i, τ i ≤ s) → s ≤ s' →
      |coeff b e τ s U| ≤ 24 ∧ |coeff b e τ s' U - coeff b e τ s U| ≤ rate k m * b.slope s s'

def SlopeStatement : Prop := ∀ f, ∃ k : ℕ, ∀ b : Band f, Slope b k

def SumControl : Prop :=
  ∀ (l : ℕ) (e : Arm l) (τ : Fin l → Level), Monotone τ → ∀ G : JointTest l b.D.N,
    ∀ s s' p p' : Level, (∀ i, τ i ≤ s) → s ≤ s' → (∀ i, τ i ≤ p) → p ≤ p' →
    ∀ B : ℝ, 0 ≤ B →
    (∀ U, e.valid (τ e.slot) U →
      |coeff b e τ s' U * raw b e τ G p' U - coeff b e τ s U * raw b e τ G p U| ≤ B) →
    |group b e τ G s' p' - group b e τ G s p| ≤ 8*B

def SumControlStatement : Prop := ∀ f, ∀ b : Band f, SumControl b

def frame (e : Arm l) (τ : Fin l → Level) (U : Tree l) : Spine (Label l) :=
  let c := fun (i : Fin l) (d : Bool) =>
    if i = e.slot ∧ d = e.side then U else CompactTree.twig (.inl (some i,d))
  (List.finRange l).foldr (fun i S =>
    .fork (τ i) (.cons (c i false) (.cons (c i true) .nil)) S .nil) .hole

def Reads (e : Arm l) (τ : Fin l → Level) (U : Tree l) (K : Weight b.D l) : Prop :=
  let S := frame e τ U
  ∀ᵐ ω ∂Path.law b.D, K ω = (S.trialSideKernel b.D ω).map (fun y =>
    ((fun i => S.readSide y (.inl (some i.1,i.2))),fun d => S.readSide y (if d then e.y else e.x)))

def SideLawStatement : Prop :=
  ∀ (f : Fixed) (b : Band f) (l : ℕ) (e : Arm l) (τ : Fin l → Level), Monotone τ →
    ∀ U, e.valid (τ e.slot) U → ∃ K, Reads b e τ U K ∧ PastLaw b.D e τ K

def NamedStatement : Prop :=
  ∀ (f : Fixed) (b : Band f) (l : ℕ) (e : Arm l) (τ : Fin l → Level), Monotone τ →
    ∀ U, e.valid (τ e.slot) U → ∀ K, Reads b e τ U K → PastLaw b.D e τ K → Stencil b e τ U K

def Stencils (b : Band f) : Prop :=
  ∀ (l : ℕ) (e : Arm l) (τ : Fin l → Level), Monotone τ →
    ∀ U, e.valid (τ e.slot) U → ∃ K, Reads b e τ U K ∧ Stencil b e τ U K

def StencilStatement : Prop := ∀ (f : Fixed) (b : Band f), Stencils b

end
end SKSharp.Twig
