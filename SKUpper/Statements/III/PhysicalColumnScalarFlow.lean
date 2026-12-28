module
public import SKUpper.Definitions.Local.III.ScalarColumnFlow

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace SKUpper

def PhysicalColumnScalarForwardStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N →
    ∀ (W dW : ℝ → ℝ → ℝ) (a b₀ b₁ x : ℝ),
      0 ≤ a → a ≤ b₀ → b₀ ≤ b₁ → b₁ ≤ 1 → ScalarColumnTimeTest W dW b₀ b₁ →
        let g := fun w => scalarColumnTransition D a w
          (fun y => dW w y + scalarColumnGenerator D w (W w) y) x
        IntervalIntegrable g volume b₀ b₁ ∧
        scalarColumnTransition D a b₁ (W b₁) x - scalarColumnTransition D a b₀ (W b₀) x =
          ∫ w in b₀..b₁, g w

def PhysicalColumnScalarBackwardJetsStatement : Prop :=
  (∀ (D : Trial), 2 ≤ D.N →
    ∀ (W : ℝ → ℝ), (∀ j : ℕ, ContDiff ℝ j W ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖iteratedDeriv j W x‖ ≤ B) →
      ∀ (a₀ a₁ b x : ℝ), 0 ≤ a₀ → a₀ ≤ a₁ → a₁ ≤ b → b ≤ 1 →
        let g := fun w => scalarColumnGenerator D w (scalarColumnTransition D w b W) x
        IntervalIntegrable g volume a₀ a₁ ∧
        scalarColumnTransition D a₁ b W x - scalarColumnTransition D a₀ b W x =
          -(∫ w in a₀..a₁, g w)) ∧
  ∀ (β : ℝ), 1 < β → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial), D.β = β → 2 ≤ D.N →
      (∀ w ∈ Icc (0 : ℝ) 1, ContDiff ℝ j (scalarColumnGradient D w) ∧
        ∀ x, ‖iteratedDeriv j (scalarColumnGradient D w) x‖ ≤ C) ∧
      ∀ (a b B : ℝ) (W : ℝ → ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ B →
        ContDiff ℝ j W → (∀ r ≤ j, ∀ x, ‖iteratedDeriv r W x‖ ≤ B) →
        ContDiff ℝ j (scalarColumnTransition D a b W) ∧
        ∀ x, ‖iteratedDeriv j (scalarColumnTransition D a b W) x‖ ≤ C * B

def PhysicalColumnScalarGradientSquareStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N →
    let u := scalarColumnGradient D
    let f := fun w y => (u w y)^2
    let quadratic := fun w y => scalarSpeed D * (deriv (u w) y)^2
    (∀ (a b x : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      let Du := fun w => scalarColumnGenerator D w (u w) x
      let Df := fun w => quadratic w x - scalarColumnGenerator D w (f w) x
      IntervalIntegrable Du volume a b ∧ IntervalIntegrable Df volume a b ∧
      u b x - u a x = -(∫ w in a..b, Du w) ∧ f b x - f a x = ∫ w in a..b, Df w) ∧
    ∀ (a b x : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      let g := fun w => scalarColumnTransition D a w (quadratic w) x
      IntervalIntegrable g volume a b ∧
      scalarColumnTransition D a b (u b) x = u a x ∧
      scalarColumnTransition D a b (f b) x - f a x = ∫ w in a..b, g w

def PhysicalColumnScalarFlowProductStatement : Prop :=
  PhysicalColumnScalarForwardStatement ∧
  PhysicalColumnScalarBackwardJetsStatement ∧
  PhysicalColumnScalarGradientSquareStatement

end SKUpper
