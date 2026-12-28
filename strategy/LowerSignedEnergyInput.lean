module
public import LowerSignedChain
public import LowerChainPolynomial

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

theorem near_cut_input {D : Trial} {a b : Level} {l r K η v : ℝ}
    (hK : 0 < K) (hη : 0 < η) (hv : 0 < v)
    (ha : l ≤ (a:ℝ)) (hb : (b:ℝ)+η ≤ r)
    (hDensity : ∀ {x y : Level} {δ : ℝ}, 0 ≤ δ → x ≤ y → l ≤ (x:ℝ) → (y:ℝ)+δ ≤ r →
      (D.profile.val : Measure Level).real (Energy.nearSupport δ x y) ≤ K*((y:ℝ)+δ-(x:ℝ)))
    (n : ℕ) :
    let base := min η (v/(40*K))
    let δ := base/((n:ℝ)+2)
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (y:ℝ)-x ≤ δ →
      (D.profile.val : Measure Level).real (Energy.nearSupport δ x y) ≤ v/(20*((n:ℝ)+2)) := by
  let base := min η (v/(40*K))
  let p := (n:ℝ)+2
  let δ := base/p
  have hp : 1 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp₀ := zero_lt_one.trans_le hp
  have hbase : 0 < base := lt_min hη (by positivity)
  have hδ : 0 < δ := div_pos hbase hp₀
  have hd : δ ≤ η := (div_le_self hbase.le hp).trans (min_le_left _ _)
  dsimp only
  intro x hx y hy hxy hwidth
  change (D.profile.val : Measure Level).real (Energy.nearSupport δ x y) ≤ _
  have hy' : (y:ℝ)+δ ≤ r := (add_le_add (show (y:ℝ) ≤ b from hy.2) hd).trans hb
  have hx' : l ≤ (x:ℝ) := ha.trans hx.1
  have hEq : v/(20*p) = 2*K*(v/(40*K)/p) := by
    field_simp
    ring
  refine (hDensity hδ.le hxy hx' hy').trans ?_
  rw [hEq]
  have hδ' : δ ≤ v/(40*K)/p := div_le_div_of_nonneg_right (min_le_right _ _) hp₀.le
  have he : K*((y:ℝ)+δ-(x:ℝ)) ≤ (2*K)*δ := by
    nlinarith only [mul_le_mul_of_nonneg_left hwidth hK.le]
  exact he.trans (mul_le_mul_of_nonneg_left hδ' (by positivity))

theorem geom_clock_product {D : Trial} {W B : ℝ} {a b : Level}
    (hW : 0 < W) (i : ℕ) (h : (B/(W^2))/(2:ℝ)^i ≤ elapsedClock D a b) :
    B/(2:ℝ)^i ≤ elapsedClock D a b*W^2 := by
  apply (div_le_iff₀ (sq_pos_of_pos hW)).mp
  exact (le_of_eq (by ring)).trans h

end
end SKSharp.LowerChain
