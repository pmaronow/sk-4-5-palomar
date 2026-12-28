module
public import LowerSignedChain

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

theorem near_mass_compact_extend {D : Trial} {a b : Level} {c d K η : ℝ}
    (hK : 0 ≤ K) (hη : 0 < η) (ha : c ≤ (a:ℝ)) (hb : (b:ℝ)+η ≤ d)
    (hDensity : ∀ {x y : Level} {δ : ℝ}, 0 ≤ δ → x ≤ y → c ≤ (x:ℝ) → (y:ℝ)+δ ≤ d →
      (D.profile.val : Measure Level).real (Energy.nearSupport δ x y) ≤ K*((y:ℝ)+δ-(x:ℝ))) :
    ∀ δ : ℝ, 0 < δ → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D.profile.val : Measure Level).real (Energy.nearSupport δ x y) ≤
        max K (1/η)*((y:ℝ)-(x:ℝ)+δ) := by
  intro δ hδ x hx y hy hxy
  have hW : 0 ≤ (y:ℝ)-(x:ℝ)+δ := by linarith only [show (x:ℝ) ≤ y from hxy,hδ]
  by_cases hδ' : δ ≤ η
  · have hf : (y:ℝ)+δ ≤ d := (add_le_add (show (y:ℝ) ≤ b from hy.2) hδ').trans hb
    have hm := hDensity hδ.le hxy (ha.trans hx.1) hf
    rw [show (y:ℝ)+δ-(x:ℝ) = (y:ℝ)-(x:ℝ)+δ by ring] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
  · have hd' : η ≤ (y:ℝ)-(x:ℝ)+δ := by linarith only [lt_of_not_ge hδ',show (x:ℝ) ≤ y from hxy]
    calc
      _ ≤ 1 := measureReal_le_one
      _ = (1/η)*η := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right _ _) hd' hη.le (hK.trans (le_max_left _ _))

end
end SKSharp.LowerChain
