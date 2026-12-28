module
public import UpperTailField

@[expose] public section

open MeasureTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.TwoCopy
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} {β a t ρ R : ℝ}

theorem split_at (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ {a R r : ℝ}, driftAdmissible n β a R → radius n ≤ r → r ≤ R → r ≤ 1/2 →
        ∀ (μ : Paper.ParisiMeasure) (q : Level),
        let t : ℝ := 1-r^2
        let ht : t ≤ 1 := sub_le_self _ (sq_nonneg _)
        (∫ ω, splitMass μ β t a ht q (J.q+K*Real.sqrt R) ω
          ∂vectorMeasureDisorderTilt (n := n) μ β t a) ≤
          Real.sqrt (((n:ℝ)+1)*Real.exp (-((n:ℝ)*radius n^4)/(64*(1+|β|)^2))) +
          ((n:ℝ)+1)*Real.exp (-(n:ℝ)*radius n^2) := by
  obtain ⟨K,hK,h⟩ := tail_of_quartic_at hβ (quartic hβ J) (4*(16*β^2+2))
  refine ⟨K,hK,?_⟩
  intro n hn a R r ha h₀ h₁ hs μ q
  let t : ℝ := 1-r^2
  let u := J.q+K*Real.sqrt R
  have hn' : 0 < n := by omega
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hr := (radius_pos hn').trans_le h₀
  have ht : t ≤ 1 := sub_le_self _ (sq_nonneg _)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (pow_le_one₀ hr.le (by linarith))
  obtain ⟨E,hE,hp,hG⟩ := h n hn R (h₀.trans h₁)
  let B := ((n:ℝ)+1)*Real.exp (-(4*(16*β^2+2))*n*r^2/4)
  have hgood (g : Couplings n) (hg : g ∉ E) : (tailMass β g u)^(Real.sqrt t/2) ≤ B := by
    apply reduceTail hn₀ hr hs (tailMass_nonneg ..)
    exact (hG _ hg).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hr.le h₁ 2)
        (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) hn₀))) (by positivity))
  refine (splitMass_integral μ β a ht ht₀ q u hE (by unfold B; positivity) hgood).trans ?_
  refine add_le_add (exceptional_at hn' μ ht ha hE hp) ((fieldBudget (β := β) hn₀ hr).trans_le ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (radius_pos hn').le h₀ 2) (neg_nonpos.mpr hn₀))) (by positivity)

theorem high_at (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ {a R ρ : ℝ}, driftAdmissible n β a R → radius n^2 ≤ ρ → ρ ≤ R^2 → 0 ≤ R → ρ ≤ 1/4 →
        ∀ (μ : Paper.ParisiMeasure) (q : Level) (ht : 1-ρ ≤ 1),
        (vectorConditionalReplicaLaw (n:=n) μ β (1-ρ) a ht q).real
          {z | J.q+K*Real.sqrt R ≤ QuantitativePaper.overlap n z.2.1 z.2.2} ≤ radius n^d := by
  obtain ⟨K,hK,h⟩ := split_at hβ J
  refine ⟨K,hK,fun d => ?_⟩
  filter_upwards [tailDecay β d,eventually_ge_atTop (2:ℕ)] with n hd hn
  intro a R ρ ha hr hR hR₀ hρ μ q ht
  have hpos := (sq_nonneg _).trans hr
  have hs := h n hn ha (Real.le_sqrt_of_sq_le hr) (Real.sqrt_le_iff.mpr ⟨hR₀,hR⟩)
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩) μ q
  dsimp only at hs
  simp only [Real.sq_sqrt hpos] at hs
  rw [replicaTail_eq]
  have hr' := radius_pos (show 0 < n by omega)
  exact hs.trans ((add_le_add_left (le_mul_of_one_le_left (Real.sqrt_nonneg _)
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ ((1+|β|)^2/β^2)*radius n^3))) _).trans hd)

end
end SKSharp.TwoCopy
