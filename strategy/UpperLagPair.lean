module
public import UpperLag

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

def meshDirection (b : Bool) (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) : ℝ :=
  if b then conditionalDirectionalSquare D q v ω else directionalSquare D q v ω

def meshProjection (b : Bool) (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) : ℝ :=
  if b then normalizedCovariance D q v ω else Exit.proj v (residual D q ω)

theorem meshDirection_bound (b : Bool) (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    meshDirection b D q v ω ∈ Icc 0 (4*‖v‖^2) := by
  cases b
  · exact directionalSquare_bounds D q v ω
  · exact conditionalDirectionalSquare_bounds D q v ω

theorem meshProjection_bound (b : Bool) (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    meshProjection b D q v ω ∈ Icc 0 4 := by
  cases b
  · exact exit_proj_bounds D q v ω
  · exact normalizedCovariance_bounds D q v ω

theorem meshProjection_moment {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a p q : Level} (hap : a ≤ p) (hpq : p < q) {T : ℝ} (hT : 0 < T)
    (hR : T ≤ elapsedClock D p q) (k : ℕ) (hk : 0 < k) (b : Bool) :
    (∫ ω, meshProjection b D q (x D a ω) ω^k ∂law D) ≤ 10*k.factorial*(432/T)^k := by
  have hV := x_past D hN hρ hap
  refine le_trans (b := 10*k.factorial*(432/elapsedClock D p q)^k) ?_ ?_
  · cases b
    · simpa only [Measure.restrict_univ,probReal_univ,mul_one]
        using! projectedMoment hN hρ hpq hV (MeasurableSet.univ (m := past D p)) k
    · exact normalizedCovariance_moment hN hρ hpq hV k hk
  · have he := hT.trans_le hR
    gcongr

theorem meshDirection_dom {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a q : Level} (haq : a < q) (b : Bool) :
    ∀ᵐ ω ∂law D, meshDirection b D q (x D q ω) ω ≤
      3*meshProjection b D q (x D a ω) ω + 12*‖x D q ω - x D a ω‖^2 := by
  let d := 2*((q:ℝ)-a)
  have hd : 0 < d := mul_pos (by norm_num) (sub_pos.mpr haq)
  have h₁ : firstDirection D d q = x D a := by
    unfold firstDirection realPath
    rw [show (q:ℝ)-d/2 = a by dsimp [d]; ring,projIcc_val]
  have h₂ : lastDirection D d 0 q = fun ω => x D q ω - x D a ω := by
    unfold lastDirection realPath
    rw [show (q:ℝ)-2*dyadicLag d 0 = a by dsimp [d,dyadicLag]; ring,projIcc_val]
  have hs : ∀ᵐ ω ∂law D, meshDirection b D q (x D q ω) ω ≤
      3*meshDirection b D q (x D a ω) ω +
      3*meshDirection b D q (x D q ω - x D a ω) ω := by
    cases b
    · exact .of_forall fun ω => by
        simpa only [h₁,h₂,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using!
          dyadicDirectionalSquare D d 0 q ω
    · simpa only [h₁,h₂,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using!
        dyadicConditionalSquare D hN hρ hd 0 q
  filter_upwards [hs] with ω hω
  have h₃ : meshDirection b D q (x D a ω) ω ≤ meshProjection b D q (x D a ω) ω := by
    have he : meshDirection b D q (x D a ω) ω = ‖x D a ω‖^2*meshProjection b D q (x D a ω) ω := by
      cases b
      · exact directionalSquare_eq_mul D _ _ _
      · rfl
    rw [he]
    exact mul_le_of_le_one_left (meshProjection_bound b D _ _ ω).1
      (pow_le_one₀ (norm_nonneg _) (meanNorm D a ω))
  have h₄ := (meshDirection_bound b D q (x D q ω - x D a ω) ω).2
  linarith only [hω,h₃,h₄]

end
end SKSharp.Path
