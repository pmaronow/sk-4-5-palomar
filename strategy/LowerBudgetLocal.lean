module
public import LowerBudgetValid
public import LowerBudgetEnvelope

@[expose] public section

open MeasureTheory Set SKUpper Filter
open scoped ENNReal

namespace SKSharp.BudgetScale
noncomputable section
open SKSharp.Path

set_option maxHeartbeats 1600000 in
theorem budget_of_local_moments {T : Type*} [MeasurableSpace T]
    {H D₀ A C c : ℝ} (hH : 0 < H) (hD₀ : 0 ≤ D₀) (hC : 1 ≤ C) (hc : 0 < c)
    (J p : ℕ) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ j d : ℕ, j+1 ≤ J*(d+1) → ((d:ℝ)+1) ≤ D₀*(ell n)^(1/3:ℝ) →
      ∀ {D : Trial} {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level}
        {W L v K E : ℝ},
        2 ≤ D.N → 0 < D.ρ → Measurable f → radius n ≤ W → 0 < v → 0 ≤ K →
        c/(radius n)^3 ≤ clockMass D.N D.β D.ρ →
        (∀ᵐ z ∂χ, (f z:ℝ)+Real.sqrt (radius n) ≤ 1) →
        (∀ᵐ z ∂χ, v ≤ cdf D (f z)) →
        Even (j+1) → Delay.Marginal χ (fun z => (f z:ℝ)) L →
        χ.map f ≤ ENNReal.ofReal K • freeMeasure D →
        L ≤ C*(ell n)^p → v⁻¹ ≤ C*(ell n)^p → K ≤ C*(ell n)^p →
        E ≤ C*(ell n)^p*(radius n)^3 →
        MomentBound (law D) (2*order n+2) (collect χ f (innovation D)) E →
        (∀ᵐ z ∂χ, ∀ k : ℕ, 2 ≤ k →
          MomentBound (law D) k (fun ω => Y D (f z) ω/W) (H*(k:ℝ)^7) ∧
            replicaMoment D (f z) W k ≤ (H*(k:ℝ)^7)^k) →
        ∃ a : Budget, a.Valid D χ f ∧ a.h = Real.sqrt (radius n) ∧ a.w = W ∧
          a.j = j ∧ a.R = (H*((j:ℝ)+1)^7)^(j+1) ∧
          Moving.primary a (threshold n) ≤ (2:ℝ)^(P*(d+1)^2) ∧
          Moving.secondary a (threshold n) ≤ (radius n)^(A*((d:ℝ)+1)) := by
  obtain ⟨P,hP⟩ := sharp_primary hH.le J
  let T₀ := max (12*(J:ℝ)*D₀) (3*(2*(J:ℝ)*D₀+21))
  let B₀ := max 1 (H*T₀^7)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  refine ⟨P,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    budgetEnvelope_eventually (A:=A) (Nat.cast_nonneg (α:=ℝ) J) hD₀ hC hB₀ hc p 21]
    with n hn hnEnv
  intro j d hj hd D χ hχ f W L v K E hN hρ hf hW hv hK hMass hHead hCDF hEven hMarginal
    hDom hL hV hK' hE hInnovation hMoment
  let m := order n
  let l := cutoff n
  let B := B₀*(ell n)^21
  let R := (H*((j:ℝ)+1)^7)^(j+1)
  have hJ : (j:ℝ)+1 ≤ (J:ℝ)*((d:ℝ)+1) := by exact_mod_cast hj
  have hJ₂ : 2 ≤ j+1 := by obtain ⟨s,hs⟩ := hEven; omega
  have hP₂ : 2 ≤ 2*((j+1)*(2*m+2)) := Nat.le_mul_of_pos_right 2
    (Nat.mul_pos (by omega) (by omega))
  have hL₂ : 2 ≤ l := by
    have h : (2:ℝ) ≤ (l:ℝ) := by linarith only [(cutoff_bounds hn).1,ell_ge_one hn]
    exact_mod_cast h
  have hH₂ : 2 ≤ (2*j+l)*(m+1) :=
    (hL₂.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨_,_,hScore,hHigh⟩ := orderEnvelope hn (Nat.cast_nonneg (α:=ℝ) J) hD₀ hJ hd
  have hCoarse (k : ℕ) (hk : (k:ℝ) ≤ T₀*(ell n)^3) : H*(k:ℝ)^7 ≤ B := by
    calc
      _ ≤ H*(T₀*(ell n)^3)^7 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _) hH.le
      _ = (H*T₀^7)*(ell n)^21 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans (ell_ge_one hn)) _)
  have hScoreB : H*((2*((j+1)*(2*m+2)):ℕ):ℝ)^7 ≤ B := hCoarse _
    (hScore.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans (ell_ge_one hn)) _)))
  have hHighB : H*((((2*j+l)*(m+1)):ℕ):ℝ)^7 ≤ B := hCoarse _
    (hHigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans (ell_ge_one hn)) _)))
  have hLocal : ∀ᵐ z ∂χ,
      MomentBound (law D) (2*((j+1)*(2*m+2))) (fun ω => Y D (f z) ω/W) B ∧
      replicaMoment D (f z) W (2*((j+1)*(2*m+2))) ≤ B^(2*((j+1)*(2*m+2))) ∧
      MomentBound (law D) ((2*j+l)*(m+1)) (fun ω => Y D (f z) ω/W) B := by
    filter_upwards [hMoment] with z hz
    obtain ⟨hS,hR⟩ := hz _ hP₂
    exact ⟨hS.enlarge hScoreB,
      hR.trans (pow_le_pow_left₀ hS.nonneg hScoreB _), (hz _ hH₂).1.enlarge hHighB⟩
  have hMean : (∫ z, ∫ ω, |Y D (f z) ω/W|^(j+1) ∂law D ∂χ) ≤ R := by
    calc
      _ ≤ ∫ _ : T, R ∂χ := integral_mono_of_nonneg
        (.of_forall fun _ => integral_nonneg fun _ => by positivity) (integrable_const _)
        (hMoment.mono fun _ hz => by simpa only [R,Nat.cast_add,Nat.cast_one] using (hz _ hJ₂).1.bound)
      _ ≤ R := by
        rw [integral_const,smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) hMarginal.mass
  obtain ⟨hB,hv₀,hClock,hOrder,hPri,hSec⟩ :=
    hnEnv j d hJ hd W L v K E R hW hMarginal.bound hv hK hInnovation.nonneg hL hV hK' hE
  have hW' : (root n)^100 ≤ W := by rwa [root_pow]
  have hMass' : c/(root n)^300 ≤ clockMass D.N D.β D.ρ := by
    rw [show (300:ℕ)=100*3 by decide,pow_mul,root_pow]
    exact hMass
  have hHead' : ∀ᵐ z ∂χ, (f z:ℝ)+(root n)^50 ≤ 1 := by rwa [root_sqrt]
  have h := balanced_valid hN hρ hf (root_pos hn) hB hW' hv₀ hc hMass' hClock hOrder
    hHead' hCDF hEven hMarginal hK hDom hInnovation (hLocal.mono fun _ hz => hz.1)
    (hLocal.mono fun _ hz => hz.2.1) (hLocal.mono fun _ hz => hz.2.2) hMean
  exact ⟨_,h,root_sqrt n,rfl,rfl,rfl,hPri.trans (hP hj),hSec⟩

end
end SKSharp.BudgetScale
