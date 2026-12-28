module
public import EnergyDetachedWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open SKSharp.Path SKSharp.Heat
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false

theorem sidePair_pow_le_multiple (D : Trial) (q : Level) (w : ℝ) (j : ℕ)
    {k : ℕ} (hk : 0 < k) (ω : Path.Point D) :
    (Path.sidePair D q w j ω)^k ≤ Path.sidePair D q w (k*j) ω := by
  let χ := (Path.draw D q ω).prod (Path.draw D q ω)
  let F : PairSpin D → ℝ := fun z => |(QuantitativePaper.overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^j
  have hχ : IsProbabilityMeasure χ := by unfold χ; infer_instance
  have hF : Integrable F χ := Integrable.of_finite
  have hi : Integrable (fun z => |F z|^k) χ := Integrable.of_finite
  have h := MomentBound.jensen (show χ.real univ ≤ 1 by rw [probReal_univ]) hF hi hk
  change |pathPairRead D q F ω|^k ≤ ∫ z, |F z|^k ∂χ at h
  rw [show pathPairRead D q F ω = Path.sidePair D q w j ω from pathPairRead_power D q w j ω,
    abs_of_nonneg (Path.sidePair_nonneg D q w j ω)] at h
  have hEq : (∫ z, |F z|^k ∂χ) = pathPairRead D q
      (fun z => |(QuantitativePaper.overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^(k*j)) ω := by
    apply integral_congr_ae
    exact .of_forall fun z => by
      change |F z|^k = |(QuantitativePaper.overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^(k*j)
      rw [abs_of_nonneg (by unfold F; positivity)]
      simp only [F,← pow_mul,mul_comm j k]
  rwa [hEq,pathPairRead_power] at h

theorem sidePair_projected_truncation (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (t q : Level) (w : ℝ) (j : ℕ) {k : ℕ} (hk : 1 ≤ k) {L : ℝ} (hL : 0 < L) :
    let H := (Path.law D)[Path.sidePair D q w j|Path.past D t]
    let T := fun ω => |H ω|^k/L^(k-1)
    Integrable T (Path.law D) ∧ (0 ≤ᵐ[Path.law D] T) ∧ (∀ᵐ ω ∂Path.law D, H ω ≤ L+T ω) ∧
      (∫ ω, T ω ∂Path.law D) ≤ (∫ ω, Path.sidePair D q w (k*j) ω ∂Path.law D)/L^(k-1) := by
  dsimp only
  let P := Path.law D
  let F := Path.sidePair D q w j
  let H := P[F|Path.past D t]
  let T := fun ω => |H ω|^k/L^(k-1)
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have h (m : ℕ) : MemLp (Path.sidePair D q w m) ⊤ P :=
    MemLp.of_bound ((Path.sidePair_meas D w m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((2/|w|)^m) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w m ω)]
        exact Path.sidePair_bound D q w m ω)
  have hHp : MemLp H ⊤ P := (h j).condExp le_top
  have hAp : MemLp (fun ω => |H ω|) ⊤ P := hHp.norm
  have hI := (Power.boundedPow hAp k).integrable le_top
  have hT := hI.div_const (L^(k-1))
  have hT₀ : ∀ ω, 0 ≤ T ω := fun ω => div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg hL.le _)
  change Integrable T P ∧ (0 ≤ᵐ[P] T) ∧ (∀ᵐ ω ∂P, H ω ≤ L+T ω) ∧
    (∫ ω, T ω ∂P) ≤ (∫ ω, Path.sidePair D q w (k*j) ω ∂P)/L^(k-1)
  refine ⟨hT,.of_forall hT₀,.of_forall ?_,?_⟩
  · intro ω
    by_cases he : H ω ≤ L
    · linarith only [he,hT₀ ω]
    · have hHL := lt_of_not_ge he
      have hH₀ := hL.trans hHL
      have hPow := pow_le_pow_left₀ hL.le hHL.le (k-1)
      have hMul := mul_le_mul_of_nonneg_left hPow hH₀.le
      rw [← pow_succ',Nat.sub_add_cancel hk] at hMul
      have hH : H ω ≤ T ω := by
        apply (le_div_iff₀ (pow_pos hL _)).mpr
        simpa only [abs_of_pos hH₀] using hMul
      linarith only [hH,hL]
  · have hK : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hF : Integrable (fun ω => ‖F ω‖ ^ (k:ℝ)) P := by
      refine ((Power.boundedPow (h j) k).integrable le_top).congr ?_
      exact .of_forall fun ω => by
        change _ = ‖F ω‖ ^ (k:ℝ)
        rw [Real.rpow_natCast,Real.norm_of_nonneg (Path.sidePair_nonneg D q w j ω)]
    have hProj := _root_.Integrable.norm_condExp_rpow_le (m := Path.past D t) hK hF
    simp only [Real.rpow_natCast,Real.norm_eq_abs] at hProj
    have hRaw : Integrable (fun ω => |F ω|^k) P := by simpa only [Real.rpow_natCast,Real.norm_eq_abs] using hF
    have hProj' : (∫ ω, |H ω|^k ∂P) ≤ ∫ ω, |F ω|^k ∂P := by
      refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
        (integrable_condExp (f:=fun ω => |F ω|^k) (m:=Path.past D t)) hProj).trans_eq ?_
      exact integral_condExp (Path.pastLe hN hρ t)
    have hM : (∫ ω, |F ω|^k ∂P) ≤ ∫ ω, Path.sidePair D q w (k*j) ω ∂P := by
      refine integral_mono hRaw ((h (k*j)).integrable le_top) fun ω => ?_
      rw [abs_of_nonneg (Path.sidePair_nonneg D q w j ω)]
      exact sidePair_pow_le_multiple D q w j (by omega) ω
    unfold T
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hProj'.trans hM) (pow_nonneg hL.le _)

end
end SKSharp.Energy
