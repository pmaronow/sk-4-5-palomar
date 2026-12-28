module
public import QuantitativePaper.VectorStochasticTaylor
public import EnergyScoreJets

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

theorem measurable_spatial_fderiv_apply (G : VectorState n → ℝ)
    (hG : Measurable G) (hS : ∀ p, ContDiff ℝ 2 (fun x => G (p,x))) (v : Field n) :
    Measurable (fun p : VectorState n => fderiv ℝ (fun x => G (p.1,x)) p.2 v) := by
  let h := fun j : ℕ => (1:ℝ)/((j:ℝ)+1)
  have hpos (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall hpos⟩
  let X := fun j (p : VectorState n) => (h j)⁻¹*(G (p.1,p.2+h j • v)-G p)
  have hX (j : ℕ) : Measurable (X j) := by
    have ht : Measurable (fun p : VectorState n => (p.1,p.2+h j • v)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact measurable_const.mul ((hG.comp ht).sub hG)
  apply measurable_of_tendsto_metrizable hX
  apply tendsto_pi_nhds.mpr
  intro p
  have hd := hasDerivAt_on_affine_line (fun x => G (p.1,x)) (hS p.1) p.2 v 0
  have hh := hd.tendsto_slope_zero_right.comp hlim
  simpa only [X,Function.comp_def,zero_smul,add_zero,zero_add,sub_zero,smul_eq_mul] using hh

theorem finiteState_drift_remainder (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (r u : ℝ≥0) (hru : r ≤ u) (sample : VectorDisorderBrownianSample n) :
    ‖vectorFiniteState s β t ht u sample - vectorFiniteState s β t ht r sample -
      Real.sqrt ((1-t)*β^2) • disorderVectorBrownianIncrement r u sample‖ ≤
        ((1-t)*β^2)*Real.sqrt (n:ℝ)*((u:ℝ)-r) :=
  norm_vectorAdditiveState_increment_sub_noise_le (vectorFiniteDriftData s β t ht)
    (Real.sqrt ((1-t)*β^2)) 0 1 r u hru sample

theorem finiteState_spatial_remainder (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (G : VectorState n → ℝ) (hG : ∀ p, Differentiable ℝ (fun x => G (p,x)))
    (L K : ℝ≥0) (hL : ∀ p x, ‖fderiv ℝ (fun y => G (p,y)) x‖ ≤ L)
    (hK : ∀ p, LipschitzWith K (fderiv ℝ (fun y => G (p,y))))
    (r u : ℝ≥0) (hru : r ≤ u) (sample : VectorDisorderBrownianSample n) :
    let X := fun q => vectorFiniteState s β t ht q sample
    let Z := disorderVectorBrownianIncrement r u sample
    let c := (1-t)*β^2
    ‖G (sample.1,X u)-G (sample.1,X r)-
      fderiv ℝ (fun x => G (sample.1,x)) (X r) (Real.sqrt c • Z)‖ ≤
      (L:ℝ)*c*Real.sqrt (n:ℝ)*((u:ℝ)-r)+(K:ℝ)*c*‖Z‖^2 := by
  let X := fun q => vectorFiniteState s β t ht q sample
  let Z := disorderVectorBrownianIncrement r u sample
  let c := (1-t)*β^2
  let z := Real.sqrt c • Z
  let f := fun y => G (sample.1,y)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg β)
  have hf : LipschitzWith L f := lipschitzWith_of_nnnorm_fderiv_le (hG sample.1)
    (fun x => by exact_mod_cast hL sample.1 x)
  have hTaylor := firstTaylor_remainder_Banach f (hG sample.1) K (hK sample.1) (X r) z
  have hD : ‖X u - (X r + z)‖ ≤ c*Real.sqrt (n:ℝ)*((u:ℝ)-r) := by
    rw [sub_add_eq_sub_sub]
    exact finiteState_drift_remainder s β t ht r u hru sample
  have hSpace := (hf.norm_sub_le (X u) (X r+z)).trans
    (mul_le_mul_of_nonneg_left hD L.coe_nonneg)
  have hZ : ‖z‖^2 = c * ‖Z‖^2 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hc]
  rw [hZ] at hTaylor
  change ‖f (X u)-f (X r)-fderiv ℝ f (X r) z‖ ≤ _
  have he : f (X u)-f (X r)-fderiv ℝ f (X r) z =
      (f (X u)-f (X r+z))+(f (X r+z)-f (X r)-fderiv ℝ f (X r) z) := by abel
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add hSpace hTaylor)).trans_eq (by ring)

end
end SKSharp.Energy
