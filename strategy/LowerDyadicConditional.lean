module
public import LowerLagDirections

@[expose] public section

open MeasureTheory ProbabilityTheory Finset SKUpper QuantitativePaper Set
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1200000

theorem directionalSquare_bounds (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    directionalSquare D q v ω ∈ Set.Icc 0 (4*‖v‖^2) := by
  rw [directionalSquare_eq_mul]
  exact ⟨mul_nonneg (sq_nonneg _) (exit_proj_bounds D q v ω).1,
    (mul_le_mul_of_nonneg_left (exit_proj_bounds D q v ω).2 (sq_nonneg _)).trans_eq (mul_comm _ _)⟩

theorem conditionalDirectionalSquare_bounds (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    conditionalDirectionalSquare D q v ω ∈ Set.Icc 0 (4*‖v‖^2) := by
  unfold conditionalDirectionalSquare
  exact ⟨mul_nonneg (sq_nonneg _) (normalizedCovariance_bounds D q v ω).1,
    (mul_le_mul_of_nonneg_left (normalizedCovariance_bounds D q v ω).2 (sq_nonneg _)).trans_eq
      (mul_comm _ _)⟩

theorem directionalSquare_joint (D : Trial) :
    Measurable (fun z : Level × Field D.N × Point D =>
      directionalSquare D z.1 z.2.1 z.2.2) := by
  let Ω := Level × Field D.N × Point D
  have hv : Measurable (fun z : Ω => z.2.1) := measurable_fst.comp measurable_snd
  have hp : Measurable (fun z : Ω => (z.1,z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact (hv.inner ((residual_uncurry D).comp hp)).pow_const 2

theorem conditionalDirectionalSquare_joint (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Field D.N × Point D =>
      conditionalDirectionalSquare D z.1 z.2.1 z.2.2) := by
  let Ω := Level × Field D.N × Point D
  have hv : Measurable (fun z : Ω => z.2.1) := measurable_fst.comp measurable_snd
  exact (hv.norm.pow_const 2).mul (normalizedCovariance_uncurry D hρ)

private theorem directionalSquare_integrable {D : Trial} {q : Level}
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {V : Point D → Field D.N}
    (hV : Measurable[past D q] V) {C : ℝ} (hC : ∀ ω, ‖V ω‖ ≤ C) :
    Integrable (fun ω => directionalSquare D q (V ω) ω) (law D) := by
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hm := ((hV.mono (pastLe hN hρ q) le_rfl).inner (𝕜 := ℝ) (residualMeas hN hρ q)).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable (4*C^2) (.of_forall fun ω => ?_)
  change ‖directionalSquare D q (V ω) ω‖ ≤ _
  have h := directionalSquare_bounds D q (V ω) ω
  rw [Real.norm_of_nonneg h.1]
  exact h.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2) (by norm_num))

def firstDirection (D : Trial) (d : ℝ) (q : Level) (ω : Point D) : Field D.N :=
  realPath D ((q:ℝ)-d/2) ω

def lastDirection (D : Trial) (d : ℝ) (j : ℕ) (q : Level) (ω : Point D) : Field D.N :=
  x D q ω-realPath D ((q:ℝ)-2*dyadicLag d j) ω

theorem dyadicDirectionalSquare (D : Trial) (d : ℝ) (j : ℕ) (q : Level) (ω : Point D) :
    directionalSquare D q (x D q ω) ω ≤
      3*directionalSquare D q (firstDirection D d q ω) ω +
      3*(j:ℝ)*(∑ i ∈ range j, directionalSquare D q (lagStep D (dyadicLag d i) (q:ℝ) ω) ω) +
      3*directionalSquare D q (lastDirection D d j q ω) ω := by
  simpa only [directionalSquare,firstDirection,lastDirection,realPath,projIcc_val] using
    dyadicLag_inner_sq_le D d (q:ℝ) j ω (residual D q ω)

theorem dyadicConditionalSquare (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {d : ℝ} (hd : 0 < d) (j : ℕ) (q : Level) :
    ∀ᵐ ω ∂law D,
      conditionalDirectionalSquare D q (x D q ω) ω ≤
        3*conditionalDirectionalSquare D q (firstDirection D d q ω) ω +
        3*(j:ℝ)*(∑ i ∈ range j, conditionalDirectionalSquare D q (lagStep D (dyadicLag d i) (q:ℝ) ω) ω) +
        3*conditionalDirectionalSquare D q (lastDirection D d j q ω) ω := by
  let P := law D
  let m := past D q
  let F := fun ω => directionalSquare D q (x D q ω) ω
  let A := fun ω => directionalSquare D q (firstDirection D d q ω) ω
  let B := fun i ω => directionalSquare D q (lagStep D (dyadicLag d i) (q:ℝ) ω) ω
  let C := fun ω => directionalSquare D q (lastDirection D d j q ω) ω
  have hX := x_past D hN hρ (le_rfl : q ≤ q)
  have hA : Measurable[past D q] (firstDirection D d q) :=
    realPath_past D hN hρ (sub_le_self _ (div_nonneg hd.le (by norm_num : (0:ℝ) ≤ 2)))
  have hC : Measurable[past D q] (lastDirection D d j q) :=
    hX.sub (realPath_past D hN hρ (sub_le_self _ (mul_nonneg (by norm_num) (dyadicLag_pos hd j).le)))
  have hB (i : ℕ) : Measurable[past D q] (lagStep D (dyadicLag d i) (q:ℝ)) :=
    lagStep_past D hN hρ (dyadicLag_pos hd i).le (sub_le_self _ (dyadicLag_pos hd i).le)
  have hAb (ω : Point D) : ‖firstDirection D d q ω‖ ≤ 1 := realPath_norm D _ _
  have hCb (ω : Point D) : ‖lastDirection D d j q ω‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (meanNorm D q ω) (realPath_norm D _ _)).trans_eq (by norm_num))
  have hAi : Integrable A P := directionalSquare_integrable hN hρ hA hAb
  have hBi (i : ℕ) : Integrable (B i) P :=
    directionalSquare_integrable hN hρ (hB i) (lagStep_norm D _ _)
  have hCi : Integrable C P := directionalSquare_integrable hN hρ hC hCb
  have hFi : Integrable F P := directionalSquare_integrable hN hρ hX (meanNorm D q)
  let S : Point D → ℝ := ∑ i ∈ range j, B i
  let H : Point D → ℝ := ((3:ℝ) • A+(3*(j:ℝ)) • S)+(3:ℝ) • C
  have hSi : Integrable S P := by
    have he : S = fun ω => ∑ i ∈ range j, B i ω := by
      funext ω
      exact Finset.sum_apply ω (range j) B
    rw [he]
    exact integrable_finsetSum (range j) (fun i _ => hBi i)
  have hHi : Integrable H P := ((hAi.smul 3).add (hSi.smul (3*(j:ℝ)))).add (hCi.smul 3)
  have hle : P[F|m] ≤ᵐ[P] P[H|m] := condExp_mono hFi hHi (.of_forall fun ω => by
    simpa only [H,Pi.add_apply,Pi.smul_apply,smul_eq_mul,S,Finset.sum_apply] using
      dyadicDirectionalSquare D d j q ω)
  have hH := condExp_add (m := m) ((hAi.smul (3:ℝ)).add (hSi.smul (3*(j:ℝ)))) (hCi.smul (3:ℝ))
  have hS := condExp_add (m := m) (hAi.smul (3:ℝ)) (hSi.smul (3*(j:ℝ)))
  have hbs := condExp_finsetSum (μ:=P) (s:=range j) (fun i _ => hBi i) m
  have hBce (i : ℕ) := condExp_directionalSquare hN hρ (hB i) (lagStep_norm D _ _)
  filter_upwards [hle,hH,hS,hbs,condExp_smul (μ:=P) (3:ℝ) A m,
    condExp_smul (μ:=P) (3*(j:ℝ)) S m,condExp_smul (μ:=P) (3:ℝ) C m,
    condExp_directionalSquare hN hρ hX (meanNorm D q),condExp_directionalSquare hN hρ hA hAb,
    condExp_directionalSquare hN hρ hC hCb,ae_all_iff.mpr hBce]
    with ω hl hh hs hbs hsa hsb hsc hx ha hc hb
  change P[F|m] ω = _ at hx
  change P[A|m] ω = _ at ha
  change P[C|m] ω = _ at hc
  change P[H|m] ω = _ at hh
  change P[S|m] ω = _ at hbs
  have hb' (i : ℕ) : P[B i|m] ω = _ := hb i
  rw [hh,Pi.add_apply,hs,Pi.add_apply,hsa,hsb,hsc,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,hbs,Finset.sum_apply,hx,ha,hc] at hl
  simpa only [hb'] using hl

end
end SKSharp.Path
