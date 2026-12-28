module
public import HeatTree
public import FourPapersCommon.FiniteStateCascadeExpectations

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Multiset
open scoped BigOperators

namespace SKSharp.Heat.Cascade
noncomputable section

open FourPapersCommon SpinGlass.AT Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]
variable (d : Cascade S I X)

def feature (x : X) : FiniteStateField S := WithLp.toLp 2 (d.observation x)

@[simp] theorem feature_apply (x : X) (σ : S) : d.feature x σ = d.observation x σ := rfl

variable [Nonempty S]

private theorem next_gradient (n : ℕ) (H K : FiniteStateField S) :
    fderiv ℝ (d.potential (n+1)) H K = Real.exp (-d.mass n*d.potential (n+1) H) *
      average (d.edge n) (fun y => Real.exp (d.mass n*d.potential n y)*fderiv ℝ (d.potential n) y K) H := by
  rw [(hasFDerivAt_finiteStateGaussianTerminalCascade_succ d.energy d.mass
    (fun n => (d.mass_pos n).le) d.edge n H).fderiv]
  rw [finiteStateGaussianDifferential_apply_eq_integral _ _ _ (d.potential_contDiff_one n) 1
    (fun y => norm_fderiv_le_of_lipschitz ℝ (d.potential_lipschitz n))]
  rw [finiteStateGaussianStepLaw_eq_map_tilted _ _ _ (d.potential_contDiff_one n).continuous.measurable,
    integral_map (by fun_prop) (((d.potential_contDiff_one n).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).aestronglyMeasurable, integral_tilted]
  simp only [smul_eq_mul, div_eq_mul_inv]
  rw [show (∫ z, Real.exp (d.mass n*d.potential n (H+d.edge n z))
    ∂stdGaussian (FiniteStateGaussianInput I)) = _ from d.edge_normalizer n H]
  unfold average
  rw [neg_mul, Real.exp_neg, ← integral_const_mul]
  congr 1
  funext z
  ring

theorem value_twig (n : ℕ) (u : ℝ) (x : X) (H : FiniteStateField S) (hu : n=0 → u=1) :
    d.value n u (twig x n) H =
      Real.exp (u*d.potential n H) * fderiv ℝ (d.potential n) H (d.feature x) := by
  induction n generalizing u H with
  | zero =>
    rw [value_zero, hu rfl, one_mul, exp_terminal]
    rw [show d.potential 0 = gtStateLogPartition d.energy from rfl, fderiv_gtStateLogPartition_apply]
    simp only [twig, map_cons, map_zero, prod_cons, Multiset.prod_zero, mul_one, feature_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [gtStateGibbs, ← gtStatePartition]
    field_simp [gtStatePartition_ne_zero d.energy H]
  | succ n ih =>
    rw [value_succ, twig, node_cons, node_empty, next_gradient]
    have he (y : FiniteStateField S) : d.value n (d.mass n) (twig x n) y = _ :=
      ih (d.mass n) y (fun h => by rw [h,d.mass_one])
    unfold average
    simp only [he]
    rw [show (u-d.mass n)*d.potential (n+1) H =
      u*d.potential (n+1) H + (-d.mass n)*d.potential (n+1) H by ring, Real.exp_add]
    ring

theorem sum_control (n : ℕ) (u : ℝ) (hu : n=0 → u=1)
    {L : SumFn (Signed.Tree X n)} (hL : FiniteSum L) :
    Continuous (fun H => L (fun T => d.value n u T H)) ∧
      ∃ B ≥ 0, ∀ H, |L (fun T => d.value n u T H)| ≤ B*Real.exp (u*d.potential n H) := by
  induction hL with
  | point T => exact ⟨(d.value_control n u T hu).1,d.bound n T,d.bound_nonneg n T,
      (d.value_control n u T hu).2⟩
  | scale r _ ih =>
    obtain ⟨hc,B,hB,hb⟩ := ih
    refine ⟨hc.const_mul r,|r| * B,mul_nonneg (abs_nonneg _) hB,fun H => ?_⟩
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb H) (abs_nonneg _)
  | plus _ _ ih jk =>
    obtain ⟨hc,B,hB,hb⟩ := ih
    obtain ⟨hd,C,hC,hc'⟩ := jk
    refine ⟨hc.add hd,B+C,add_nonneg hB hC,fun H => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb H) (hc' H))

private theorem potential_shift (n : ℕ) (H K : FiniteStateField S) (t : ℝ) :
    HasDerivAt (fun q : ℝ => d.potential n (H+q • K))
      (fderiv ℝ (d.potential n) (H+t • K) K) t := by
  have hd := ((d.potential_contDiff_one n).differentiable (by norm_num)).differentiableAt.hasFDerivAt
    (x := H+t • K)
  simpa only [one_smul, Function.comp_def, id_eq] using
    hd.comp_hasDerivAt t (((hasDerivAt_id t).smul_const K).const_add H)

theorem shift (n : ℕ) (u : ℝ) (T : Signed.Tree X n) (hu : n=0 → u=1)
    (x : X) (H : FiniteStateField S) (t : ℝ) :
    HasDerivAt (fun q : ℝ => d.value n u T (H+q • d.feature x))
      (Signed.choose d.mass x n u T (fun B => d.value n u B (H+t • d.feature x))) t := by
  induction n generalizing u H t with
  | zero =>
    rw [hu rfl]
    simp only [value_zero, Signed.choose, one_mul, map_cons, prod_cons]
    apply HasDerivAt.fun_sum
    intro σ _
    have h := (((hasDerivAt_id t).mul_const (d.observation x σ)).const_add (H σ)).add_const
      (d.energy σ)
    convert h.exp.mul_const ((T.map (fun y => d.observation y σ)).prod) using 1
    · ext q
      rfl
    · simp only [id_eq, one_mul]
      change Real.exp (H σ+t*d.observation x σ+d.energy σ) * _ = _
      ring
  | succ n ih =>
    let K := d.feature x
    let v := d.mass n
    let A := H+t • K
    let E (q : ℝ) (T : Signed.Tree X n) := average (d.edge n) (d.value n v T) (H+q • K)
    let L (T : Signed.Tree X n) := Signed.choose d.mass x n v T
    have hL (T) : FiniteSum (L T) := finite_choose d.mass x n v T
    have hv : n=0 → v=1 := fun h => by dsimp only [v]; rw [h,d.mass_one]
    have hval (T : Signed.Tree X n) := d.value_control n v T hv
    have hE (T) : HasDerivAt (fun q => E q T) (L T (E t)) t := by
      obtain ⟨hc,B,hB,hbound⟩ := d.sum_control n v hv (hL T)
      have hd := hasDerivAt_average_shift (d.edge n) (d.potential_lipschitz n)
        (hval T).1 hc hB (hval T).2 hbound K H t
        (fun y q => ih v T hv y q)
      exact heat_step (hL T) (fun z Y => d.value n v Y (A+d.edge n z))
        (fun Y => integrable_average _ (d.potential_lipschitz n) (hval Y).1 (hval Y).2 A) hd
    have hU : HasDerivAt (fun q => d.potential (n+1) (H+q • K))
        (Real.exp (-v*d.potential (n+1) A) * E t (twig x n)) t := by
      have hf := d.potential_shift (n+1) H K t
      rw [next_gradient] at hf
      apply hf.congr_deriv
      congr 1
      unfold E average
      simp_rw [d.value_twig n v x _ hv]
      rfl
    simp only [value_succ, choose_succ]
    exact node_derivative hL (.point (twig x n)) hU hE T u

end
end SKSharp.Heat.Cascade
