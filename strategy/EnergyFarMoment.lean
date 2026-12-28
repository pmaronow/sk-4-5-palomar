module
public import EnergyQuadraticMoment
public import EnergyMinkowski
public import EnergyTailClock
public import PathLp

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def farImage (D : Trial) (η : ℝ) (q u : Level) (ω : Path.Point D) : ℝ :=
  if (q:ℝ)+η ≤ (u:ℝ) then Real.sqrt (clockMass D.N D.β D.ρ) * ‖rootImage D q u ω‖ else 0

def farRoot (D : Trial) (η : ℝ) (q : Level) (ω : Path.Point D) : ℝ :=
  ∫ u : Level, farImage D η q u ω ∂(D.profile.val : Measure Level)

theorem farImage_bounds (D : Trial) (η : ℝ) (q u : Level) (ω : Path.Point D) :
    farImage D η q u ω ∈ Icc (0:ℝ) (2*Real.sqrt (clockMass D.N D.β D.ρ)) := by
  unfold farImage
  split_ifs
  · exact ⟨by positivity,(mul_le_mul_of_nonneg_left (rootImage_norm D q u ω) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem measurable_farImage (D : Trial) (η : ℝ) :
    Measurable (fun p : Level × Level × Path.Point D => farImage D η p.1 p.2.1 p.2.2) := by
  let Ω := Level × Level × Path.Point D
  let T : Ω → Level × Level × Sample D := Prod.map id (Prod.map id (fun ω => ω))
  have hT : Measurable T := measurable_id.prodMap (measurable_id.prodMap (Path.measurable_sample D))
  let F := fun p : Level × Level × Sample D => rootImage D p.1 p.2.1 p.2.2
  have hF : Measurable F := measurable_rootImage D
  have hR : Measurable (F ∘ T) := hF.comp hT
  have hQ : Measurable (fun p : Ω => (p.1:ℝ)+η) := (measurable_subtype_coe.comp measurable_fst).add_const η
  have hU : Measurable (fun p : Ω => (p.2.1:ℝ)) := measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  exact Measurable.ite (measurableSet_le hQ hU) (hR.norm.const_mul _) measurable_const

theorem measurable_farRoot (D : Trial) (η : ℝ) : Measurable (Function.uncurry (farRoot D η)) := by
  let Ω := Level × Path.Point D
  let T : Level × Ω → Level × Level × Path.Point D := fun p => (p.2.1,p.1,p.2.2)
  have hT : Measurable T := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let F := fun p : Level × Level × Path.Point D => farImage D η p.1 p.2.1 p.2.2
  have hF : Measurable F := measurable_farImage D η
  have h : Measurable (F ∘ T) := hF.comp hT
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem farRoot_bounds (D : Trial) (η : ℝ) (q : Level) (ω : Path.Point D) :
    farRoot D η q ω ∈ Icc (0:ℝ) (2*Real.sqrt (clockMass D.N D.β D.ρ)) := by
  let μ := (D.profile.val : Measure Level)
  let T : Level → Level × Level × Path.Point D := fun u => (q,u,ω)
  have hT : Measurable T := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hM : Measurable ((fun p : Level × Level × Path.Point D => farImage D η p.1 p.2.1 p.2.2) ∘ T) :=
    (measurable_farImage D η).comp hT
  have hi : Integrable (fun u => farImage D η q u ω) μ := Integrable.of_bound hM.aestronglyMeasurable _
    (.of_forall fun u => by
      rw [Real.norm_of_nonneg (farImage_bounds D η q u ω).1]
      exact (farImage_bounds D η q u ω).2)
  refine ⟨integral_nonneg fun u => (farImage_bounds D η q u ω).1,?_⟩
  simpa [farRoot,μ] using integral_mono hi (integrable_const _) (fun u => (farImage_bounds D η q u ω).2)

theorem farImage_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η : ℝ} (hη : 0 < η)
    (q u : Level) (k : ℕ) (hk : 2 ≤ k) :
    (∫ ω : Path.Point D, farImage D η q u ω^(2*k) ∂Path.law D) ≤
      (Real.sqrt (4320*k)*tailClockIntegrand D η q u)^(2*k) := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 ≤ M := (clockMass_pos D hρ).le
  by_cases hut : (q:ℝ)+η ≤ (u:ℝ)
  · have hqu : q < u := (lt_add_of_pos_right (q:ℝ) hη).trans_le hut
    let T := elapsedClock D q u
    have hT : 0 < T := Path.positive hρ hqu
    have h := rootImage_projectedMoment D hN hρ q u hqu k hk
    simp only [farImage,tailClockIntegrand,hut,ite_true]
    change (∫ ω : Path.Point D, (Real.sqrt M*‖rootImage D q u ω‖)^(2*k) ∂Path.law D) ≤
      (Real.sqrt (4320*k)*Real.sqrt (M/T))^(2*k)
    have e (x : ℝ) : (Real.sqrt M*x)^(2*k) = M^k*x^(2*k) := by
      rw [mul_pow,pow_mul (Real.sqrt M),Real.sq_sqrt hM]
    simp_rw [e,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hM k)).trans_eq ?_
    rw [mul_pow,pow_mul (Real.sqrt (4320*k)),pow_mul (Real.sqrt (M/T)),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg hM hT.le),← mul_pow,← mul_pow]
    congr 1
    ring
  · simp [farImage,tailClockIntegrand,hut,show 2*k ≠ 0 by omega]

theorem farRoot_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η : ℝ} (hη : 0 < η)
    (q : Level) (k : ℕ) (hk : 2 ≤ k) {B : ℝ} (hB : 0 ≤ B) (h : tailClock D η q ≤ B) :
    MomentBound (Path.law D) (2*k) (farRoot D η q) (Real.sqrt (4320*k)*B) := by
  let Q := Path.law D
  let μ := (D.profile.val : Measure Level)
  let T : Path.Point D × Level → Level × Level × Path.Point D := fun p => (q,p.2,p.1)
  have hT : Measurable T := measurable_const.prodMk (measurable_snd.prodMk measurable_fst)
  have hF : Measurable ((fun p : Level × Level × Path.Point D => farImage D η p.1 p.2.1 p.2.2) ∘ T) :=
    (measurable_farImage D η).comp hT
  let P : Path.Point D × Level → ℝ := fun p => farImage D η q p.2 p.1
  let A : Level → ℝ := fun u => Real.sqrt (4320*k)*tailClockIntegrand D η q u
  have hi : Integrable A μ := (tailClockIntegrand_integrable D hρ hη q).const_mul _
  have hn (u : Level) : 0 ≤ A u := by unfold A tailClockIntegrand; split_ifs <;> positivity
  have hm := integral_lpNorm_le_envelope (P:=Q) (ν:=μ) P hF (2*Real.sqrt (clockMass D.N D.β D.ρ))
    (fun p => farImage_bounds D η q p.2 p.1) (2*k) (by omega) A hi (.of_forall hn)
    (.of_forall fun u => farImage_moment D hN hρ hη q u k hk)
  have hZ : MemLp (farRoot D η q) ⊤ Q := by
    have hY : Measurable (fun ω : Path.Point D => (q,ω)) := measurable_const.prodMk measurable_id
    have hG : Measurable (farRoot D η q) := (measurable_farRoot D η).comp hY
    refine MemLp.of_bound hG.aestronglyMeasurable (2*Real.sqrt (clockMass D.N D.β D.ρ)) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (farRoot_bounds D η q ω).1]
    exact (farRoot_bounds D η q ω).2
  apply (MomentBound.iff_norm (by omega) hZ (mul_nonneg (Real.sqrt_nonneg _) hB)).mpr
  refine hm.trans ?_
  unfold A
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem farRootSq_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η : ℝ} (hη : 0 < η)
    (q : Level) (k : ℕ) (hk : 2 ≤ k) {B : ℝ} (hB : 0 ≤ B) (h : tailClock D η q ≤ B) :
    MomentBound (Path.law D) k (fun ω => farRoot D η q ω^2) (4320*k*B^2) := by
  have he := (farRoot_moment D hN hρ hη q k hk hB h).power (j := 2) (p := k)
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  exact he

end
end SKSharp.Energy
