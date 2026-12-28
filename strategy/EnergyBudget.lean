module
public import EnergyCross
public import EnergyPrefix
public import EnergyTailClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

abbrev realLevel : ℝ → Level := projIcc 0 1 zero_le_one

def energyRate (D : Trial) (x : ℝ) (ω : Path.Point D) : ℝ :=
  clockMass D.N D.β D.ρ * Path.innovation D (realLevel x) ω

def energyIntegral (D : Trial) (a b : ℝ) (ω : Path.Point D) : ℝ :=
  ∫ x in a..b, energyRate D x ω

theorem clockMass_nonneg (D : Trial) : 0 ≤ clockMass D.N D.β D.ρ :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)

theorem energyRate_bounds (D : Trial) (x : ℝ) (ω : Path.Point D) :
    energyRate D x ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ) := by
  refine ⟨mul_nonneg (clockMass_nonneg D) (Path.innovation_nonneg D _ _),?_⟩
  rw [energyRate,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (Path.innovation_le D _ _) (clockMass_nonneg D)

theorem energyRate_cont (D : Trial) (ω : Path.Point D) : Continuous (fun x => energyRate D x ω) := by
  simp only [energyRate,← markedCross_diag]
  exact continuous_const.mul ((markedCross_cont D ω).comp continuous_projIcc)

theorem energyRate_meas (D : Trial) : Measurable (fun p : Path.Point D × ℝ => energyRate D p.2 p.1) := by
  let T : Path.Point D × ℝ → Level × Path.Point D := fun p => (realLevel p.2,p.1)
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hT : Measurable T := (he.comp measurable_snd).prodMk measurable_fst
  have h : Measurable (Function.uncurry (Path.innovation D) ∘ T) := (Path.innovation_meas D).comp hT
  exact h.const_mul (clockMass D.N D.β D.ρ)

theorem energyIntegral_meas (D : Trial) (a b : ℝ) : Measurable (energyIntegral D a b) := by
  let F := fun p : Path.Point D × ℝ => energyRate D p.2 p.1
  let G := fun p : Path.Point D × ℝ => prefixIntegral F a p.1 p.2
  have h : Measurable G :=
    measurable_prefixIntegral (energyRate_meas D) (energyRate_cont D) a
  let T : Path.Point D → Path.Point D × ℝ := fun ω => (ω,b)
  have hT : Measurable T := measurable_id.prodMk measurable_const
  have h₀ : Measurable (G ∘ T) := h.comp hT
  exact h₀

theorem energyIntegral_bounds (D : Trial) {a b : ℝ} (hab : a ≤ b) (ω : Path.Point D) :
    energyIntegral D a b ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ*(b-a)) := by
  unfold energyIntegral
  refine ⟨intervalIntegral.integral_nonneg hab (fun x _ => (energyRate_bounds D x ω).1),?_⟩
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab ((energyRate_cont D ω).intervalIntegrable a b)
    intervalIntegrable_const (fun x _ => (energyRate_bounds D x ω).2)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)] at h

theorem energyIntegral_scale (D : Trial) (a b : ℝ) (ω : Path.Point D) :
    energyIntegral D a b ω = clockMass D.N D.β D.ρ * ∫ x in a..b, Path.innovation D (realLevel x) ω := by
  simp only [energyIntegral,energyRate,intervalIntegral.integral_const_mul]

theorem energyIntegral_bounded (D : Trial) {a b : ℝ} (hab : a ≤ b) :
    MemLp (energyIntegral D a b) ⊤ (Path.law D) := by
  refine MemLp.of_bound (energyIntegral_meas D a b).aestronglyMeasurable
    (4*clockMass D.N D.β D.ρ*(b-a)) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (energyIntegral_bounds D hab ω).1]
  exact (energyIntegral_bounds D hab ω).2

theorem realLevel_mono : Monotone realLevel := monotone_projIcc _

theorem realLevel_endpoint (q : Level) : realLevel (q:ℝ) = q := projIcc_of_mem zero_le_one q.2

theorem energyRate_prefix (D : Trial) (x : ℝ) (q : Level) (σ : Configuration D.N) (hx : x ≤ (q:ℝ)) :
    Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => energyRate D x (ω,σ)) := by
  have h := ((realLevel_mono hx).trans_eq (realLevel_endpoint q))
  have hM : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal]
      (fun ω => Path.innovation D (realLevel x) (ω,σ)) := by
    simp only [← markedCross_diag]
    exact (markedCross_prefix D (realLevel x) σ).mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono h)) le_rfl
  exact hM.const_mul _

theorem energyIntegral_prefix (D : Trial) (a : ℝ) (q : Level) (ha : a ≤ (q:ℝ)) (σ : Configuration D.N) :
    Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => energyIntegral D a q (ω,σ)) := by
  let Ω := VectorDisorderBrownianSample D.N
  let _ : MeasurableSpace Ω := vectorBrownianFiltration D.N (q:ℝ).toNNReal
  let F : ℝ → Ω → ℝ := fun x ω => energyRate D (min x (q:ℝ)) (ω,σ)
  have hC (ω : Ω) : Continuous (fun x => F x ω) :=
    (energyRate_cont D (ω,σ)).comp (continuous_id.min continuous_const)
  have hF (x : ℝ) : Measurable (F x) := energyRate_prefix D _ q σ (min_le_right _ _)
  have hm : Measurable (Function.uncurry F) := measurable_uncurry_of_continuous_of_measurable hC hF
  have hI : Measurable (fun ω : Ω => ∫ x in Ioc a (q:ℝ), F x ω) := hm.stronglyMeasurable.integral_prod_left'.measurable
  have he : (fun ω : Ω => energyIntegral D a q (ω,σ)) = (fun ω : Ω => ∫ x in Ioc a (q:ℝ),F x ω) := by
    funext ω
    unfold energyIntegral
    rw [intervalIntegral.integral_of_le ha]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [F,min_eq_left hx.2]
  rw [he]
  exact hI

end
end SKSharp.Energy
