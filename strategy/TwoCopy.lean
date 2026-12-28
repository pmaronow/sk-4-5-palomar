module
public import Targets.Section5PressureGain
public import Targets.CoupledOuterExpectation
public import Paper.PhysicalSKDisorder
public import SKUpper.Assemblies.AllSizes

@[expose] public section

open MeasureTheory ProbabilityTheory Set SpinGlass SpinGlass.Targets
open scoped BigOperators

namespace SKSharp.TwoCopy
noncomputable section

private theorem cascade_const {n k : ℕ} (s : RSBScheme k) (β : ℝ)
    (d : ℕ) (C : ℝ) (j : ℕ) :
    coupledCascade n s β d (fun _ _ => C) j = (fun _ _ => C) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [coupledCascade, ih]
    split_ifs <;> funext x y <;>
      simp [independentStepPi, sharedStepPi, parisiStepPi] <;>
      intro hm <;> field_simp

theorem base_one {n : ℕ} (U : EnergySpace n) (h u : ℝ) (x y : Fin n → ℝ) :
    constrainedBase n U h 1 u x y = constrainedBase n U h 1 u 0 0 := by
  simp [constrainedBase, constrainedZ, guerraH]

def completedPressure {Ω : Type*} [MeasureSpace Ω] {n : ℕ}
    (U : Ω → EnergySpace n) (h u : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∫ ω, constrainedBase n (U ω) h 1 u 0 0 ∂ℙ

theorem constrainedPhi_one {Ω : Type*} [MeasureSpace Ω] {n k : ℕ}
    (s : RSBScheme k) (β h : ℝ) (U : Ω → EnergySpace n) (d : ℕ) (u : ℝ) :
    constrainedPhi n s β h U d 1 u = completedPressure U h u := by
  unfold constrainedPhi completedPressure
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  have he : constrainedBase n (U ω) h 1 u =
      fun _ _ => constrainedBase n (U ω) h 1 u 0 0 :=
    funext fun x => funext fun y => base_one (U ω) h u x y
  rw [he, cascade_const]

def partition {n : ℕ} (β : ℝ) (g : SKMeanBias.Couplings n) (u : ℝ) : ℝ :=
  ∑ σ : Config n, ∑ τ : Config n,
    if overlap n σ τ = u then
      Real.exp (SKMeanBias.hamiltonian β g σ + SKMeanBias.hamiltonian β g τ)
    else 0

def pressure (n : ℕ) (β u : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∫ g, Real.log (partition β g u) ∂SKMeanBias.couplingLaw n

private def edges (n : ℕ) (ω : Paper.PhysicalSKGaussianSpace) : SKMeanBias.Couplings n :=
  fun e => Paper.physicalSKCoordinates n ω (some e)

private def noise (n : ℕ) (β : ℝ) (ω : Paper.PhysicalSKGaussianSpace) : ℝ :=
  2 * Paper.skCommonNoiseCoefficient n (-β) * Paper.physicalSKCoordinates n ω none

private theorem edges_measurable (n : ℕ) : Measurable (edges n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private theorem edges_map (n : ℕ) :
    (volume : Measure Paper.PhysicalSKGaussianSpace).map (edges n) = SKMeanBias.couplingLaw n := by
  have hind := (Paper.physicalSKCoordinates_independent n).precomp
    (Option.some_injective (α := Paper.SKEdge n))
  have h := hind.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)
  change (volume : Measure Paper.PhysicalSKGaussianSpace).map
    (fun ω (i : Paper.SKEdge n) => Paper.physicalSKCoordinates n ω (some i)) =
    Measure.pi (fun _ : Paper.SKEdge n => gaussianReal 0 1)
  have hi (i : Paper.SKEdge n) :
      (volume : Measure Paper.PhysicalSKGaussianSpace).map
        (fun ω => Paper.physicalSKCoordinates n ω (some i)) = gaussianReal 0 1 :=
    Paper.physicalCoordinate_law _
  change (volume : Measure Paper.PhysicalSKGaussianSpace).map
    (fun ω (i : Paper.SKEdge n) => Paper.physicalSKCoordinates n ω (some i)) =
    Measure.pi (fun i : Paper.SKEdge n => volume.map
      (fun ω => Paper.physicalSKCoordinates n ω (some i))) at h
  simpa only [hi] using h

private theorem disorder_apply (n : ℕ) (β : ℝ) (ω : Paper.PhysicalSKGaussianSpace)
    (σ : Config n) :
    (Paper.physicalGaussianSKDisorder n (-β) 0).U ω σ =
      SKMeanBias.hamiltonian β (edges n ω) σ +
        Paper.skCommonNoiseCoefficient n (-β) * Paper.physicalSKCoordinates n ω none := by
  have he := Paper.physicalGaussianPath_endpoint_apply n (-β) 0 0 le_rfl ω σ
  simp only [AT.fullPathHamiltonian, Real.sqrt_one, sub_self, Real.sqrt_zero, one_smul,
    zero_smul, add_zero, Paper.physicalGaussianPath] at he
  have hfield : magnetic_field_vector n 0 = 0 := by
    ext τ
    simp [magnetic_field_vector]
  rw [hfield, add_zero] at he
  simpa [Paper.physicalCorrectedEnergy, Paper.skHamiltonian, SKMeanBias.hamiltonian,
    Paper.spinSign, SKMeanBias.spinSign, edges, neg_div, neg_mul] using he

private theorem partition_measurable (n : ℕ) (β u : ℝ) :
    Measurable (fun g : SKMeanBias.Couplings n => Real.log (partition β g u)) := by
  unfold partition
  apply Measurable.log
  apply Finset.measurable_sum
  intro σ _
  apply Finset.measurable_sum
  intro τ _
  by_cases hστ : overlap n σ τ = u
  · simp only [ite_eq_left hστ]
    unfold SKMeanBias.hamiltonian
    fun_prop
  · simp only [ite_eq_right hστ]
    exact measurable_const

private theorem base_eq_physical (n : ℕ) (β u : ℝ)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) (ω : Paper.PhysicalSKGaussianSpace) :
    constrainedBase n ((Paper.physicalGaussianSKDisorder n (-β) 0).U ω) 0 1 u 0 0 =
      noise n β ω + Real.log (partition β (edges n ω) u) := by
  let U := (Paper.physicalGaussianSKDisorder n (-β) 0).U ω
  have hZ : constrainedZ n U 0 1 u 0 0 =
      Real.exp (noise n β ω) * partition β (edges n ω) u := by
    unfold constrainedZ partition
    simp only [guerraH, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero,
      mul_zero, Finset.sum_const_zero]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hστ : overlap n σ τ = u
    · simp only [ite_eq_left hστ, U, disorder_apply, ← Real.exp_add]
      congr 1
      unfold noise
      ring
    · simp [hστ]
  have hp := constrainedZ_pos U 0 1 u hatt 0 0
  rw [hZ, mul_pos_iff_of_pos_left (Real.exp_pos _)] at hp
  change Real.log (constrainedZ n U 0 1 u 0 0) = _
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]

theorem completedPressure_eq_pressure {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β u : ℝ) (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    completedPressure (Paper.physicalGaussianSKDisorder n (-β) 0).U 0 u =
      pressure n β u := by
  let sk := Paper.physicalGaussianSKDisorder n (-β) 0
  have hC := integrable_constrainedCascade_top sk s hn (right_mem_Icc.mpr zero_le_one)
    u hatt 1 (by omega)
  have hconst (ω : Paper.PhysicalSKGaussianSpace) :
      constrainedBase n (sk.U ω) 0 1 u =
        fun _ _ => constrainedBase n (sk.U ω) 0 1 u 0 0 :=
    funext fun x => funext fun y => base_one (sk.U ω) 0 u x y
  have hE : (fun ω => coupledCascade n s (-β) 1
      (constrainedBase n (sk.U ω) 0 1 u) (k + 2) 0 0) =
      fun ω => constrainedBase n (sk.U ω) 0 1 u 0 0 := by
    funext ω
    rw [hconst ω, cascade_const]
  rw [hE] at hC
  let Z : Paper.PhysicalSKGaussianSpace → ℝ := fun ω => Paper.physicalSKCoordinates n ω none
  have hZm : Measurable Z := measurable_pi_apply _
  have hZlaw : (volume : Measure Paper.PhysicalSKGaussianSpace).map Z = gaussianReal 0 1 :=
    Paper.physicalCoordinate_law _
  have hN : Integrable (noise n β) volume :=
    ((Paper.standardGaussianCoordinate_gaussian volume Z hZm hZlaw).integrable).const_mul _
  have hmean : (∫ ω, noise n β ω) = 0 := by
    change (∫ ω, (2 * Paper.skCommonNoiseCoefficient n (-β)) * Z ω) = 0
    rw [integral_const_mul, Paper.standardGaussianCoordinate_mean volume Z hZm hZlaw, mul_zero]
  have hP : Integrable (fun ω => Real.log (partition β (edges n ω) u)) volume := by
    convert hC.sub hN using 1
    funext ω
    change _ = constrainedBase n (sk.U ω) 0 1 u 0 0 - noise n β ω
    rw [base_eq_physical n β u hatt]
    ring
  unfold completedPressure pressure
  simp_rw [base_eq_physical n β u hatt]
  rw [integral_add hN hP, hmean, zero_add]
  have hm := integral_map (μ := (volume : Measure Paper.PhysicalSKGaussianSpace))
    (edges_measurable n).aemeasurable (partition_measurable n β u).aestronglyMeasurable
  rw [edges_map n] at hm
  exact congrArg (fun x : ℝ => (1 / (n : ℝ)) * x) hm.symm

private theorem parisiF_neg {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    parisiF s (-β) j = parisiF s β j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [parisiF, neg_sq, ih]

private theorem parisiFDeriv_neg {k : ℕ} (s : RSBScheme k) (β : ℝ) (j : ℕ) :
    parisiFDeriv s (-β) j = parisiFDeriv s β j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [parisiFDeriv, neg_sq, ih, parisiF_neg]

private theorem parisiFunctional_neg {k : ℕ} (s : RSBScheme k) (β h : ℝ) :
    parisiFunctional s (-β) h = parisiFunctional s β h := by
  simp only [parisiFunctional, parisiF_neg, neg_sq]

private theorem section4VarianceQ_neg {k : ℕ} (s : RSBScheme k) (β : ℝ)
    (r : ℕ) (m : ℝ) (j : ℕ) :
    section4VarianceQ s (-β) r m j = section4VarianceQ s β r m j := by
  induction j with
  | zero => simp only [section4VarianceQ, neg_sq, parisiF_neg, parisiFDeriv_neg]
  | succ j ih => simp only [section4VarianceQ, neg_sq, section5Variance, ih]

theorem pressure_le_scheme {n k : ℕ} (hn : 0 < n) (s : RSBScheme k) (β : ℝ)
    {j : ℕ} (hj₀ : 1 ≤ j) (hj : j ≤ k + 1)
    {u : ℝ} (hu : u ∈ Icc (s.q (j - 1)) (s.q j))
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    pressure n β u ≤ 2 * parisiFunctional s β 0 -
      (section4TVarianceQ s β 0 j (s.m (j - 1)) (β ^ 2 * (s.q j - u)) - u) ^ 2 / 2 := by
  obtain ⟨σ, τ, hστ⟩ := hatt
  let : Nonempty (AT.ConstrainedPair n u) := ⟨⟨(σ, τ), hστ⟩⟩
  rw [← completedPressure_eq_pressure hn s β u ⟨σ, τ, hστ⟩]
  simpa only [constrainedPhi_one, guerraPsi_one, one_mul, neg_sq,
    parisiFunctional_neg, section4TVarianceQ, section4VarianceQ_neg] using
    (constrainedPhi_le_two_guerraPsi_sub_factor_sq hn s (-β) 0
      (Paper.physicalGaussianSKDisorder n (-β) 0) hj₀ hj
      (right_mem_Icc.mpr zero_le_one) hu)

end
end SKSharp.TwoCopy
