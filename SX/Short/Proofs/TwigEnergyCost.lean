module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
open SKSharp.Moving (Majorant)

set_option maxHeartbeats 1000000

private theorem tec_spinCov_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) (i j : Fin D.N) :
    Measurable[SKSharp.Path.past D u] (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have hR : StronglyMeasurable[SKSharp.Path.past D u] (SKSharp.Path.read D u
      (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j))) :=
    SKSharp.Path.read_known hN hρ (le_refl u) (fun σ => by
      dsimp only
      exact measurable_const)
  have hs : Real.sqrt (D.N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hmean : ∀ (ω : SKSharp.Path.Point D) (k : Fin D.N),
      spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * (SKSharp.Path.x D u ω) k := by
    intro ω k
    change spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * ((Real.sqrt (D.N:ℝ))⁻¹ * spinMean D u ω.1 k)
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hsq : Real.sqrt (D.N:ℝ) * Real.sqrt (D.N:ℝ) = (D.N:ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have key : (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) = fun ω =>
      SKSharp.Path.read D u (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)) ω
        - (D.N:ℝ) * ((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j) := by
    funext ω
    have h := SKSharp.Energy.drawSpin_second D u ω i j
    unfold SKSharp.Path.read
    dsimp only
    rw [h, hmean ω i, hmean ω j]
    linear_combination (-((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j)) * hsq
  have hxi : ∀ k : Fin D.N,
      Measurable (fun ω : SKSharp.Path.Point D => (SKSharp.Path.x D u ω) k) := fun k =>
    (EuclideanSpace.proj k).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ u)
  rw [key]
  exact hR.measurable.sub (measurable_const.mul ((hxi i).mul (hxi j)))

private theorem tec_cov_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) :
    Measurable[SKSharp.Path.past D u]
      (fun ω : SKSharp.Path.Point D => SKSharp.Path.covarianceForm D u (SKSharp.Path.x D u ω) ω) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have hxi : ∀ k : Fin D.N,
      Measurable (fun ω : SKSharp.Path.Point D => (SKSharp.Path.x D u ω) k) := fun k =>
    (EuclideanSpace.proj k).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ u)
  unfold SKSharp.Path.covarianceForm
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  exact (((tec_spinCov_past hN hρ u i j).mul (hxi i)).mul (hxi j))

private theorem tec_V_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) :
    Measurable[SKSharp.Path.past D u] (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D u ω) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  simp_rw [SKSharp.Energy.V_eq_sum, SKSharp.Energy.covarianceMatrix]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.pow_const ?_ 2
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.mul (tec_spinCov_past hN hρ u i j)

private theorem tec_sidePair_bounded {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (w : ℝ) (j : ℕ) :
    Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Path.sidePair D q w j ω) ∧
      Integrable (fun ω : SKSharp.Path.Point D => SKSharp.Path.sidePair D q w j ω) (SKSharp.Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by unfold SKSharp.Path.law; infer_instance
  have hm : Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Path.sidePair D q w j ω) :=
    (SKSharp.Sides.side_known hN hρ q w j).mono (SKSharp.Path.pastLe hN hρ q) le_rfl
  refine ⟨hm, Integrable.of_bound hm.aestronglyMeasurable ((2/|w|)^j) (.of_forall fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D q w j ω)]
  exact SKSharp.Path.sidePair_bound D q w j ω

private theorem tec_pairProj_mul {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p q : Level) (w : ℝ) (j : ℕ)
    (X : SKSharp.Path.Point D → ℝ) (hX : Measurable[SKSharp.Path.past D p] X)
    (hXi : Integrable X (SKSharp.Path.law D)) :
    (∫ ω, SKSharp.Heat.Sites.pairProjection D p q w j ω * X ω ∂SKSharp.Path.law D) =
      ∫ ω, SKSharp.Path.sidePair D q w j ω * X ω ∂SKSharp.Path.law D := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by unfold SKSharp.Path.law; infer_instance
  obtain ⟨hSm, hSi⟩ := tec_sidePair_bounded hN hρ q w j
  have hSb : ∀ ω, ‖SKSharp.Path.sidePair D q w j ω‖ ≤ (2/|w|)^j := fun ω => by
    rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D q w j ω)]
    exact SKSharp.Path.sidePair_bound D q w j ω
  have hSX : Integrable (fun ω => SKSharp.Path.sidePair D q w j ω * X ω) (SKSharp.Path.law D) :=
    hXi.bdd_mul hSm.aestronglyMeasurable (.of_forall hSb)
  by_cases h : p < q
  · have hcut := SKSharp.Energy.pairProjection_eq_cut D hN hρ p q w j
    rw [min_eq_left h.le] at hcut
    have hXS : Integrable (fun ω => X ω * SKSharp.Path.sidePair D q w j ω) (SKSharp.Path.law D) :=
      hSX.congr (.of_forall fun ω => mul_comm _ _)
    have hcond := condExp_mul_of_stronglyMeasurable_left (μ := SKSharp.Path.law D)
      (m := SKSharp.Path.past D p) hX.stronglyMeasurable hXS hSi
    calc (∫ ω, SKSharp.Heat.Sites.pairProjection D p q w j ω * X ω ∂SKSharp.Path.law D)
        = ∫ ω, (SKSharp.Path.law D)[fun ω => SKSharp.Path.sidePair D q w j ω | SKSharp.Path.past D p] ω * X ω
            ∂SKSharp.Path.law D :=
          integral_congr_ae (hcut.mono fun ω hω => by simp only [hω])
      _ = ∫ ω, X ω * (SKSharp.Path.law D)[fun ω => SKSharp.Path.sidePair D q w j ω | SKSharp.Path.past D p] ω
            ∂SKSharp.Path.law D := integral_congr_ae (.of_forall fun ω => mul_comm _ _)
      _ = ∫ ω, (SKSharp.Path.law D)[fun ω => X ω * SKSharp.Path.sidePair D q w j ω | SKSharp.Path.past D p] ω
            ∂SKSharp.Path.law D := integral_congr_ae hcond.symm
      _ = ∫ ω, X ω * SKSharp.Path.sidePair D q w j ω ∂SKSharp.Path.law D :=
          integral_condExp (SKSharp.Path.pastLe hN hρ p)
      _ = ∫ ω, SKSharp.Path.sidePair D q w j ω * X ω ∂SKSharp.Path.law D :=
          integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  · have hqp : q ≤ p := le_of_not_gt h
    have hcut := SKSharp.Energy.pairProjection_eq_cut D hN hρ p q w j
    rw [min_eq_right hqp] at hcut
    have hSm' : StronglyMeasurable[SKSharp.Path.past D q] (fun ω => SKSharp.Path.sidePair D q w j ω) :=
      (SKSharp.Sides.side_known hN hρ q w j).stronglyMeasurable
    have hcS : (SKSharp.Path.law D)[fun ω => SKSharp.Path.sidePair D q w j ω | SKSharp.Path.past D q]
        = fun ω => SKSharp.Path.sidePair D q w j ω :=
      condExp_of_stronglyMeasurable (SKSharp.Path.pastLe hN hρ q) hSm' hSi
    have hae : (fun ω => SKSharp.Heat.Sites.pairProjection D p q w j ω) =ᵐ[SKSharp.Path.law D]
        fun ω => SKSharp.Path.sidePair D q w j ω := by
      filter_upwards [hcut] with ω hω
      rw [hω, hcS]
    exact integral_congr_ae (hae.mono fun ω hω => by simp only [hω])

private theorem tec_unary_le {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    (∫ ω, (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω + SKSharp.Energy.V D p ω)
      ∂SKSharp.Path.law D) ≤ physicalThermalSquare D p := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by unfold SKSharp.Path.law; infer_instance
  obtain ⟨hJi, hJ0, -⟩ := SKSharp.Energy.covarianceForm_longitudinal D hN hρ p
  have hVi : Integrable (fun ω => SKSharp.Energy.V D p ω) (SKSharp.Path.law D) :=
    (SKSharp.Energy.V_memLp_top D hN hρ p).integrable le_top
  have hDT := SKSharp.Energy.drawThermal_eq D hN hρ p
  have hI := SKSharp.Energy.drawThermal_integral_eq D p
  have e1 : (∫ ω, (SKSharp.Energy.V D p ω + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω)
      ∂SKSharp.Path.law D) = ∫ ω, SKSharp.Energy.drawThermal D p ω ∂SKSharp.Path.law D :=
    integral_congr_ae (hDT.mono fun ω hω => hω.symm)
  have hJ0' : 0 ≤ ∫ ω, SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω ∂SKSharp.Path.law D :=
    integral_nonneg_of_ae hJ0
  have e2 : (∫ ω, (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω + SKSharp.Energy.V D p ω)
      ∂SKSharp.Path.law D) =
      (∫ ω, SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω ∂SKSharp.Path.law D) +
        ∫ ω, SKSharp.Energy.V D p ω ∂SKSharp.Path.law D :=
    integral_add hJi hVi
  have e3 : (∫ ω, (SKSharp.Energy.V D p ω + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω)
      ∂SKSharp.Path.law D) =
      (∫ ω, SKSharp.Energy.V D p ω ∂SKSharp.Path.law D) +
        2 * ∫ ω, SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω ∂SKSharp.Path.law D := by
    rw [integral_add hVi (hJi.const_mul 2), integral_const_mul]
  rw [e2, ← hI, ← e1, e3]
  linarith

private theorem tec_sum_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T} {ι : Type*}
    (s : Finset ι) (F : ι → T → ℝ) (C : ι → ℝ) (h : ∀ i ∈ s, Majorant χ (F i) (C i)) :
    Majorant χ (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, integrable_zero _ _ _, by simp, .of_forall fun z => ⟨le_rfl, by simp⟩⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem tec_energy_eq {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) {l : ℕ}
    (τ : Fin l → Level) (w : ℝ) (k : ℕ) :
    (∫ ω, (1 + ∑ i, SKSharp.Path.sidePair D (τ i) w k ω) *
        (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω + SKSharp.Energy.V D p ω)
        ∂SKSharp.Path.law D) =
      (∫ ω, (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω + SKSharp.Energy.V D p ω)
        ∂SKSharp.Path.law D) +
        ∑ i, ((∫ ω, SKSharp.Heat.Sites.pairProjection D p (τ i) w k ω *
              SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω ∂SKSharp.Path.law D) +
            ∫ ω, SKSharp.Heat.Sites.pairProjection D p (τ i) w k ω * SKSharp.Energy.V D p ω
              ∂SKSharp.Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by unfold SKSharp.Path.law; infer_instance
  have hJi := (SKSharp.Energy.covarianceForm_longitudinal D hN hρ p).1
  have hVi : Integrable (fun ω => SKSharp.Energy.V D p ω) (SKSharp.Path.law D) :=
    (SKSharp.Energy.V_memLp_top D hN hρ p).integrable le_top
  have hXi : Integrable (fun ω => SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω +
      SKSharp.Energy.V D p ω) (SKSharp.Path.law D) := hJi.add hVi
  have hSJ : ∀ i, Integrable (fun ω => SKSharp.Path.sidePair D (τ i) w k ω *
      SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) (SKSharp.Path.law D) := fun i =>
    hJi.bdd_mul (tec_sidePair_bounded hN hρ (τ i) w k).1.aestronglyMeasurable
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D (τ i) w k ω)]
        exact SKSharp.Path.sidePair_bound D (τ i) w k ω)
  have hSV : ∀ i, Integrable (fun ω => SKSharp.Path.sidePair D (τ i) w k ω *
      SKSharp.Energy.V D p ω) (SKSharp.Path.law D) := fun i =>
    hVi.bdd_mul (tec_sidePair_bounded hN hρ (τ i) w k).1.aestronglyMeasurable
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D (τ i) w k ω)]
        exact SKSharp.Path.sidePair_bound D (τ i) w k ω)
  have hpt : ∀ ω, (1 + ∑ i, SKSharp.Path.sidePair D (τ i) w k ω) *
      (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω + SKSharp.Energy.V D p ω) =
      (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω + SKSharp.Energy.V D p ω) +
        ∑ i, (SKSharp.Path.sidePair D (τ i) w k ω * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω +
          SKSharp.Path.sidePair D (τ i) w k ω * SKSharp.Energy.V D p ω) := by
    intro ω
    rw [add_mul, one_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSum : ∀ i, Integrable (fun ω => SKSharp.Path.sidePair D (τ i) w k ω *
      SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω +
      SKSharp.Path.sidePair D (τ i) w k ω * SKSharp.Energy.V D p ω) (SKSharp.Path.law D) :=
    fun i => (hSJ i).add (hSV i)
  rw [integral_congr_ae (.of_forall hpt),
    integral_add hXi (integrable_finsetSum _ fun i _ => hSum i),
    integral_finsetSum _ fun i _ => hSum i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (∫ ω, SKSharp.Path.sidePair D (τ i) w k ω * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω
      ∂SKSharp.Path.law D) = ∫ ω, SKSharp.Heat.Sites.pairProjection D p (τ i) w k ω *
        SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω ∂SKSharp.Path.law D :=
    (tec_pairProj_mul hN hρ p (τ i) w k _ (tec_cov_past hN hρ p) hJi).symm
  have e2 : (∫ ω, SKSharp.Path.sidePair D (τ i) w k ω * SKSharp.Energy.V D p ω ∂SKSharp.Path.law D) =
      ∫ ω, SKSharp.Heat.Sites.pairProjection D p (τ i) w k ω * SKSharp.Energy.V D p ω
        ∂SKSharp.Path.law D :=
    (tec_pairProj_mul hN hρ p (τ i) w k _ (tec_V_past hN hρ p) hVi).symm
  rw [integral_add (hSJ i) (hSV i), e1, e2]

private theorem tec_energy_majorant {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {Z : Type}
    [MeasurableSpace Z] {χ : Measure Z} (P : Z → Level) {l : ℕ} (τ : Z → Fin l → Level) (w : ℝ) (k : ℕ)
    {U : ℝ}
    (hU : Majorant χ (fun z => ∫ ω, (SKSharp.Path.covarianceForm D (P z) (SKSharp.Path.x D (P z) ω) ω +
      SKSharp.Energy.V D (P z) ω) ∂SKSharp.Path.law D) U)
    {A B : Fin l → ℝ}
    (hWJ : ∀ i, Majorant χ (fun z => ∫ ω, SKSharp.Heat.Sites.pairProjection D (P z) (τ z i) w k ω *
      SKSharp.Path.covarianceForm D (P z) (SKSharp.Path.x D (P z) ω) ω ∂SKSharp.Path.law D) (A i))
    (hPV : ∀ i, Majorant χ (fun z => ∫ ω, SKSharp.Heat.Sites.pairProjection D (P z) (τ z i) w k ω *
      SKSharp.Energy.V D (P z) ω ∂SKSharp.Path.law D) (B i)) :
    Majorant χ (fun z => ∫ ω, (1 + ∑ i, SKSharp.Path.sidePair D (τ z i) w k ω) *
      (SKSharp.Path.covarianceForm D (P z) (SKSharp.Path.x D (P z) ω) ω + SKSharp.Energy.V D (P z) ω)
      ∂SKSharp.Path.law D) (U + ∑ i, (A i + B i)) := by
  have hsum := tec_sum_majorant (χ := χ) Finset.univ
    (fun i z => (∫ ω, SKSharp.Heat.Sites.pairProjection D (P z) (τ z i) w k ω *
      SKSharp.Path.covarianceForm D (P z) (SKSharp.Path.x D (P z) ω) ω ∂SKSharp.Path.law D) +
      ∫ ω, SKSharp.Heat.Sites.pairProjection D (P z) (τ z i) w k ω * SKSharp.Energy.V D (P z) ω
        ∂SKSharp.Path.law D)
    (fun i => A i + B i) (fun i _ => (hWJ i).add (hPV i))
  refine (hU.add hsum).mono (.of_forall fun z => le_of_eq ?_)
  exact tec_energy_eq hN hρ (P z) (fun i => τ z i) w k

private theorem tec_unary_majorant {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {Z : Type} [MeasurableSpace Z]
    {χ : Measure Z} [IsFiniteMeasure χ] {P : Z → Level} (hP : Measurable P) {c : ℝ}
    (hi : Integrable (physicalThermalSquare D) (χ.map P))
    (hc : ∫ q, physicalThermalSquare D q ∂(χ.map P) ≤ c) :
    Majorant χ (fun z => ∫ ω, (SKSharp.Path.covarianceForm D (P z) (SKSharp.Path.x D (P z) ω) ω +
      SKSharp.Energy.V D (P z) ω) ∂SKSharp.Path.law D) c := by
  have hg : AEStronglyMeasurable (physicalThermalSquare D) (χ.map P) := hi.aestronglyMeasurable
  have hint : Integrable (fun z => physicalThermalSquare D (P z)) χ :=
    (integrable_map_measure hg hP.aemeasurable).mp hi
  have hnn : ∀ q, 0 ≤ physicalThermalSquare D q := fun q => integral_nonneg fun _ => sq_nonneg _
  have hcint : ∫ z, physicalThermalSquare D (P z) ∂χ ≤ c := by
    have e := integral_map (μ := χ) hP.aemeasurable hg
    rw [← e]
    exact hc
  refine ⟨fun z => physicalThermalSquare D (P z), hint, hcint, .of_forall fun z => ⟨hnn _, ?_⟩⟩
  exact tec_unary_le hN hρ (P z)

private theorem tec_L_le {A : ℝ} (hA : 0 < A) : 1 + Real.log A ≤ A := by
  have := Real.log_le_sub_one_of_pos hA
  linarith

private theorem tec_A_lower {A : ℝ} (hA : 0 < A) (hL : 0 ≤ 1 + Real.log A) : (1:ℝ)/3 ≤ A := by
  have h1 : -1 ≤ Real.log A := by linarith
  have h2 : Real.exp (-1) ≤ A := by
    calc Real.exp (-1) ≤ Real.exp (Real.log A) := Real.exp_le_exp.mpr h1
      _ = A := Real.exp_log hA
  have h3 : (1:ℝ)/3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hpos := Real.exp_pos 1
    rw [← one_div]
    exact one_div_le_one_div_of_le hpos he.le
  linarith

private theorem tec_L_mul_le {A L : ℝ} (hA : (1:ℝ)/3 ≤ A) (hL : L = 1 + Real.log A) :
    L * A ^ (501/500:ℝ) ≤ 3 ^ 14 * A ^ 14 := by
  have hA0 : 0 < A := by linarith
  have hr0 : (0:ℝ) ≤ 501/500 := by norm_num
  have hpowpos : 0 ≤ A ^ (501/500:ℝ) := Real.rpow_nonneg hA0.le _
  rcases le_total 1 A with h1 | h1
  · have hLA : L ≤ A := by rw [hL]; exact tec_L_le hA0
    have hp : A ^ (501/500:ℝ) ≤ A ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_two] at hp
    calc L * A ^ (501/500:ℝ) ≤ A * A ^ 2 := mul_le_mul hLA hp hpowpos (by linarith)
      _ = A ^ 3 := by ring
      _ ≤ A ^ 14 := pow_le_pow_right₀ h1 (by norm_num)
      _ ≤ 3 ^ 14 * A ^ 14 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · have hL1 : L ≤ 1 := by
      rw [hL]
      have := Real.log_nonpos hA0.le h1
      linarith
    have hr1 : A ^ (501/500:ℝ) ≤ 1 := Real.rpow_le_one hA0.le h1 hr0
    have hpow : (1:ℝ) ≤ (3 * A) ^ 14 := one_le_pow₀ (by linarith)
    calc L * A ^ (501/500:ℝ) ≤ 1 * 1 := mul_le_mul hL1 hr1 hpowpos zero_le_one
      _ ≤ (3 * A) ^ 14 := by rw [one_mul]; exact hpow
      _ = 3 ^ 14 * A ^ 14 := by ring

private theorem tec_unary_const {A v L C M : ℝ} (hA : (1:ℝ)/3 ≤ A) (hv : A ^ (-(501/500:ℝ)) ≤ v)
    (hL : L = 1 + Real.log A) (hL0 : 0 ≤ L) (hC : 0 ≤ C) (hM : 0 < M) :
    C * L / (M * v) ≤ 3 ^ 14 * C * A ^ 14 / M := by
  have hA0 : 0 < A := by linarith
  have hpos : 0 < A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have hvpos : 0 < v := lt_of_lt_of_le hpos hv
  have hinv : v⁻¹ ≤ A ^ (501/500:ℝ) := by
    have h1 : A ^ (-(501/500:ℝ)) = (A ^ (501/500:ℝ))⁻¹ := Real.rpow_neg hA0.le _
    rw [h1] at hv
    have hr : 0 < A ^ (501/500:ℝ) := Real.rpow_pos_of_pos hA0 _
    have := inv_anti₀ (inv_pos.mpr hr) hv
    rwa [inv_inv] at this
  have hLA : L * A ^ (501/500:ℝ) ≤ 3 ^ 14 * A ^ 14 := tec_L_mul_le hA hL
  have hCL : 0 ≤ C * L / M := div_nonneg (mul_nonneg hC hL0) hM.le
  calc C * L / (M * v) = (C * L / M) * v⁻¹ := by ring
    _ ≤ (C * L / M) * A ^ (501/500:ℝ) := mul_le_mul_of_nonneg_left hinv hCL
    _ = C * (L * A ^ (501/500:ℝ)) / M := by ring
    _ ≤ C * (3 ^ 14 * A ^ 14) / M := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLA hC) hM.le
    _ = 3 ^ 14 * C * A ^ 14 / M := by ring

private theorem tec_pair_const {A R M : ℝ} (hA : (1:ℝ)/3 ≤ A) (hR : 0 ≤ R) (hM : 0 < M) :
    R * A ^ 13 / M + R * A ^ 6 / M ≤ 3 ^ 9 * R * A ^ 14 / M := by
  have hA0 : 0 < A := by linarith
  have h3A : (1:ℝ) ≤ 3 * A := by linarith
  have h6 : A ^ 6 ≤ 3 ^ 7 * A ^ 13 := by
    have h7 : (1:ℝ) ≤ (3 * A) ^ 7 := one_le_pow₀ h3A
    calc A ^ 6 = 1 * A ^ 6 := (one_mul _).symm
      _ ≤ (3 * A) ^ 7 * A ^ 6 := mul_le_mul_of_nonneg_right h7 (pow_nonneg hA0.le 6)
      _ = 3 ^ 7 * A ^ 13 := by ring
  have h13 : A ^ 13 ≤ 3 * A ^ 14 := by
    calc A ^ 13 = 1 * A ^ 13 := (one_mul _).symm
      _ ≤ (3 * A) * A ^ 13 := mul_le_mul_of_nonneg_right h3A (pow_nonneg hA0.le 13)
      _ = 3 * A ^ 14 := by ring
  have hA14 : 0 ≤ A ^ 14 := pow_nonneg hA0.le 14
  have hsum : A ^ 13 + A ^ 6 ≤ 3 ^ 9 * A ^ 14 := by linarith
  calc R * A ^ 13 / M + R * A ^ 6 / M = R * (A ^ 13 + A ^ 6) / M := by ring
    _ ≤ R * (3 ^ 9 * A ^ 14) / M := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum hR) hM.le
    _ = 3 ^ 9 * R * A ^ 14 / M := by ring

private theorem tec_geom {C : ℝ} (hC : 0 ≤ C) (k d m : ℕ)
    (hd : (3:ℝ) ^ 15 * C + 2 * 3 ^ 10 + 1 < (2:ℝ) ^ d) :
    (3:ℝ) ^ 15 * C + 3 ^ 10 * ((m:ℝ) + 2) * (2:ℝ) ^ (k * (m + 1) ^ 2) ≤
      (2:ℝ) ^ ((k + d) * (m + 1) ^ 2) := by
  have hN1 : (1:ℝ) ≤ (2:ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hq : (3:ℝ) ^ 15 * C + 2 * 3 ^ 10 ≤ (2:ℝ) ^ d - 1 := by linarith
  have hmC : 0 ≤ (m:ℝ) * C := mul_nonneg (Nat.cast_nonneg m) hC
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have hbern : 1 + ((m:ℝ) + 1) * ((2:ℝ) ^ d - 1) ≤ ((2:ℝ) ^ d) ^ (m + 1) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ (2:ℝ) ^ d - 1 by linarith) (m + 1)
    have e : (1 + ((2:ℝ) ^ d - 1)) = (2:ℝ) ^ d := by ring
    rw [e] at h
    push_cast at h
    exact h
  have hnn : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) (m + 1)
  have hpow : ((2:ℝ) ^ d) ^ (m + 1) ≤ ((2:ℝ) ^ d) ^ ((m + 1) ^ 2) :=
    pow_le_pow_right₀ hN1 hnn
  have h1 : ((m:ℝ) + 1) * ((3:ℝ) ^ 15 * C + 2 * 3 ^ 10) ≤ ((m:ℝ) + 1) * ((2:ℝ) ^ d - 1) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have hconst : (3:ℝ) ^ 15 * C + 3 ^ 10 * ((m:ℝ) + 2) ≤ ((2:ℝ) ^ d) ^ ((m + 1) ^ 2) := by
    nlinarith [hbern, h1, hmC, hpow, hm0]
  have hY : (1:ℝ) ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) := one_le_pow₀ (by norm_num)
  have hsplit : (2:ℝ) ^ ((k + d) * (m + 1) ^ 2) =
      (2:ℝ) ^ (k * (m + 1) ^ 2) * ((2:ℝ) ^ d) ^ ((m + 1) ^ 2) := by
    rw [← pow_mul, ← pow_add, add_mul]
  rw [hsplit]
  have hC15 : (0:ℝ) ≤ 3 ^ 15 * C := by positivity
  calc (3:ℝ) ^ 15 * C + 3 ^ 10 * ((m:ℝ) + 2) * (2:ℝ) ^ (k * (m + 1) ^ 2)
      ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) * ((3:ℝ) ^ 15 * C + 3 ^ 10 * ((m:ℝ) + 2)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hY) hC15]
    _ ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) * ((2:ℝ) ^ d) ^ ((m + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hconst (by positivity)

private theorem tec_phys_nonneg {D : Trial} (q : Level) : 0 ≤ physicalThermalSquare D q := by
  unfold physicalThermalSquare
  exact integral_nonneg fun _ => sq_nonneg _

private theorem tec_pay_unpack {D : Trial} {μ : Measure Level} {c : ℝ}
    (h : SKSharp.Twig.Pay μ (physicalThermalSquare D) c) :
    Integrable (physicalThermalSquare D) μ ∧ ∫ q, physicalThermalSquare D q ∂μ ≤ c := by
  have h' : ∫ q, |physicalThermalSquare D q| ∂μ ≤ c := h.2
  refine ⟨h.1, ?_⟩
  calc ∫ q, physicalThermalSquare D q ∂μ = ∫ q, |physicalThermalSquare D q| ∂μ :=
        integral_congr_ae (.of_forall fun q => (abs_of_nonneg (tec_phys_nonneg q)).symm)
    _ ≤ c := h'

private theorem tec_main (k : ℕ) (C : ℝ) (hC : 1 ≤ C) (d : ℕ)
    (hd : (3:ℝ) ^ 15 * C + 2 * 3 ^ 10 + 1 < (2:ℝ) ^ d)
    {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (s : SKSharp.Twig.Shift b Z a)
    (hT : SKSharp.Twig.Therm b C) (hR : SKSharp.Twig.Ready s) (hP : SKSharp.Twig.PairPrices s k) :
    SKSharp.Twig.EnergyCost s (k + d) := by
  have hN : 2 ≤ b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hNpos : (0:ℝ) < (b.D.N : ℝ) := by exact_mod_cast (show 0 < b.D.N by omega)
  have hA : 0 < b.A := by
    show 0 < b.D.ρ / hardStart b.D.N
    apply div_pos hρ
    unfold hardStart endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos hNpos _) 2
  have hM : 0 < b.M := by
    show 0 < clockMass b.D.N b.D.β b.D.ρ
    unfold clockMass fieldSpeed
    exact mul_pos hNpos (mul_pos (sq_pos_of_pos b.D.positiveBeta) hρ)
  have hv : b.A ^ (-(501/500:ℝ)) ≤ b.v := b.floor
  have hvpos : 0 < b.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA _) hv
  have hC0 : 0 ≤ C := by linarith
  have hT0 : (0:ℝ) ≤ C * b.L / (b.M * b.v) := by
    have h' : ∫ q, |physicalThermalSquare b.D q| ∂(0 : Measure Level) ≤ C * b.L / (b.M * b.v) :=
      (hT 0 (Measure.zero_le _)).2
    rwa [integral_zero_measure] at h'
  have hL0 : 0 ≤ b.L := by
    by_contra hneg
    have hlt : b.L < 0 := not_le.mp hneg
    have hneg' : C * b.L / (b.M * b.v) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hlt) (mul_pos hM hvpos)
    linarith
  have hA3 : (1:ℝ)/3 ≤ b.A := tec_A_lower hA hL0
  have hU : C * b.L / (b.M * b.v) ≤ 3 ^ 14 * C * b.A ^ 14 / b.M :=
    tec_unary_const (L := b.L) hA3 hv rfl hL0 hC0 hM
  have hl : (s.l : ℝ) ≤ (s.m : ℝ) + 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr s.hl
    push_cast at this
    exact this
  have hRnn : (0:ℝ) ≤ SKSharp.Twig.rate k s.m := by
    unfold SKSharp.Twig.rate
    positivity
  have hstep : ∀ P : Z → Level, Measurable P → s.χ.map P ≤ b.η →
      (∀ i, Majorant s.χ (fun z => ∫ ω, SKSharp.Heat.Sites.pairProjection b.D (P z) (s.τ z i) b.W
          (2*(s.m+2)) ω * SKSharp.Path.covarianceForm b.D (P z) (SKSharp.Path.x b.D (P z) ω) ω
          ∂SKSharp.Path.law b.D) (SKSharp.Twig.rate k s.m * b.A ^ 13 / b.M)) →
      (∀ i, Majorant s.χ (fun z => ∫ ω, SKSharp.Heat.Sites.pairProjection b.D (P z) (s.τ z i) b.W
          (2*(s.m+2)) ω * SKSharp.Energy.V b.D (P z) ω ∂SKSharp.Path.law b.D)
          (SKSharp.Twig.rate k s.m * b.A ^ 6 / b.M)) →
      Majorant s.χ (fun z => ∫ ω, (1 + ∑ i, SKSharp.Path.sidePair b.D (s.τ z i) b.W (2*(s.m+2)) ω) *
          (SKSharp.Path.covarianceForm b.D (P z) (SKSharp.Path.x b.D (P z) ω) ω +
            SKSharp.Energy.V b.D (P z) ω) ∂SKSharp.Path.law b.D)
        ((3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M) := by
    intro P hPm hPmap hWJ hPV
    have : IsFiniteMeasure s.χ := s.finiteχ
    have hU' := tec_unary_majorant (χ := s.χ) hN hρ hPm (tec_pay_unpack (hT (s.χ.map P) hPmap)).1
      (tec_pay_unpack (hT (s.χ.map P) hPmap)).2
    have hE := tec_energy_majorant (χ := s.χ) hN hρ P (fun z i => s.τ z i) b.W (2*(s.m+2)) hU' hWJ hPV
    have hsum : ∑ i : Fin s.l, (SKSharp.Twig.rate k s.m * b.A ^ 13 / b.M +
        SKSharp.Twig.rate k s.m * b.A ^ 6 / b.M) ≤
        ∑ i : Fin s.l, (3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M) :=
      Finset.sum_le_sum fun i _ => tec_pair_const hA3 hRnn hM
    have hnn : (0:ℝ) ≤ 3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M := by
      have hA14 : (0:ℝ) ≤ b.A ^ 14 := pow_nonneg hA.le 14
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRnn) hA14) hM.le
    have hconst : ∑ i : Fin s.l, (3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M) =
        (s.l:ℝ) * (3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (s.l:ℝ) * (3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M) ≤
        ((s.m:ℝ) + 2) * (3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M) :=
      mul_le_mul_of_nonneg_right hl hnn
    have hE' : (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M =
        3 ^ 14 * C * b.A ^ 14 / b.M +
          ((s.m:ℝ) + 2) * (3 ^ 9 * SKSharp.Twig.rate k s.m * b.A ^ 14 / b.M) := by ring
    have hbound : C * b.L / (b.M * b.v) + ∑ i : Fin s.l, (SKSharp.Twig.rate k s.m * b.A ^ 13 / b.M +
        SKSharp.Twig.rate k s.m * b.A ^ 6 / b.M) ≤
        (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M := by
      rw [hE']
      linarith [hU, hsum, hconst, hmul]
    exact hE.enlarge hbound
  have hPs : ∀ P : Z → Level, (P = s.o ∨ P = s.t ∨ P = s.p) → ∀ i,
      Majorant s.χ (fun z => SKSharp.Heat.Sites.weightedJ b.D (P z) (s.τ z i) b.W (2*(s.m+2)))
        (SKSharp.Twig.rate k s.m * b.A ^ 13 / b.M) ∧
      Majorant s.χ (fun z => ∫ ω, SKSharp.Heat.Sites.pairProjection b.D (P z) (s.τ z i) b.W
          (2*(s.m+2)) ω * SKSharp.Energy.V b.D (P z) ω ∂SKSharp.Path.law b.D)
        (SKSharp.Twig.rate k s.m * b.A ^ 6 / b.M) := fun P hP' i => by
    have h := hP P hP' i
    dsimp only at h
    exact h
  unfold SKSharp.Twig.Ready at hR
  obtain ⟨-, hpm, -, -, hpmap, hτ, -⟩ := hR
  have e_o := hstep s.o (hτ s.e.slot).1 (hτ s.e.slot).2
    (fun i => (hPs s.o (Or.inl rfl) i).1) (fun i => (hPs s.o (Or.inl rfl) i).2)
  have e_t := hstep s.t (hτ s.last).1 (hτ s.last).2
    (fun i => (hPs s.t (Or.inr (Or.inl rfl)) i).1) (fun i => (hPs s.t (Or.inr (Or.inl rfl)) i).2)
  have e_p := hstep s.p hpm hpmap
    (fun i => (hPs s.p (Or.inr (Or.inr rfl)) i).1) (fun i => (hPs s.p (Or.inr (Or.inr rfl)) i).2)
  have hall := (e_o.add e_t).add e_p
  have hg : (3:ℝ) ^ 15 * C + 3 ^ 10 * ((s.m:ℝ) + 2) * (2:ℝ) ^ (k * (s.m + 1) ^ 2) ≤
      (2:ℝ) ^ ((k + d) * (s.m + 1) ^ 2) := tec_geom hC0 k d s.m hd
  have hg' : (3:ℝ) ^ 15 * C + 3 ^ 10 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m ≤
      SKSharp.Twig.rate (k + d) s.m := by
    unfold SKSharp.Twig.rate
    exact hg
  have hfin : (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M +
      (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M +
      (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M ≤
      SKSharp.Twig.rate (k + d) s.m * b.A ^ 14 / b.M := by
    have hid : (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M +
        (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M +
        (3 ^ 14 * C + 3 ^ 9 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M =
        (3 ^ 15 * C + 3 ^ 10 * ((s.m:ℝ) + 2) * SKSharp.Twig.rate k s.m) * b.A ^ 14 / b.M := by ring
    rw [hid]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg' (by positivity)) hM.le
  unfold SKSharp.Twig.EnergyCost
  exact (hall.enlarge hfin).mono (.of_forall fun z => le_rfl)

public theorem TwigEnergyCost : SKSharp.Twig.EnergyCostStatement := by
  unfold SKSharp.Twig.EnergyCostStatement
  intro k C hC
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ((3:ℝ) ^ 15 * C + 2 * 3 ^ 10 + 1) (by norm_num : (1:ℝ) < 2)
  exact ⟨k + d, fun f b Z _ a s hT hR hP => tec_main k C hC d hd b s hT hR hP⟩

end SKSharp.Short.Proofs
