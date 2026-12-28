module
public import SX.EarlyLong.Statements.Mixed
public import HeatTwoPanelResidualPoint

namespace SKSharp.EarlyLong.Proofs

open Filter MeasureTheory Set SKUpper SKSharp.EL
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement

private lemma measurableSet_physInt_aux : MeasurableSet physicalInterior := by
  have h1 : MeasurableSet {q : Level | 0 < (q:ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have h2 : MeasurableSet {q : Level | (q:ℝ) < 1} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  exact h1.inter h2

private lemma measurable_assign_aux (r : MixRoute) :
    Measurable (fun x : Level × Times => r.assign x.2 x.1) := by
  have hu : Measurable (fun x : Level × Times => Function.update (id : Times) r.pivot x.1) :=
    (measurable_update' (a := r.pivot)).comp (measurable_const.prodMk measurable_fst)
  exact (measurable_patchTimes _).comp (measurable_snd.prodMk hu)

private lemma cell_measurable_aux (r : MixRoute) :
    MeasurableSet {x : Level × Times | r.cell x.2 x.1} := by
  have h1 : MeasurableSet {x : Level × Times | x.1 ∈ physicalInterior} :=
    measurableSet_physInt_aux.preimage measurable_fst
  have h2 : MeasurableSet {x : Level × Times | StrictAt 0 (r.tree x.2 x.1)} :=
    (measurableSet_strict_zero r.path.tree).preimage (measurable_assign_aux r)
  exact h1.inter h2

private lemma coeff_measurable_aux (s : Site) (r : MixRoute) :
    Measurable (fun x : Level × Times => r.coeff s x.2 x.1) := by
  have hpc : Measurable (fun x : Level × Times =>
      panelCoefficient s.D s.Q mLeft mRight {r.i, r.j} r.path (r.assign x.2 x.1)) :=
    (panelCoefficient_measurable s.D s.Q mLeft mRight {r.i, r.j} r.path).comp
      (measurable_assign_aux r)
  exact Measurable.ite (cell_measurable_aux r) hpc measurable_const

private lemma phys_measurable_aux (s : Site) (r : MixRoute) :
    Measurable (fun x : Level × Times => r.phys s x.2 x.1) := by
  have hF := endpointProductMoment_measurable s.D s.time.1 id measurable_id
    (fun (_ : Unit) => fun (_ : (JointName 0 → Fin s.D.N → Bool)) => (1:ℝ))
    (fun _ => measurable_const) {r.i, r.j}
  have hpair : Measurable (fun x : Level × Times => (((): Unit), r.assign x.2 x.1)) :=
    measurable_const.prodMk (measurable_assign_aux r)
  have h := (times_family_eval _ hF r.path.tree).comp hpair
  exact h

private lemma phys_bound_aux (s : Site) (r : MixRoute) (σ : Times) (p : Level) :
    ‖r.phys s σ p‖ ≤ 1 * 2 ^ ({r.i, r.j} : Finset ℕ).card :=
  endpointProductMoment_bound s.D s.time.1 id (B := 2) (C := 1) (by norm_num) (by norm_num)
    (fun x hx => by simpa using hx) (fun _ => (1:ℝ)) (fun _ => by simp) {r.i, r.j}
    (r.tree σ p)

private lemma coeff_cap_aux (s : Site) (r : MixRoute) :
    ∃ C : ℝ, ∀ σ : Times,
      |panelCoefficient s.D s.Q mLeft mRight {r.i, r.j} r.path σ| ≤ C :=
  ⟨_, fun σ => panelCoefficient_cap s.D s.Q mLeft mRight {r.i, r.j} r.valid σ⟩

private lemma coeff_norm_le_aux (s : Site) (r : MixRoute) (C : ℝ)
    (hC : ∀ σ : Times, |panelCoefficient s.D s.Q mLeft mRight {r.i, r.j} r.path σ| ≤ C)
    (σ : Times) (p : Level) : ‖r.coeff s σ p‖ ≤ |C| := by
  unfold MixRoute.coeff
  split_ifs
  · rw [Real.norm_eq_abs]
    exact (hC (r.assign σ p)).trans (le_abs_self C)
  · simp

private lemma panel_bound_aux (s : Site) (r : MixRoute) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p σ, ‖r.panel s p σ‖ ≤ b := by
  obtain ⟨C, hC⟩ := coeff_cap_aux s r
  refine ⟨|C| * (1 * 2 ^ ({r.i, r.j} : Finset ℕ).card), by positivity, fun p σ => ?_⟩
  show ‖r.coeff s σ p * r.phys s σ p‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (coeff_norm_le_aux s r C hC σ p) (phys_bound_aux s r σ p) (norm_nonneg _)
    (abs_nonneg _)

public theorem MixedRegular : SKSharp.EL.MixedRegularStatement := by
  intro s r _hv
  refine ⟨?_, panel_bound_aux s r, ?_⟩
  · have h : Measurable (fun x : Level × Times => r.coeff s x.2 x.1 * r.phys s x.2 x.1) :=
      (coeff_measurable_aux s r).mul (phys_measurable_aux s r)
    exact h
  · intro σ
    exact (coeff_measurable_aux s r).comp
      (measurable_fst.prodMk ((measurable_update' (a := r.birth)).comp
        (measurable_const.prodMk measurable_snd)))

end SKSharp.EarlyLong.Proofs
