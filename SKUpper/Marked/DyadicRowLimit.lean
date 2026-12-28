module
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Marked.ComparisonRootConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SKUpper.Marked
open QuantitativePaper

private theorem retained_one_upper (a : Level) (n j : ℕ) (hj : j ≤ n) :
    retainedEdgeGrid a 1 n j = 1 := by
  simp [retainedEdgeGrid,Nat.sub_eq_zero_of_le hj]

private theorem retained_one_lower (a : Level) (n j : ℕ) (hj : j ≤ n) :
    retainedEdgeGrid a 1 n (n+j) = rowGridLevel a n j := by
  simp [retainedEdgeGrid,rowGridLevel,min_eq_left hj]

private theorem uniform_grid_at_one {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g 1 n j x = gridPotential R g 1 n 0 x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, show ((1 : Level) : ℝ) = 1 by rfl, sub_self,zero_mul,zero_div,sub_zero]
    simp only [projIcc_of_mem _ (show (1:ℝ) ∈ Icc 0 1 by simp), edgeField_self,
      integral_const,probReal_univ,one_smul,Real.log_exp]
    split_ifs with hm
    · exact ih
    · rw [mul_div_cancel_left₀ _ hm]
      exact ih

private theorem retained_padded {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (hj : j ≤ n) (x : Fin m → ℝ) :
    markedGridPotential R g (retainedEdgeGrid a 1 n) (n+j) x = gridPotential R g a n j x := by
  induction j generalizing x with
  | zero =>
    simp only [Nat.add_zero,gridPotential]
    have same (k : ℕ) (hk : k ≤ n) : markedGridPotential R g (retainedEdgeGrid a 1 n) k x =
        Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [markedGridPotential,retained_one_upper _ _ _ hk,retained_one_upper _ _ _ (by omega)]
        simp only [edgeField_self,integral_const,probReal_univ,one_smul,Real.log_exp]
        split_ifs with hm
        · exact ih (by omega)
        · simpa only [mul_div_cancel_left₀ _ hm] using ih (by omega)
    exact same n le_rfl
  | succ j ih =>
    rw [Nat.add_succ, markedGridPotential,gridPotential]
    simp only [show n+j+1 = n+(j+1) by omega,retained_one_lower _ _ _ hj,
      retained_one_lower _ _ _ (show j ≤ n by omega),ih (by omega)]
    rfl

theorem dyadicPotentialLimit (h : RetainedDyadicPotentialLocalUniformStatement)
    {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun l : ℕ => gridPotential R g a (2^l) (2^l) x) atTop (𝓝 (rowPotential R g a x)) := by
  rcases lt_or_eq_of_le a.2.2 with ha | ha
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h m R hr g a 1 ha (‖x‖+1) (by positivity) (ε/2) (half_pos hε)] with l hl
    let n := 2^l
    have e := hl (2*n) le_rfl x (by linarith)
    have hn : 0 < n := Nat.pow_pos (by norm_num)
    rw [retainedEdgeGrid_end a 1 hn,show 2*n = n+n by omega,retained_padded R g a n n le_rfl x] at e
    exact lt_of_le_of_lt e (half_lt_self hε)
  · have e : a = 1 := Subtype.ext ha
    subst a
    have eq (l : ℕ) : gridPotential R g 1 (2^l) (2^l) x = gridPotential R g 1 0 0 x :=
      uniform_grid_at_one R g (2^l) (2^l) x
    unfold rowPotential
    simp_rw [eq]
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun _ => tendsto_const_nhds.limUnder_eq))

def TrialRowsAdmissibleStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), 2 ≤ D.N → SectionFive D K tag →
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ))

theorem rowLimit (h : RetainedDyadicPotentialLocalUniformStatement) (rows : TrialRowsAdmissibleStatement) :
    RowLimitStatement := by
  refine ⟨?_,rows⟩
  intro m R hr
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hr.2.2.2 i).2.1.measurable
  have rt := rowRoot_integrable_of_admissible R hr
  exact ⟨dyadicPotentialLimit h R hr,measurable_rowPotential R hc,rt.1.1,rt.1.2,rt.2,
    rowRoot_normalized_L1 R hr (fun g => dyadicPotentialLimit h R hr g 0 0)⟩

end SKUpper.Marked
