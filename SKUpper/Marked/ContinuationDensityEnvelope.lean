module
public import SKUpper.Marked.ContinuationDensityGrowth
public import SKUpper.Marked.ContinuationDensityRetained
public import SKUpper.Marked.ComparisonRootGrid

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace SKUpper

open QuantitativePaper

def rowBondAbsSum {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ :=
  ∑ e : Edge m, |Real.sqrt (R.bondVar e)*g e+R.bondShift e|

private theorem markedGridPotential_terminal_lower {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (q : ℕ → Level) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ markedGridPotential R g q 0 x := by
  classical
  let σ : Configuration m := fun i => if 0 ≤ x i then true else false
  have hf : 0 ≤ ∑ i, x i * Paper.spinSign (σ i) := by
    apply Finset.sum_nonneg
    intro i _
    by_cases h : 0 ≤ x i
    · simp [σ, h, Paper.spinSign]
    · have h' := (lt_of_not_ge h).le
      simp [σ, h, Paper.spinSign, h']
  have hb : -rowBondAbsSum R g ≤
      ∑ e : Edge m, (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
        Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) := by
    rw [rowBondAbsSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro e _
    have hh := neg_abs_le ((Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
    simpa only [abs_mul, Paper.abs_spinSign, mul_one] using hh
  have he : -rowBondAbsSum R g ≤ rowEnergy R g x σ := by
    unfold rowEnergy
    linarith
  rw [markedGridPotential, ← Real.log_exp (-rowBondAbsSum R g)]
  apply Real.log_le_log (Real.exp_pos _)
  exact (Real.exp_le_exp.mpr he).trans
    (Finset.single_le_sum (fun τ _ => (Real.exp_pos (rowEnergy R g x τ)).le)
      (Finset.mem_univ σ))

theorem markedGridPotential_lower {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) (j : ℕ)
    (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ markedGridPotential R g q j x := by
  induction j generalizing x with
  | zero => exact markedGridPotential_terminal_lower R g q x
  | succ j ih =>
    let P := vectorBrownianMeasure m
    let mass := Paper.parisiCDF R.μ (q (j+1))
    let u := fun w => markedGridPotential R g q j (edgeField R (q (j+1)) x w (q j))
    have hm : 0 < mass := lt_of_lt_of_le hR.1.1
      (scalarFloor_cdf_lower hR.2.1 (q (j+1)).property.1)
    have hi : Integrable (fun w => Real.exp (mass*u w)) P :=
      markedGridExponentialIntegrability m R hR g q hq h0 j x
    have hInt : Real.exp (mass * (-rowBondAbsSum R g)) ≤
        ∫ w, Real.exp (mass*u w) ∂P := by
      calc
        _ = ∫ _w, Real.exp (mass * (-rowBondAbsSum R g)) ∂P := by simp
        _ ≤ _ := integral_mono (integrable_const _) hi fun w =>
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih _) hm.le)
    rw [markedGridPotential, ite_eq_right hm.ne']
    change -rowBondAbsSum R g ≤ Real.log (∫ w, Real.exp (mass*u w) ∂P)/mass
    apply (le_div_iff₀ hm).mpr
    have hlog := Real.log_le_log (Real.exp_pos _) hInt
    rw [Real.log_exp, mul_comm] at hlog
    exact hlog

theorem markedGridPotential_le_rowAnnealedTail {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (q : ℕ → Level)
    (hq : Antitone q) (h0 : q 0 = 1) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x ≤ rowAnnealedTail R g (q j) x := by
  induction j generalizing x with
  | zero =>
    rw [markedGridPotential, h0, rowAnnealedTail]
    simp only [sub_self, Finset.sum_const_zero, zero_div, add_zero]
    have hpos : 0 < ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    exact Real.log_le_log hpos (by linarith)
  | succ j ih =>
    let l := q (j+1)
    let r := q j
    let U := fun w => markedGridPotential R g q j (edgeField R l x w r)
    let V := fun w => rowAnnealedTail R g r (edgeField R l x w r)
    have hV : Measurable V := by
      unfold V rowAnnealedTail
      apply Measurable.add _ measurable_const
      apply Real.measurable_log.comp
      apply measurable_const.add
      exact Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
        ((measurable_rowEnergy R σ).comp (measurable_const.prodMk
          ((measurable_edgeField_fixed R l r).comp (measurable_const.prodMk measurable_id))))
    have hB := rowAnnealed_brownian_tail R hc g l r (hq (Nat.le_succ j)) x
    exact comparison_annealed_step U V (Paper.parisiCDF R.μ l) (rowAnnealedTail R g l x)
      ⟨Paper.parisiCDF_nonneg R.μ l,Paper.parisiCDF_le_one R.μ l⟩
      (rowAnnealedTail_nonneg R hc g l x) (fun _ => ih _) hV
      (fun _ => rowAnnealedTail_nonneg R hc g r _) hB.1 hB.2

private theorem meshClockLogDensity_le_terminal_shift (mass V : ℕ → ℝ)
    (C : ℝ) (hm : Monotone mass) (hm0 : 0 ≤ mass 0) (hm1 : ∀ j, mass j ≤ 1)
    (hV : ∀ j, -C ≤ V j) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), mass j * (V (j+1)-V j) ≤ V (k+1)+C := by
  let W := fun j => V j+C
  have hW (j : ℕ) : 0 ≤ W j := by
    unfold W
    linarith [hV j]
  have hSame :
      (∑ j ∈ Finset.range (k+1), mass j * (V (j+1)-V j)) =
        ∑ j ∈ Finset.range (k+1), mass j * (W (j+1)-W j) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold W
    ring
  rw [hSame, meshClockLogDensity_stieltjes]
  have hS : 0 ≤ ∑ j ∈ Finset.range k, (mass (j+1)-mass j) * W (j+1) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j))) (hW _)
  exact (by linarith [mul_nonneg hm0 (hW 0)] :
    mass k * W (k+1) - mass 0 * W 0 -
      ∑ j ∈ Finset.range k, (mass (j+1)-mass j) * W (j+1) ≤ mass k * W (k+1)).trans
    (mul_le_of_le_one_left (hW _) (hm1 k))

theorem rowMeshDensity_le_annealed_endpoint {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1)
    (n k : ℕ) (hk : 0 < k) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    rowMeshDensity R g q n k x w ≤ Real.exp (rowAnnealedTail R g (q (n-k))
      (edgeField R (q n) x w (q (n-k))) + rowBondAbsSum R g) := by
  let c := fun j => Paper.parisiCDF R.μ (q (n-j))
  let V := fun j => markedGridPotential R g q (n-j) (meshClockField (rowMeshClock R q n) x j w)
  have hc : Monotone c := by
    intro j l hj
    exact Paper.parisiCDF_monotone _ (hq (Nat.sub_le_sub_left hj n))
  have hV (j : ℕ) : -rowBondAbsSum R g ≤ V j :=
    markedGridPotential_lower R hR g q hq h0 _ _
  have hUpper (j : ℕ) : V j ≤ rowAnnealedTail R g (q (n-j))
      (edgeField R (q n) x w (q (n-j))) :=
    markedGridPotential_le_rowAnnealedTail R (fun i => (hR.2.2.2 i).2.1) g q hq h0 _ _
  apply Real.exp_le_exp.mpr
  change (∑ j ∈ Finset.range k, c j * (V (j+1)-V j)) ≤ _
  obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (meshClockLogDensity_le_terminal_shift c V (rowBondAbsSum R g) hc
    (Paper.parisiCDF_nonneg _ _) (fun _ => Paper.parisiCDF_le_one _ _) hV k').trans
    (add_le_add_left (hUpper _) _)

theorem retainedDyadicDensityEnvelope : RetainedDyadicDensityEnvelopeStatement := by
  intro m R hR g a b x hab
  have hc (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  let B := fun w => Real.exp (rowAnnealedTail R g b (edgeField R a x w b) + rowBondAbsSum R g)
  refine ⟨B, ?_, ?_⟩
  · simpa only [B, Real.exp_add] using
      ((rowAnnealed_brownian_tail R hc g a b hab.le x).1.mul_const
        (Real.exp (rowBondAbsSum R g)))
  · intro l
    apply Filter.Eventually.of_forall
    intro w
    let n : ℕ := 2^l
    have hn : 0 < n := Nat.pow_pos (by norm_num)
    have he : 2*n-n = n := by omega
    have hq := retainedEdgeGrid_antitone a b hab.le n
    have h0 := retainedEdgeGrid_zero a b n
    have h := rowMeshDensity_le_annealed_endpoint R hR g (retainedEdgeGrid a b n)
      hq h0 (2*n) n hn x w
    rw [he, retainedEdgeGrid_middle a b hn, retainedEdgeGrid_end a b hn] at h
    rw [Real.norm_eq_abs, abs_of_pos]
    · exact h
    · exact Real.exp_pos _

theorem freshEdgeNormalization_of_retainedDyadicConvergence
    (h : RetainedDyadicDensityConvergenceStatement) : FreshEdgeNormalizationStatement :=
  freshEdgeNormalization_of_retainedMeshLimit
    (freshEdgeMeshLimit_of_retainedDyadic h retainedDyadicDensityEnvelope)

end SKUpper
