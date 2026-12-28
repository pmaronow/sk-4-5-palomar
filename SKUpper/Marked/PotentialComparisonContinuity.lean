module
public import SKUpper.Marked.PotentialComparisonBlock
public import SKUpper.Marked.DyadicRowLimit

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

theorem gridPotential_eq_markedGridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x = markedGridPotential R g (rowGridLevel a n) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, markedGridPotential, rowGridLevel, ih]
    rfl

theorem markedGridPotential_abs_sub_le_field {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (q : ℕ → Level) (j : ℕ) (x y : Fin m → ℝ) :
    |markedGridPotential R g q j x - markedGridPotential R g q j y| ≤
      ‖rowGaussianEnergy m (WithLp.toLp 2 x) - rowGaussianEnergy m (WithLp.toLp 2 y)‖ := by
  rw [markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    (finiteStateGaussianTerminalCascade_lipschitz (rowEnergy R g 0)
      (fun i => Paper.parisiCDF R.μ (q (i + 1))) (fun _ => Paper.parisiCDF_nonneg _ _)
      (fun i => rowGaussianInput R (q (i + 1)) (q i)) j).norm_sub_le
      (rowGaussianEnergy m (WithLp.toLp 2 x)) (rowGaussianEnergy m (WithLp.toLp 2 y))

private theorem markedGridPotential_abs_sub_le_clock {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (q : ℕ → Level) (hq : Antitone q)
    (n j : ℕ) (x : Fin m → ℝ) :
    |markedGridPotential R g q (n + j) x - markedGridPotential R g q n x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * rowClockIncrement R (q (n + j)) (q n) +
      ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockIncrement R (q (n + j)) (q n)) *
        (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) := by
  let V := rowEnergy R g 0
  let w := fun i => Paper.parisiCDF R.μ (q (i + 1))
  let L := fun i => rowGaussianInput R (q (i + 1)) (q i)
  let U := finiteStateGaussianTerminalCascade V w L
  let X := rowGaussianEnergy m (WithLp.toLp 2 x)
  let a := q (n + j)
  let b := q n
  let G := finiteStateGaussianStep 0 (rowGaussianInput R a b) (U n)
  have hw (i : ℕ) : 0 ≤ w i := Paper.parisiCDF_nonneg _ _
  have hδ (k : ℕ) (_ : k < j) : |w (n + k) - 0| ≤ (1 : ℝ) := by
    rw [sub_zero, abs_of_nonneg (hw _)]
    exact Paper.parisiCDF_le_one _ _
  have hU : |U (n + j) X - G X| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * rowClockIncrement R a b := by
    simpa only [mul_one] using
      (rowGaussianBlock_mass_abs_sub_le R hc V q hq w hw n j 0 1 le_rfl hδ X)
  have hG := rowGaussianStep_zero_mass_abs_sub_le R hc (hq (Nat.le_add_right n j))
    (U n) (finiteStateGaussianTerminalCascade_lipschitz V w hw L n) X
  rw [markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  exact (abs_sub_le _ (G X) _).trans (add_le_add hU hG)

private theorem tendsto_retained_gridPoint (hU : RetainedDyadicPotentialLocalUniformStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    {a b : Level} (hab : a < b) (x : Fin m → ℝ) (u : Level) (k : ℕ → ℕ)
    (hk : ∀ l, k l ≤ 2 * 2 ^ l) (hu : ∀ l, retainedEdgeGrid a b (2 ^ l) (k l) = u) :
    Tendsto (fun l => markedGridPotential R g (retainedEdgeGrid a b (2 ^ l)) (k l) x)
      atTop (𝓝 (rowPotential R g u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hU m R hR g a b hab (‖x‖ + 1) (by positivity) (ε / 2) (half_pos hε)] with l hl
  have hx := hl (k l) (hk l) x (by linarith)
  rw [hu l] at hx
  rw [Real.dist_eq]
  exact hx.trans_lt (half_lt_self hε)

private def rowClockDistance {m : ℕ} (R : CascadeRow m) (a b : Level) : ℝ :=
  ∑ i, |R.clock i b - R.clock i a|

private theorem rowClockDistance_comm {m : ℕ} (R : CascadeRow m) (a b : Level) :
    rowClockDistance R a b = rowClockDistance R b a :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

private theorem rowClockDistance_eq_increment {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    rowClockDistance R a b = rowClockIncrement R a b :=
  Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (hc i hab))

private theorem rowPotential_abs_sub_le_clock (hU : RetainedDyadicPotentialLocalUniformStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) :
    |rowPotential R g a x - rowPotential R g b x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * rowClockDistance R a b +
      ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockDistance R a b) *
        (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) := by
  have hc (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  have ordered (u v : Level) (huv : u < v) :
      |rowPotential R g u x - rowPotential R g v x| ≤
        ‖rowGaussianEnergy m‖ ^ 2 * rowClockDistance R u v +
        ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockDistance R u v) *
          (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) := by
    let n (l : ℕ) := (2 : ℕ) ^ l
    have hn (l : ℕ) : 0 < n l := Nat.pow_pos (by norm_num)
    have hm (l : ℕ) : retainedEdgeGrid u v (n l) (n l) = v :=
      retainedEdgeGrid_middle u v (hn l)
    have he (l : ℕ) : retainedEdgeGrid u v (n l) (2 * n l) = u :=
      retainedEdgeGrid_end u v (hn l)
    have ha := tendsto_retained_gridPoint hU R hR g huv x u (fun l => 2 * n l)
      (fun _ => le_rfl) he
    have hb := tendsto_retained_gridPoint hU R hR g huv x v n (fun l => by
      change n l ≤ 2 * n l
      omega) hm
    apply le_of_tendsto (ha.sub hb).abs
    apply Eventually.of_forall
    intro l
    have h := markedGridPotential_abs_sub_le_clock R hc g (retainedEdgeGrid u v (n l))
      (retainedEdgeGrid_antitone u v huv.le (n l)) (n l) (n l) x
    rw [show n l + n l = 2 * n l by omega, he l, hm l,
      ← rowClockDistance_eq_increment R hc huv.le] at h
    exact h
  rcases lt_trichotomy a b with hab | hab | hba
  · exact ordered a b hab
  · subst b
    simp [rowClockDistance]
  · rw [abs_sub_comm, rowClockDistance_comm R a b]
    exact ordered b a hba

theorem rowPotential_abs_sub_le_field (hU : RetainedDyadicPotentialLocalUniformStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (a : Level) (x y : Fin m → ℝ) :
    |rowPotential R g a x - rowPotential R g a y| ≤
      ‖rowGaussianEnergy m (WithLp.toLp 2 x) - rowGaussianEnergy m (WithLp.toLp 2 y)‖ := by
  apply le_of_tendsto ((dyadicPotentialLimit hU R hR g a x).sub
    (dyadicPotentialLimit hU R hR g a y)).abs
  exact Eventually.of_forall fun l => by
    simpa only [gridPotential_eq_markedGridPotential] using
      markedGridPotential_abs_sub_le_field R g (rowGridLevel a (2 ^ l)) (2 ^ l) x y

theorem rowPotentialJointContinuity_of_retained (hU : RetainedDyadicPotentialLocalUniformStatement) :
    RowPotentialJointContinuityStatement := by
  intro m R hR g
  have hc (i : Fin m) : Continuous (R.clock i) := (hR.2.2.2 i).2.2.choose_spec.continuous
  let U (z : Level × (Fin m → ℝ)) := rowPotential R g z.1 z.2
  let E (x : Fin m → ℝ) := rowGaussianEnergy m (WithLp.toLp 2 x)
  have hE : Continuous E :=
    (rowGaussianEnergy m).continuous.comp (PiLp.continuous_toLp 2 _)
  change Continuous U
  rw [continuous_iff_continuousAt]
  intro p
  let d (z : Level × (Fin m → ℝ)) := rowClockDistance R z.1 p.1
  let B (z : Level × (Fin m → ℝ)) :=
    ‖rowGaussianEnergy m‖ ^ 2 * d z +
    ‖rowGaussianEnergy m‖ * Real.sqrt (d z) * (∫ w : Field m, ‖w‖ ∂stdGaussian (Field m)) +
    ‖E z.2 - E p.2‖
  have hd : Continuous d := by
    unfold d rowClockDistance
    exact continuous_finsetSum _ fun i _ => (continuous_const.sub ((hc i).comp continuous_fst)).abs
  have hB : Continuous B := by
    unfold B
    exact ((continuous_const.mul hd).add
      ((continuous_const.mul (Real.continuous_sqrt.comp hd)).mul continuous_const)).add
        (((hE.comp continuous_snd).sub continuous_const).norm)
  have hlim : Tendsto B (𝓝 p) (𝓝 0) := by
    simpa [B, d, rowClockDistance] using (hB.continuousAt : ContinuousAt B p).tendsto
  change Tendsto U (𝓝 p) (𝓝 (U p))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hlim
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (rowPotential R g p.1 z.2) _).trans (add_le_add
    (rowPotential_abs_sub_le_clock hU R hR g z.1 p.1 z.2)
    (rowPotential_abs_sub_le_field hU R hR g p.1 z.2 p.2))

end SKUpper.Marked
