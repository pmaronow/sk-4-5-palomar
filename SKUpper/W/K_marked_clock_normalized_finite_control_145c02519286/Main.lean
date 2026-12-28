module
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
import all SKUpper.Marked.PotentialComparisonMesh
import all SKUpper.Marked.PotentialComparisonLimit
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import FourPapersCommon.FiniteStateCovarianceSchedule
import FourPapersCommon.FiniteStateCascadeUniformHessian
import FourPapersCommon.BrownianClockRescaling
import FourPapersCommon.GaussianFiniteVectorLawEquality
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology NNReal BigOperators ContDiff

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

open private exists_markedGrid_common_refinement sortedGrid sortedGrid_antitone
  sortedGrid_zero sortedGrid_last from SKUpper.Marked.PotentialComparisonMesh
open private rowGridLevel_antitone' rowGridLevel_zero' rowGridLevel_last
  rowGridLevel_gap_le rowClockIncrement_le_of_gap from SKUpper.Marked.PotentialComparisonLimit
open private admissible_rounded rawLaw_eq_density oldWeight measurable_oldWeight rowTreeWeight
  measurable_rowTreeWeight rowTreeWeight_nonneg rowGibbsWeight rowPartition_pos edgeLogWeight
  rowPotential_abs_bound rowPotentialConst rowPotentialConst_nonneg rowBondLinear rowBondLinear_add rowFieldEnergy
  integrable_exp_couplingNorm rowPathSize clockLine canonicalBrownian_le_pathSize integrable_exp_rowPathSize
  from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private theorem retained_tree_levels {k : ℕ} (G : OriginalTree k) (j : ℕ) :
    ((sourceMesh G).tree G j).level = G.level := by
  funext d
  change (sourceMesh G).round j (G.level d) = G.level d
  by_cases hd : d ≤ G.depth
  · exact (sourceMesh G).retain j _ ⟨⟨d, Nat.lt_succ_of_le hd⟩, rfl⟩
  · have h : G.level d = 0 := le_antisymm
      ((G.schedule.1 (by omega : G.depth ≤ d)).trans G.schedule.2.2.le) (bot_le (a := G.level d))
    rw [h, (sourceMesh G).zero]

private theorem rounded_mass_ae_range {m : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (R : CascadeRow m) (j : ℕ) :
    ∀ᵐ p ∂((M.row R j).μ : Measure Level), p ∈ range (M.round j) := by
  rw [show ((M.row R j).μ : Measure Level) = (R.μ : Measure Level).map (M.round j) from
    ProbabilityMeasure.toMeasure_map _]
  exact ae_map_mem_range (M.finite j).measurableSet (M.measurable j).aemeasurable

private theorem constant_mass_block {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (V : Configuration m → ℝ)
    (Q : ℕ → Level) (hQ : Antitone Q) (n k : ℕ) (mass : ℝ)
    (hf : ∀ j < k, Paper.parisiCDF R.μ (Q (n + j + 1)) = mass ∨
      Q (n + j + 1) = Q (n + j)) :
    let U := finiteStateGaussianTerminalCascade V
      (fun i => Paper.parisiCDF R.μ (Q (i + 1)))
      (fun i => rowGaussianInput R (Q (i + 1)) (Q i))
    U (n + k) = finiteStateGaussianStep mass (rowGaussianInput R (Q (n + k)) (Q n)) (U n) := by
  intro U
  induction k with
  | zero => simp only [Nat.add_zero, rowGaussianInput_self, finiteStateGaussianStep_zero_input]
  | succ k ih =>
    let a := Q (n + k + 1)
    let b := Q (n + k)
    have hstep : U (n + (k + 1)) = finiteStateGaussianStep mass
        (rowGaussianInput R a b) (U (n + k)) := by
      change finiteStateGaussianStep (Paper.parisiCDF R.μ a) (rowGaussianInput R a b) (U (n + k)) = _
      rcases hf k (Nat.lt_succ_self k) with h | h
      · rw [show Paper.parisiCDF R.μ a = mass from h]
      · rw [show a = b from h, rowGaussianInput_self]
        simp only [finiteStateGaussianStep_zero_input]
    rw [hstep, ih (fun j hj => hf j (hj.trans (Nat.lt_succ_self k)))]
    exact rowGaussianStep_split R hc (hQ (Nat.le_succ (n + k))) (hQ (Nat.le_add_right n k))
      mass _ (finiteStateGaussianTerminalCascade_lipschitz V _ (fun _ => Paper.parisiCDF_nonneg _ _) _ n)

private theorem marked_grid_eq_of_flat_refinement {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m) (q Q : ℕ → Level)
    (hQ : Antitone Q) (n : ℕ) (e : ℕ → ℕ) (he₀ : e 0 = 0)
    (he : ∀ j < n, e j ≤ e (j + 1)) (heq : ∀ j ≤ n, Q (e j) = q j)
    (hflat : ∀ j < n, ∀ p ∈ Ico (q (j + 1)) (q j),
      Paper.parisiCDF R.μ p = Paper.parisiCDF R.μ (q (j + 1))) (x : Fin m → ℝ) :
    markedGridPotential R g q n x = markedGridPotential R g Q (e n) x := by
  simp only [markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  let U := fun (z : ℕ → Level) => finiteStateGaussianTerminalCascade (rowEnergy R g 0)
    (fun i => Paper.parisiCDF R.μ (z (i + 1))) (fun i => rowGaussianInput R (z (i + 1)) (z i))
  suffices h : U q n = U Q (e n) from congrFun h _
  induction n with
  | zero => rw [he₀]; rfl
  | succ n ih =>
    have hp : U q n = U Q (e n) :=
      ih (fun j hj => he j (hj.trans (Nat.lt_succ_self n)))
        (fun j hj => heq j (hj.trans (Nat.le_succ n)))
        (fun j hj => hflat j (hj.trans (Nat.lt_succ_self n)))
    let k := e (n + 1) - e n
    have hk : e n + k = e (n + 1) := Nat.add_sub_of_le (he n (Nat.lt_succ_self n))
    have ha := heq (n + 1) le_rfl
    have hb := heq n (Nat.le_succ n)
    have hf (j : ℕ) (hj : j < k) :
        Paper.parisiCDF R.μ (Q (e n + j + 1)) = Paper.parisiCDF R.μ (q (n + 1)) ∨
        Q (e n + j + 1) = Q (e n + j) := by
      have hlo : q (n + 1) ≤ Q (e n + j + 1) := ha ▸ hQ (by omega)
      have hhi : Q (e n + j) ≤ q n := hb ▸ hQ (Nat.le_add_right _ _)
      have hsub : Q (e n + j + 1) ≤ Q (e n + j) := hQ (Nat.le_succ _)
      by_cases hlt : Q (e n + j + 1) < q n
      · exact Or.inl (hflat n (Nat.lt_succ_self n) _ ⟨hlo, hlt⟩)
      · exact Or.inr (hsub.antisymm ((le_of_not_gt hlt).trans' hhi))
    have hblock := constant_mass_block R hc (rowEnergy R g 0) Q hQ (e n) k
      (Paper.parisiCDF R.μ (q (n + 1))) hf
    change U Q (e n + k) = finiteStateGaussianStep _
      (rowGaussianInput R (Q (e n + k)) (Q (e n))) (U Q (e n)) at hblock
    rw [hk, ha, hb, ← hp] at hblock
    exact hblock.symm

private theorem rowPotential_eq_marked_grid_of_flat {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a : Level) (q : ℕ → Level) (n : ℕ) (hq : Antitone q)
    (hstart : q 0 = 1) (hend : q n = a)
    (hflat : ∀ j < n, ∀ p ∈ Ico (q (j + 1)) (q j),
      Paper.parisiCDF R.μ p = Paper.parisiCDF R.μ (q (j + 1))) (x : Fin m → ℝ) :
    rowPotential R g a x = markedGridPotential R g q n x := by
  have hc (i : Fin m) := (hR.2.2.2 i).2.1
  choose C hC using fun i => (hR.2.2.2 i).2.2
  let B (l : ℕ) := (∑ i, (C i : ℝ)) * (1 / (((2 : ℕ)^l : ℕ) : ℝ))
  have hb : Tendsto B atTop (𝓝 0) := by
    have hp : Tendsto (fun l : ℕ => (2 : ℝ)^l) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa only [B, Nat.cast_pow, Nat.cast_ofNat, mul_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp |>.const_mul (∑ i, (C i : ℝ))
  have hdiff (l : ℕ) :
      |gridPotential R g a (2^l) (2^l) x - markedGridPotential R g q n x| ≤
        ‖rowGaussianEnergy m‖ ^ 2 * B l := by
    let p := rowGridLevel a (2^l)
    have hp := rowGridLevel_antitone' a (2^l)
    have hn : 0 < (2 : ℕ)^l := by positivity
    obtain ⟨Q, N, e, f, hQ, he₀, hen, he, heq, hf₀, hfn, hf, hfq⟩ :=
      exists_markedGrid_common_refinement p q (2^l) n hp hq a (rowGridLevel_zero' _ _) hstart
        (rowGridLevel_last a hn) hend
    rw [gridPotential_eq_markedGridPotential,
      marked_grid_eq_of_flat_refinement R hc g q Q hQ n f hf₀ hf hfq hflat x, hfn]
    have h := markedGridPotential_refinement_abs_sub_le R hc g p Q hp hQ (2^l) e he₀ he heq
      (B l) (fun j _ => rowClockIncrement_le_of_gap R hc C hC (hp (Nat.le_succ j))
        (rowGridLevel_gap_le a hn j)) x
    rw [hen] at h
    refine h.trans ?_
    conv_rhs => rw [← mul_one (‖rowGaussianEnergy m‖ ^ 2 * B l)]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (Paper.parisiCDF_nonneg R.μ (p (2^l)))).trans (Paper.parisiCDF_le_one R.μ (p 0)))
      (by dsimp only [B]; positivity)
  have hlim := dyadicPotentialLimit retainedDyadicPotentialLocalUniform R hR g a x
  have hn := (hlim.sub (tendsto_const_nhds (x := markedGridPotential R g q n x))).abs
  have hb' := hb.const_mul (‖rowGaussianEnergy m‖ ^ 2)
  have hz := le_of_tendsto_of_tendsto hn hb' (Eventually.of_forall hdiff)
  simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using hz

private theorem exists_flat_grid (S : Set Level) (hS : S.Finite) (a : Level) :
    ∃ (q : ℕ → Level) (n : ℕ), Antitone q ∧ q 0 = 1 ∧ q n = a ∧
      ∀ (μ : Paper.ParisiMeasure), (∀ᵐ p ∂(μ : Measure Level), p ∈ S) →
        ∀ j < n, ∀ p ∈ Ico (q (j + 1)) (q j), Paper.parisiCDF μ p = Paper.parisiCDF μ (q (j + 1)) := by
  classical
  let F : Finset Levelᵒᵈ := insert (OrderDual.toDual 1) (insert (OrderDual.toDual a)
    ((hS.toFinset.filter fun p => a ≤ p).image OrderDual.toDual))
  have h1 : OrderDual.toDual (1 : Level) ∈ F := Finset.mem_insert_self _ _
  have ha : OrderDual.toDual a ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hlen : 0 < F.card := Finset.card_pos.mpr ⟨_, h1⟩
  let q := sortedGrid F hlen
  let n := F.card - 1
  have hmin (p : Levelᵒᵈ) (hp : p ∈ F) : a ≤ OrderDual.ofDual p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact a.property.2
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact le_rfl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hv).2
  refine ⟨q, n, sortedGrid_antitone F hlen, sortedGrid_zero F hlen h1,
    sortedGrid_last F hlen a ha hmin, ?_⟩
  intro μ hμ j hj p hp
  have hgap (v : Level) (hv : v ∈ S) (hv' : q (j + 1) < v) (hvp : v ≤ p) : False := by
    have hvF : OrderDual.toDual v ∈ F := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, ?_, rfl⟩))
      refine Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hv, ?_⟩
      have he : q n = a := sortedGrid_last F hlen a ha hmin
      rw [← he]
      exact (sortedGrid_antitone F hlen (by omega : j + 1 ≤ n)).trans hv'.le
    obtain ⟨t, ht⟩ := (Finset.range_orderEmbOfFin F rfl ▸ show
      OrderDual.toDual v ∈ (↑F : Set Levelᵒᵈ) from hvF :
      OrderDual.toDual v ∈ Set.range (F.orderEmbOfFin rfl))
    have hq' (i : ℕ) (hi : i ≤ n) :
        OrderDual.toDual (q i) = F.orderEmbOfFin rfl ⟨i, by omega⟩ := by
      simp [q, sortedGrid, n, min_eq_left hi]
    have hlow : F.orderEmbOfFin rfl ⟨j, by omega⟩ < F.orderEmbOfFin rfl t := by
      rw [ht, ← hq' j (by omega)]
      exact hvp.trans_lt hp.2
    have hhigh : F.orderEmbOfFin rfl t < F.orderEmbOfFin rfl ⟨j + 1, by omega⟩ := by
      rw [ht, ← hq' (j + 1) (by omega)]
      exact hv'
    have hl := (F.orderEmbOfFin rfl).lt_iff_lt.mp hlow
    have hh := (F.orderEmbOfFin rfl).lt_iff_lt.mp hhigh
    change j < t.val at hl
    change t.val < j + 1 at hh
    omega
  have he : (Iic p : Set Level) =ᵐ[(μ : Measure Level)] Iic (q (j + 1)) := by
    filter_upwards [hμ] with v hv
    exact propext ⟨fun h => le_of_not_gt (fun hn => hgap v hv hn h), fun h => h.trans hp.1⟩
  change ((μ : Measure Level) (Iic p)).toReal = ((μ : Measure Level) (Iic (q (j + 1)))).toReal
  rw [measure_congr he]

private def blendClocks {m : ℕ} (R S : CascadeRow m) (t : ℝ) : CascadeRow m :=
  { R with clock := fun i q => (1 - t) * R.clock i q + t * S.clock i q }

private theorem blendClocks_admissible {m : ℕ} {R S : CascadeRow m}
    (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : AdmissibleRow (blendClocks R S t) := by
  refine ⟨hR.1, hR.2.1, hR.2.2.1, fun i => ?_⟩
  obtain ⟨hR0, hRm, A, hA⟩ := hR.2.2.2 i
  obtain ⟨hS0, hSm, B, hB⟩ := hS.2.2.2 i
  exact ⟨by simp [blendClocks, hR0, hS0], fun _ _ hpq =>
    add_le_add (mul_le_mul_of_nonneg_left (hRm hpq) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hSm hpq) ht.1),
    ⟨_, ((lipschitzWith_smul (β := ℝ) (1 - t)).comp hA).add
      ((lipschitzWith_smul (β := ℝ) t).comp hB)⟩⟩

private theorem spectralCovariance_smul {m : ℕ} (c : ℝ)
    (L : Field m →L[ℝ] FiniteStateField (Configuration m)) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (c • L) σ τ = c^2 * finiteStateSpectralCovariance L σ τ := by
  classical
  simp only [finiteStateSpectralCovariance, smul_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem blendClocks_covariance {m : ℕ} (R S : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hS : ∀ i, Monotone (S.clock i))
    {a b : Level} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ τ : Configuration m) :
    finiteStateSpectralCovariance (rowGaussianInput (blendClocks R S t) a b) σ τ =
      finiteStateSpectralCovariance (Real.sqrt t • rowGaussianInput S a b) σ τ +
      finiteStateSpectralCovariance (Real.sqrt (1 - t) • rowGaussianInput R a b) σ τ := by
  rw [spectralCovariance_smul, spectralCovariance_smul, Real.sq_sqrt ht.1, Real.sq_sqrt (sub_nonneg.mpr ht.2)]
  have hm (i : Fin m) : Monotone ((blendClocks R S t).clock i) := fun _ _ h =>
    add_le_add (mul_le_mul_of_nonneg_left (hR i h) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hS i h) ht.1)
  rw [rowGaussianInput_covariance _ hm hab, rowGaussianInput_covariance _ hS hab,
    rowGaussianInput_covariance _ hR hab, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [blendClocks]
  ring

private def splitSchedule (a : ℕ → ℝ) (i : ℕ) : ℝ := a (i / 2)

private def splitGaussian {m : ℕ} (R S : CascadeRow m) (q : ℕ → Level) (i : ℕ) :
    Field m →L[ℝ] FiniteStateField (Configuration m) :=
  rowGaussianInput (if i % 2 = 0 then R else S) (q (i / 2 + 1)) (q (i / 2))

private def splitUp (i : ℕ) : Bool := decide (i % 2 = 1)

private theorem split_cascade_eq {m : ℕ} (R S : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hS : ∀ i, Monotone (S.clock i))
    (V : Configuration m → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (q : ℕ → Level) (hq : Antitone q) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    finiteStateGaussianScheduledTerminalCascade V (splitSchedule a) (splitGaussian R S q) splitUp (2 * n) t =
      finiteStateGaussianTerminalCascade V a
        (fun j => rowGaussianInput (blendClocks R S t) (q (j+1)) (q j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [finiteStateGaussianScheduledTerminalCascade]
    rw [ih]
    have h0 : (2*n) % 2 = 0 := by omega
    have h1 : (2*n+1) % 2 = 1 := by omega
    have hd0 : (2*n) / 2 = n := by omega
    have hd1 : (2*n+1) / 2 = n := by omega
    simp only [splitSchedule, splitGaussian, splitUp, h0, h1, hd0, hd1,
      finiteStateScheduleScale, zero_ne_one, one_ne_zero, decide_true, decide_false, ite_true,
      ite_false, Bool.false_eq_true]
    funext H
    apply finiteStateGaussianStep_convolution_of_covariance
    · exact blendClocks_covariance R S hR hS (hq (Nat.le_succ n)) ht
    · exact finiteStateGaussianTerminalCascade_lipschitz V a ha _ n

private theorem scheduled_eq_terminal {m : ℕ} (V : Configuration m → ℝ) (a : ℕ → ℝ)
    (A : ℕ → Field m →L[ℝ] FiniteStateField (Configuration m)) (up : ℕ → Bool)
    (j : ℕ) (t : ℝ) :
    finiteStateGaussianScheduledTerminalCascade V a A up j t =
      finiteStateGaussianTerminalCascade V a (fun i => finiteStateScheduleScale (up i) t • A i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change finiteStateGaussianStep (a j) (finiteStateScheduleScale (up j) t • A j)
      (finiteStateGaussianScheduledTerminalCascade V a A up j t) = _
    rw [ih]
    rfl

private def scheduledTimeBound {m : ℕ} (a : ℕ → ℝ)
    (A : ℕ → Field m →L[ℝ] FiniteStateField (Configuration m)) (j : ℕ) : ℝ≥0 :=
  ∑ i ∈ Finset.range j, finiteStateGaussianGeneratorBound (a i) (A i) 1 1

private def scheduledTimeData {m : ℕ} (V : Configuration m → ℝ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (ha1 : a 0 ≤ 1) (hanti : Antitone a)
    (A : ℕ → Field m →L[ℝ] FiniteStateField (Configuration m)) (up : ℕ → Bool) (j : ℕ) :
    FiniteStateGaussianTimeData (finiteStateGaussianScheduledTerminalCascade V a A up j)
      1 1 (scheduledTimeBound a A j) := by
  have hsecond (k : ℕ) (t : ℝ) (H : FiniteStateField (Configuration m)) :
      ‖fderiv ℝ (fderiv ℝ (finiteStateGaussianScheduledTerminalCascade V a A up k t)) H‖ ≤ (1 : ℝ) := by
    rw [scheduled_eq_terminal, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact norm_finiteStateCascade_secondJet_le_one V a ha ha1 hanti _ k H
  induction j with
  | zero =>
    let d := finiteStateGaussianTerminalTimeData V
    exact {
      time := d.time
      cont := d.cont
      first_cont := d.first_cont
      second_cont := d.second_cont
      spatial_C2 := d.spatial_C2
      first_bound := d.first_bound
      second_bound := fun t _ => hsecond 0 t
      time_cont := d.time_cont
      time_hasDeriv := d.time_hasDeriv
      time_bound := by simpa only [scheduledTimeBound, Finset.range_zero, Finset.sum_empty] using d.time_bound }
  | succ j ih =>
    have hd : FiniteStateGaussianTimeData (finiteStateGaussianScheduledTerminalCascade V a A up (j + 1))
        1 (1 + 2 * Real.toNNReal (a j) * 1^2)
        (scheduledTimeBound a A (j + 1)) := by
      cases h : up j with
      | false =>
        simpa only [finiteStateGaussianScheduledTerminalCascade, finiteStateScheduleScale, h,
          Bool.false_eq_true, ite_false, scheduledTimeBound, Finset.sum_range_succ] using
          finiteStateGaussianTimeStep ih (a j) (ha j) (A j)
      | true =>
        simpa only [finiteStateGaussianScheduledTerminalCascade, finiteStateScheduleScale, h, ite_true,
          scheduledTimeBound, Finset.sum_range_succ] using
          finiteStateGaussianPositiveTimeStep ih (a j) (ha j) (A j)
    exact {
      time := hd.time
      cont := hd.cont
      first_cont := hd.first_cont
      second_cont := hd.second_cont
      spatial_C2 := hd.spatial_C2
      first_bound := hd.first_bound
      second_bound := fun t _ => hsecond (j + 1) t
      time_cont := hd.time_cont
      time_hasDeriv := hd.time_hasDeriv
      time_bound := hd.time_bound }

private theorem bound_split_time {m : ℕ} (R S : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (hS : ∀ i, Monotone (S.clock i))
    (a : ℕ → ℝ) (ha : ∀ i, a i ∈ Icc 0 1) (q : ℕ → Level) (hq : Antitone q) (n : ℕ) :
    (scheduledTimeBound (splitSchedule a) (splitGaussian R S q) (2*n) : ℝ) ≤
      (m : ℝ) * ‖rowGaussianEnergy m‖^2 *
        (rowClockIncrement R (q n) (q 0) + rowClockIncrement S (q n) (q 0)) := by
  let c := (m : ℝ) * ‖rowGaussianEnergy m‖^2
  have gen (U : CascadeRow m) (hU : ∀ i, Monotone (U.clock i)) (i : ℕ) :
      (finiteStateGaussianGeneratorBound (a i) (rowGaussianInput U (q (i+1)) (q i)) 1 1 : ℝ)
        ≤ c * rowClockIncrement U (q (i+1)) (q i) := by
    rw [finiteStateGaussianGeneratorBound_coe]
    simp only [Fintype.card_fin, NNReal.coe_one, one_pow, mul_one, abs_of_nonneg (ha i).1]
    have hc : (m : ℝ) * (1 + a i) ≤ 2 * (m : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left (ha i).2 (Nat.cast_nonneg (α := ℝ) m)]
    calc
      _ ≤ (2 * (m : ℝ)) * ‖rowGaussianInput U (q (i+1)) (q i)‖ ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by norm_num)
      _ = (m : ℝ) * ‖rowGaussianInput U (q (i+1)) (q i)‖ ^ 2 := by ring
      _ ≤ _ := by
        unfold c rowClockIncrement
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rowGaussianInput_norm_sq_le U hU (hq (Nat.le_succ i))) (by positivity)
  induction n with
  | zero => simp [scheduledTimeBound]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [scheduledTimeBound, Finset.sum_range_succ, NNReal.coe_add]
    have h0 : (2*n) % 2 = 0 := by omega
    have h1 : (2*n+1) % 2 = 1 := by omega
    have hd0 : (2*n) / 2 = n := by omega
    have hd1 : (2*n+1) / 2 = n := by omega
    simp only [splitSchedule, splitGaussian, h0, h1, hd0, hd1, one_ne_zero, ite_true, ite_false]
    change (scheduledTimeBound (splitSchedule a) (splitGaussian R S q) (2*n) : ℝ) + _ + _ ≤ c * _
    refine (add_le_add (add_le_add ih (gen R hR n)) (gen S hS n)).trans_eq ?_
    rw [← rowClockIncrement_add R (q (n+1)) (q n) (q 0),
      ← rowClockIncrement_add S (q (n+1)) (q n) (q 0)]
    ring

private theorem rounded_potential_blend_line {m : ℕ} {fixed : Set Level}
    (M : RetainedMesh fixed) (j : ℕ) (R S : CascadeRow m)
    (hR : AdmissibleRow (M.row R j)) (hS : AdmissibleRow (M.row S j))
    (g : Couplings m) (b : Level) {J : Set ℝ} (hJ : J ⊆ Ioo (0 : ℝ) 1) :
    let E := fun t x => rowPotential (M.row (blendClocks R S t) j) g b (WithLp.ofLp x)
    ∀ (x : ℝ → Field m) (v : ℝ → Field m),
      ContinuousOn x J →
      (∀ t ∈ J, HasDerivAt x (v t) t) →
      ContinuousOn v J →
      ∃ d : ℝ → ℝ, (∀ t ∈ J, HasDerivAt (fun u => E u (x u)) (d t) t) ∧
        ContinuousOn d J ∧ ∀ t ∈ J,
        |d t| ≤ (m : ℝ) * ‖rowGaussianEnergy m‖^2 *
          (rowClockIncrement R b 1 + rowClockIncrement S b 1) + ‖rowGaussianEnergy m‖ * ‖v t‖ := by
  intro E
  obtain ⟨q, n, hq, hstart, hend, hflat⟩ := exists_flat_grid (range (M.round j)) (M.finite j) b
  let a := fun i => Paper.parisiCDF (M.row R j).μ (q (i+1))
  have ha (i : ℕ) : a i ∈ Icc 0 1 := ⟨Paper.parisiCDF_nonneg _ _, Paper.parisiCDF_le_one _ _⟩
  let V := rowEnergy R g 0
  let A := splitGaussian R S q
  let U := finiteStateGaussianScheduledTerminalCascade V (splitSchedule a) A splitUp (2*n)
  have hanti : Antitone (splitSchedule a) := by
    intro i k hik
    exact Paper.parisiCDF_monotone _ (hq (show k / 2 + 1 ≥ i / 2 + 1 by omega))
  let dU := scheduledTimeData V (splitSchedule a) (fun i => (ha _).1) (ha 0).2
    hanti A splitUp (2*n)
  let L := rowGaussianEnergy m
  have hE (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : Field m) : E t x = U t (L x) := by
    have hB := blendClocks_admissible hR hS (Ioo_subset_Icc_self ht)
    change rowPotential (blendClocks (M.row R j) (M.row S j) t) g b (WithLp.ofLp x) = _
    rw [rowPotential_eq_marked_grid_of_flat _ hB g _ q n
      hq hstart hend (hflat _ (rounded_mass_ae_range M R j)),
      markedGridPotential_eq_finiteStateGaussianTerminalCascade]
    have hs := split_cascade_eq R S (fun i => (hR.2.2.2 i).2.1) (fun i => (hS.2.2.2 i).2.1)
      V a (fun i => (ha i).1) q hq n (Ioo_subset_Icc_self ht)
    exact congrFun hs.symm (L x)
  intro x v hx hxd hv
  let p := fun t => (t, L (x t))
  have hp (t : ℝ) (ht : t ∈ J) : p t ∈ finiteStateGaussianTimeDomain (Configuration m) :=
    ⟨hJ ht, mem_univ _⟩
  have hpc : ContinuousOn p J := continuousOn_id.prodMk (L.continuous.comp_continuousOn hx)
  let d := fun t => dU.time t (L (x t)) + fderiv ℝ (U t) (L (x t)) (L (v t))
  refine ⟨d, ?_, (dU.time_cont.comp hpc hp).add
    ((dU.first_cont.comp hpc hp).clm_apply (L.continuous.comp_continuousOn hv)), ?_⟩
  · intro t ht
    have h := (dU.hasFDerivAt_joint t (hJ ht) (L (x t))).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (L.hasFDerivAt.comp_hasDerivAt t (hxd t ht)))
    have he : (fun u => U u (L (x u))) =ᶠ[𝓝 t] fun u => E u (x u) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hJ ht)] with u hu using (hE u hu (x u)).symm
    exact (by
      simpa only [d, p, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, one_mul, Function.comp_def, id_eq] using h :
        HasDerivAt (fun u => U u (L (x u))) (d t) t).congr_of_eventuallyEq he.symm
  · intro t ht
    have ht' := (dU.time_bound t (hJ ht) (L (x t))).trans (bound_split_time R S
      (fun i => (hR.2.2.2 i).2.1) (fun i => (hS.2.2.2 i).2.1) a ha q hq n)
    rw [hend, hstart] at ht'
    have hL := (fderiv ℝ (U t) (L (x t))).le_opNorm (L (v t))
    rw [Real.norm_eq_abs] at hL
    have hb := hL.trans (mul_le_of_le_one_left (norm_nonneg _) (dU.first_bound t (hJ ht) _))
    exact (abs_add_le _ _).trans (add_le_add ht' (hb.trans (L.le_opNorm _)))

private theorem trial_clock_secant (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) :
    0 < fieldSpeed D.β D.ρ ∧ ∀ a b : Level, a ≤ b →
      0 ≤ incidentVariance D * (extendedMean D b - extendedMean D a) := by
  have h := trialVarianceTransportV4 D K tag hd.2.2
  have hform := (trialClockData_of_frozen trialVarianceTransportV4 D K tag hd.2.2).2.2.2
  have geom (hG : VarianceClockGeometry D) :
      0 < fieldSpeed D.β D.ρ ∧ ∀ a b : Level, a ≤ b →
        0 ≤ incidentVariance D * (extendedMean D b - extendedMean D a) := by
    obtain ⟨hdom, _, hs, _, _, _, _, hsec, _⟩ := hG
    refine ⟨mul_pos (sq_pos_of_pos D.positiveBeta) hdom.1, ?_⟩
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hlow := mul_le_mul_of_nonneg_right (hsec a b hlt).1 hs.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne', sub_mul] at hlow
    rw [mul_comm (↑(varianceMap D b) : ℝ), mul_comm (↑(varianceMap D a) : ℝ)] at hlow
    linarith only [hform a, hform b, hlow]
  cases tag with
  | ordinary =>
    change varianceMap D = id at h
    refine ⟨mul_pos (sq_pos_of_pos D.positiveBeta) hd.2.2.2.2.2.1, ?_⟩
    intro a b hab
    have ha := hform a
    have hb := hform b
    rw [h] at ha hb
    simp only [id_eq, scalarSpeed] at ha hb
    have hnon := mul_nonneg (incidentVariance_nonneg D) (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
    linarith only [ha, hb, hnon]
  | hard => exact geom h.1
  | middle => exact geom h.1

private theorem physical_clock_increment_lower (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (t : ℝ)
    (i : Fin ((D.N - 1) + 2)) {a b : Level} (hab : a ≤ b) :
    fieldSpeed D.β D.ρ * ((b : ℝ) - a) ≤
      (compensatingOnlyRow D ζ color t).clock i b - (compensatingOnlyRow D ζ color t).clock i a := by
  have hs := (trial_clock_secant D K tag hd).2 a b hab
  have hmul (z : Level) := mul_nonneg (sub_nonneg.mpr z.property.2) hs
  simp only [compensatingOnlyRow, twoProbeRow]
  split_ifs with hi h₀
  · ring_nf
    exact le_rfl
  · nlinarith only [hmul (sourceAxis ζ color t 0)]
  · nlinarith only [hmul (sourceAxis ζ color t 1)]

private theorem physical_clock_blend (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    blendClocks (compensatingOnlyRow D ζ color 0) (compensatingOnlyRow D ζ color 1) t =
      compensatingOnlyRow D ζ color t := by
  have axis (c : Fin 2) : (sourceAxis ζ color t c : ℝ) =
      (1-t) * (sourceAxis ζ color 0 c : ℝ) + t * (sourceAxis ζ color 1 c : ℝ) := by
    by_cases h : c = color
    · subst c
      simp [sourceAxis, sourceParameter, projIcc_of_mem _ ht]
    · simp only [sourceAxis, Function.update_of_ne h]
      ring
  cases h : twoProbeRow D ζ
  simp only [blendClocks, compensatingOnlyRow, h, CascadeRow.mk.injEq, true_and]
  funext i q
  simp only [twoProbeRow]
  split_ifs
  all_goals try rw [axis]
  all_goals ring

private theorem physical_clock_open_segment (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) :
    ∃ (R S : CascadeRow ((D.N-1)+2)) (ε : ℝ), AdmissibleRow R ∧ AdmissibleRow S ∧ 0 < ε ∧
      ∀ t ∈ Icc (0 : ℝ) 1, compensatingOnlyRow D ζ color t =
        blendClocks R S ((t+ε)/(1+2*ε)) := by
  let R := compensatingOnlyRow D ζ color 0
  let S := compensatingOnlyRow D ζ color 1
  have hR := PartialVarianceDirection.clock.admissible D K tag hd ζ color 0
  have hS := PartialVarianceDirection.clock.admissible D K tag hd ζ color 1
  change AdmissibleRow R at hR
  change AdmissibleRow S at hS
  choose A hA using fun i => (hR.2.2.2 i).2.2
  choose B hB using fun i => (hS.2.2.2 i).2.2
  let C := (∑ i, ((A i + B i : ℝ≥0) : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  let c := fieldSpeed D.β D.ρ
  have hc : 0 < c := (trial_clock_secant D K tag hd).1
  let ε := c / (C+1)
  have hε : 0 < ε := div_pos hc (by positivity)
  have hεc : ε*C ≤ c := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < C + 1)]
    linarith only [hc]
  let U := blendClocks R S (-ε)
  let V := blendClocks R S (1+ε)
  have hlower (t : ℝ) (i : Fin ((D.N-1)+2)) {a b : Level} (hab : a ≤ b) :=
    physical_clock_increment_lower D K tag hd ζ color t i hab
  have inc {a b : Level} (hab : a ≤ b) (i : Fin ((D.N-1)+2)) :
      |(R.clock i b - R.clock i a) - (S.clock i b - S.clock i a)| ≤ C * ((b : ℝ) - a) := by
    have hdab : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr hab
    have ha := (hA i).dist_le_mul b a
    have hb := (hB i).dist_le_mul b a
    simp only [Real.dist_eq, Subtype.dist_eq, abs_of_nonneg hdab] at ha hb
    have hs : ((A i + B i : ℝ≥0) : ℝ) ≤ C :=
      Finset.single_le_sum (f := fun i => ((A i + B i : ℝ≥0) : ℝ))
        (fun k _ => NNReal.coe_nonneg _) (Finset.mem_univ i)
    refine (abs_sub _ _).trans ((add_le_add ha hb).trans ?_)
    rw [← add_mul, ← NNReal.coe_add]
    exact mul_le_mul_of_nonneg_right hs hdab
  have common (t : ℝ) (hm : ∀ i, Monotone ((blendClocks R S t).clock i)) :
      AdmissibleRow (blendClocks R S t) := by
    refine ⟨hR.1, hR.2.1, hR.2.2.1, fun i => ⟨?_, hm i, ?_⟩⟩
    · simp [blendClocks, (hR.2.2.2 i).1, (hS.2.2.2 i).1]
    · exact ⟨_, ((lipschitzWith_smul (β := ℝ) (1-t)).comp (hA i)).add
        ((lipschitzWith_smul (β := ℝ) t).comp (hB i))⟩
  have hu : AdmissibleRow U := common _ fun i a b hab => by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (inc hab i)).1 hε.le
    have hh := mul_le_mul_of_nonneg_right hεc (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
    have hr := hlower 0 i hab
    change c * ((b : ℝ) - a) ≤ R.clock i b - R.clock i a at hr
    dsimp only [blendClocks]
    nlinarith only [h, hh, hr]
  have hv : AdmissibleRow V := common _ fun i a b hab => by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (inc hab i)).2 hε.le
    have hh := mul_le_mul_of_nonneg_right hεc (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
    have hs := hlower 1 i hab
    change c * ((b : ℝ) - a) ≤ S.clock i b - S.clock i a at hs
    dsimp only [blendClocks]
    nlinarith only [h, hh, hs]
  refine ⟨U, V, ε, hu, hv, hε, fun t ht => (physical_clock_blend D ζ color ht).symm.trans ?_⟩
  change blendClocks R S t = blendClocks (blendClocks R S (-ε)) (blendClocks R S (1+ε)) _
  generalize R = P
  cases P
  simp only [blendClocks, CascadeRow.mk.injEq, true_and]
  funext i q
  field_simp [show 1 + 2 * ε ≠ 0 by positivity]
  ring

private def blendPaths (t : ℝ) (p q : C(Level, ℝ)) : C(Level, ℝ) :=
  Real.sqrt (1-t) • p + Real.sqrt t • q

private def blendBrownianTime (t : ℝ) (A B : C(Level, ℝ≥0)) : C(Level, ℝ≥0) where
  toFun q := (1-t).toNNReal * A q + t.toNNReal * B q
  continuous_toFun := (A.continuous.const_mul _).add (B.continuous.const_mul _)

private theorem split_clock_brownian_law (A B : C(Level, ℝ≥0)) (hA : Monotone A) (hB : Monotone B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Paper.canonicalBrownianMeasure.prod Paper.canonicalBrownianMeasure).map
      (fun w => blendPaths t (clockBrownianPath A w.1) (clockBrownianPath B w.2)) =
      Paper.canonicalBrownianMeasure.map (clockBrownianPath (blendBrownianTime t A B)) := by
  classical
  let P := Paper.canonicalBrownianMeasure
  let Q := P.prod P
  let C := blendBrownianTime t A B
  let f := fun (w : Paper.BrownianSample × Paper.BrownianSample) =>
    blendPaths t (clockBrownianPath A w.1) (clockBrownianPath B w.2)
  let g := clockBrownianPath C
  have hf : Measurable f := by
    change Measurable (fun w : Paper.BrownianSample × Paper.BrownianSample =>
      Real.sqrt (1-t) • clockBrownianPath A w.1 + Real.sqrt t • clockBrownianPath B w.2)
    exact (((measurable_clockBrownianPath A).comp measurable_fst).const_smul (Real.sqrt (1-t))).add
      (((measurable_clockBrownianPath B).comp measurable_snd).const_smul (Real.sqrt t))
  have hg : Measurable g := measurable_clockBrownianPath C
  apply continuousRealPathMeasure_ext
  rw [Measure.map_map measurable_continuousRealPath_coe hf, Measure.map_map measurable_continuousRealPath_coe hg]
  have hx : AEMeasurable (fun w => fun q => f w q) Q :=
    (measurable_continuousRealPath_coe.comp hf).aemeasurable
  have hy : AEMeasurable (fun w => fun q => g w q) P :=
    (measurable_continuousRealPath_coe.comp hg).aemeasurable
  refine (isProjectiveLimit_map hx).unique (fun I => ?_)
  have hyy := (isProjectiveLimit_map hy) I
  change (P.map (fun w q => g w q)).map I.restrict = _
  rw [hyy]
  let W := Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal
  let u := Real.sqrt (1-t)
  let v := Real.sqrt t
  let F (H : C(Level, ℝ≥0)) (w : Paper.BrownianSample) := I.restrict (fun q => clockBrownianPath H w q)
  have hF (H : C(Level, ℝ≥0)) : Measurable (F H) :=
    (Finset.measurable_restrict I).comp (measurable_continuousRealPath_coe.comp (measurable_clockBrownianPath H))
  have hGF (H : C(Level, ℝ≥0)) : HasGaussianLaw (F H) P :=
    (W.isGaussianProcess.comp_right H).hasGaussianLaw I
  let L : ((I → ℝ) × (I → ℝ)) →L[ℝ] (I → ℝ) :=
    (u • ContinuousLinearMap.fst ℝ _ _) + (v • ContinuousLinearMap.snd ℝ _ _)
  have hgF : HasGaussianLaw (fun w => I.restrict (fun q => f w q)) Q := by
    have makeLaw (H : C(Level, ℝ≥0)) : HasLaw (F H) (P.map (F H)) P := ⟨(hF H).aemeasurable, rfl⟩
    have := (hGF A).isGaussian_map
    have := (hGF B).isGaussian_map
    have hfst : HasLaw (Prod.fst : Paper.BrownianSample × Paper.BrownianSample → _) P Q :=
      measurePreserving_fst.hasLaw
    have hsnd : HasLaw (Prod.snd : Paper.BrownianSample × Paper.BrownianSample → _) P Q :=
      measurePreserving_snd.hasLaw
    have h1 := ((makeLaw A).comp hfst).hasGaussianLaw
    have h2 := ((makeLaw B).comp hsnd).hasGaussianLaw
    exact ((indepFun_prod (hF A) (hF B)).hasGaussianLaw h1 h2).map L
  have hEq := gaussian_finite_vector_law_eq_of_mean_covariance Q P
    (fun w => WithLp.toLp 2 (I.restrict (fun q => f w q))) (fun w => WithLp.toLp 2 (F C w))
    (hgF.map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap)
    ((hGF C).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap)
  have hAA (a b : ℝ≥0) : cov[(fun w : Paper.BrownianSample × Paper.BrownianSample =>
          Paper.canonicalBrownian a w.1), (fun w => Paper.canonicalBrownian b w.1); Q] = min a b := by
    rw [measurePreserving_fst.hasLaw.covariance_fun_comp
      (Paper.measurable_canonicalBrownian a).aemeasurable (Paper.measurable_canonicalBrownian b).aemeasurable]
    exact W.covariance_eval a b
  have hBB (a b : ℝ≥0) : cov[(fun w : Paper.BrownianSample × Paper.BrownianSample =>
          Paper.canonicalBrownian a w.2), (fun w => Paper.canonicalBrownian b w.2); Q] = min a b := by
    rw [measurePreserving_snd.hasLaw.covariance_fun_comp
      (Paper.measurable_canonicalBrownian a).aemeasurable (Paper.measurable_canonicalBrownian b).aemeasurable]
    exact W.covariance_eval a b
  have hmem (a : ℝ≥0) := (W.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
  have hAB (a b : ℝ≥0) : cov[(fun w : Paper.BrownianSample × Paper.BrownianSample =>
          Paper.canonicalBrownian a w.1), (fun w => Paper.canonicalBrownian b w.2); Q] = 0 :=
    covariance_fst_snd_prod (hmem a) (hmem b)
  have hm (i : I) : (∫ w, (WithLp.toLp 2 (I.restrict (fun q => f w q))) i ∂Q) =
      ∫ w, (WithLp.toLp 2 (F C w)) i ∂P := by
    change (∫ w, u * Paper.canonicalBrownian (A i) w.1 + v * Paper.canonicalBrownian (B i) w.2 ∂Q) =
      ∫ w, Paper.canonicalBrownian (C i) w ∂P
    rw [integral_add ((hmem (A i)).comp_fst P |>.integrable (by norm_num) |>.const_mul u)
      ((hmem (B i)).comp_snd P |>.integrable (by norm_num) |>.const_mul v), integral_const_mul,
      integral_const_mul, integral_fun_fst, integral_fun_snd, W.integral_eval, W.integral_eval, W.integral_eval]
    simp [P]
  have hc (i j : I) : cov[(fun w => (WithLp.toLp 2 (I.restrict (fun q => f w q))) i),
        (fun w => (WithLp.toLp 2 (I.restrict (fun q => f w q))) j); Q] =
      cov[(fun w => (WithLp.toLp 2 (F C w)) i), (fun w => (WithLp.toLp 2 (F C w)) j); P] := by
    let X : Level → _ → ℝ := fun a (w : Paper.BrownianSample × Paper.BrownianSample) =>
      Paper.canonicalBrownian (A a) w.1
    let Y : Level → _ → ℝ := fun a (w : Paper.BrownianSample × Paper.BrownianSample) =>
      Paper.canonicalBrownian (B a) w.2
    have hX (a : Level) := ((hmem (A a)).comp_fst P).const_smul u
    have hY (a : Level) := ((hmem (B a)).comp_snd P).const_smul v
    change cov[u • X i + v • Y i, u • X j + v • Y j; Q] =
      cov[Paper.canonicalBrownian (C i), Paper.canonicalBrownian (C j); P]
    rw [covariance_add_left (hX i) (hY i) ((hX j).add (hY j)),
      covariance_add_right (hX i) (hX j) (hY j), covariance_add_right (hY i) (hX j) (hY j)]
    simp only [covariance_smul_left, covariance_smul_right]
    rw [show cov[Paper.canonicalBrownian (C i), Paper.canonicalBrownian (C j); P] =
      (min (C i) (C j) : ℝ≥0) from W.covariance_eval _ _]
    rw [show cov[X i, Y j; Q] = 0 from hAB _ _,
      show cov[Y i, X j; Q] = 0 by rw [covariance_comm]; exact hAB _ _,
      show cov[X i, X j; Q] = _ from hAA _ _, show cov[Y i, Y j; Q] = _ from hBB _ _]
    have hu : u * u = 1-t := by simpa only [pow_two] using Real.sq_sqrt (sub_nonneg.mpr ht.2)
    have hv : v * v = t := by simpa only [pow_two] using Real.sq_sqrt ht.1
    have hC : Monotone C := fun _ _ hab =>
      add_le_add (mul_le_mul_of_nonneg_left (hA hab) zero_le)
        (mul_le_mul_of_nonneg_left (hB hab) zero_le)
    rcases le_total (i : Level) j with hij | hji
    · rw [min_eq_left (hC hij)]
      simp only [min_eq_left (hA hij), min_eq_left (hB hij), C,
        blendBrownianTime, ContinuousMap.coe_mk,
        NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ ht.1, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
        mul_zero, add_zero, zero_add, ← mul_assoc, hu, hv]
    · rw [min_eq_right (hC hji)]
      simp only [min_eq_right (hA hji), min_eq_right (hB hji), C,
        blendBrownianTime, ContinuousMap.coe_mk,
        NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ ht.1, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
        mul_zero, add_zero, zero_add, ← mul_assoc, hu, hv]
  have he := congrArg (fun μ : Measure (EuclideanSpace ℝ I) => μ.map (WithLp.ofLp (p := 2))) (hEq hm hc)
  have hfm : Measurable (fun w => WithLp.toLp 2 (I.restrict (fun q => f w q))) :=
    (WithLp.measurable_toLp 2 _).comp
      ((Finset.measurable_restrict I).comp (measurable_continuousRealPath_coe.comp hf))
  have hgm : Measurable (fun w => WithLp.toLp 2 (F C w)) :=
    (WithLp.measurable_toLp 2 _).comp (hF C)
  rw [Measure.map_map (WithLp.measurable_ofLp 2 _) hfm, Measure.map_map (WithLp.measurable_ofLp 2 _) hgm] at he
  exact he.symm

open FiniteTerminalGenealogy

private abbrev PathInput (m : ℕ) := Fin m → C(Level, ℝ)

private abbrev PairInput (m : ℕ) := Fin m → Paper.BrownianSample × Paper.BrownianSample

private def pairInputLaw (m : ℕ) : Measure (PairInput m) :=
  Measure.pi fun _ => Paper.canonicalBrownianMeasure.prod Paper.canonicalBrownianMeasure

private def rowTime {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a : Level) (i : Fin m) :
    C(Level, ℝ≥0) where
  toFun b := (R.clock i b - R.clock i a).toNNReal
  continuous_toFun := continuous_real_toNNReal.comp
    ((hR.2.2.2 i).2.2.choose_spec.continuous.sub continuous_const)

private theorem rowTime_mono {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a : Level) (i : Fin m) :
    Monotone (rowTime R hR a i) := fun _ _ hab =>
  Real.toNNReal_mono (sub_le_sub_right ((hR.2.2.2 i).2.1 hab) _)

private def rowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a : Level)
    (w : VectorBrownianSample m) : PathInput m :=
  fun i => clockBrownianPath (rowTime R hR a i) (w i)

private def pairedPath {m : ℕ} (R S : CascadeRow m) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    (t : ℝ) (a : Level) (w : PairInput m) : PathInput m :=
  fun i => blendPaths t (clockBrownianPath (rowTime R hR a i) (w i).1)
    (clockBrownianPath (rowTime S hS a i) (w i).2)

private theorem measurable_rowPath {m : ℕ} {R : CascadeRow m} (hR : AdmissibleRow R) (a : Level) :
    Measurable (rowPath R hR a) :=
  Measurable.of_eval fun i => (measurable_clockBrownianPath _).comp (measurable_pi_apply i)

private theorem measurable_pairedPath {m : ℕ} {R S : CascadeRow m} (hR : AdmissibleRow R)
    (hS : AdmissibleRow S) (t : ℝ) (a : Level) : Measurable (pairedPath R S hR hS t a) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun w : PairInput m => Real.sqrt (1-t) •
    clockBrownianPath (rowTime R hR a i) (w i).1 + Real.sqrt t •
    clockBrownianPath (rowTime S hS a i) (w i).2)
  exact ((((measurable_clockBrownianPath _).comp
    (measurable_fst.comp (measurable_pi_apply i))).const_smul (Real.sqrt (1-t)))).add
      (((measurable_clockBrownianPath _).comp
        (measurable_snd.comp (measurable_pi_apply i))).const_smul (Real.sqrt t))

private theorem pairedPath_law {m : ℕ} {R S : CascadeRow m} (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : Level) :
    (pairInputLaw m).map (pairedPath R S hR hS t a) =
      (vectorBrownianMeasure m).map (rowPath (blendClocks R S t) (blendClocks_admissible hR hS ht) a) := by
  let f := fun i (w : Paper.BrownianSample × Paper.BrownianSample) =>
    blendPaths t (clockBrownianPath (rowTime R hR a i) w.1) (clockBrownianPath (rowTime S hS a i) w.2)
  have hf (i : Fin m) : Measurable (f i) :=
    ((((measurable_clockBrownianPath (rowTime R hR a i)).comp measurable_fst).const_smul
      (Real.sqrt (1-t))).add (((measurable_clockBrownianPath (rowTime S hS a i)).comp measurable_snd).const_smul
      (Real.sqrt t)))
  change (Measure.pi _).map (fun w i => f i (w i)) = (Measure.pi _).map
    (fun w i => clockBrownianPath (rowTime (blendClocks R S t) (blendClocks_admissible hR hS ht) a i) (w i))
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable),
    Measure.pi_map_pi (fun _ => (measurable_clockBrownianPath _).aemeasurable)]
  congr 1
  funext i
  dsimp only [f]
  rw [split_clock_brownian_law _ _ (rowTime_mono R hR a i) (rowTime_mono S hS a i) ht]
  apply congrArg (fun A : C(Level, ℝ≥0) => Paper.canonicalBrownianMeasure.map (clockBrownianPath A))
  ext q
  change ((1-t).toNNReal : ℝ) * ((R.clock i q-R.clock i a).toNNReal : ℝ) +
    (t.toNNReal : ℝ) * ((S.clock i q-S.clock i a).toNNReal : ℝ) =
    (( (blendClocks R S t).clock i q - (blendClocks R S t).clock i a).toNNReal : ℝ)
  have hC := blendClocks_admissible hR hS ht
  rcases le_total a q with haq | hqa
  · rw [Real.coe_toNNReal _ (sub_nonneg.mpr ((hC.2.2.2 i).2.1 haq))]
    simp only [Real.coe_toNNReal _ ht.1, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
      Real.coe_toNNReal _ (sub_nonneg.mpr ((hR.2.2.2 i).2.1 haq)),
      Real.coe_toNNReal _ (sub_nonneg.mpr ((hS.2.2.2 i).2.1 haq)),
      blendClocks]
    ring
  · simp only [Real.toNNReal_of_nonpos (sub_nonpos.mpr ((hR.2.2.2 i).2.1 hqa)),
      Real.toNNReal_of_nonpos (sub_nonpos.mpr ((hS.2.2.2 i).2.1 hqa)),
      Real.toNNReal_of_nonpos (sub_nonpos.mpr ((hC.2.2.2 i).2.1 hqa)), NNReal.coe_zero, mul_zero, add_zero]

private def mapTreeInputs {E E' S : Type} (f : ℕ → E → E') {n : ℕ} (T : FiniteTerminalGenealogy n) :
    Records E S T → Records E' S T :=
  match T with
  | .leaf => id
  | .fork T U => Prod.map (mapTreeInputs f T) (mapTreeInputs f U)
  | @advance d U => Prod.map (f d) (mapTreeInputs f U)

private def treeInputMeasure {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    (ν : ℕ → Measure E) (μS : Measure S) {n : ℕ} (T : FiniteTerminalGenealogy n) :
    Measure (Records E S T) :=
  match T with
  | .leaf => μS
  | .fork T U => (treeInputMeasure ν μS T).prod (treeInputMeasure ν μS U)
  | @advance d U => (ν d).prod (treeInputMeasure ν μS U)

private theorem finite_treeInputMeasure {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    (ν : ℕ → Measure E) [∀ d, IsFiniteMeasure (ν d)] (μS : Measure S) [IsFiniteMeasure μS]
    {n : ℕ} (T : FiniteTerminalGenealogy n) : IsFiniteMeasure (treeInputMeasure ν μS T) := by
  induction T with
  | leaf => exact ‹IsFiniteMeasure μS›
  | fork T U ihT ihU =>
    change IsFiniteMeasure ((treeInputMeasure ν μS T).prod (treeInputMeasure ν μS U))
    infer_instance
  | @advance d U ih =>
    change IsFiniteMeasure ((ν d).prod (treeInputMeasure ν μS U))
    infer_instance

private theorem measurable_mapTreeInputs {E E' S : Type}
    [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace S]
    (f : ℕ → E → E') (hf : ∀ d, Measurable (f d)) {n : ℕ} (T : FiniteTerminalGenealogy n) :
    Measurable (mapTreeInputs (S := S) f T) := by
  induction T with
  | leaf => exact measurable_id
  | fork T U ihT ihU => exact ihT.prodMap ihU
  | @advance d U ih => exact (hf d).prodMap ih

private theorem map_treeInputMeasure {E E' S : Type} [MeasurableSpace E] [MeasurableSpace E']
    [MeasurableSpace S] (f : ℕ → E → E') (hf : ∀ d, Measurable (f d))
    (ν : ℕ → Measure E) [∀ d, IsFiniteMeasure (ν d)] (μS : Measure S) [IsFiniteMeasure μS]
    {n : ℕ} (T : FiniteTerminalGenealogy n) :
    (treeInputMeasure ν μS T).map (mapTreeInputs f T) =
      treeInputMeasure (fun d => (ν d).map (f d)) μS T := by
  induction T with
  | leaf => exact Measure.map_id
  | fork T U ihT ihU =>
    have := finite_treeInputMeasure ν μS T
    have := finite_treeInputMeasure ν μS U
    simp only [treeInputMeasure, mapTreeInputs]
    rw [← Measure.map_prod_map _ _ (measurable_mapTreeInputs f hf T) (measurable_mapTreeInputs f hf U), ihT, ihU]
  | @advance d U ih =>
    have := finite_treeInputMeasure ν μS U
    simp only [treeInputMeasure, mapTreeInputs]
    rw [← Measure.map_prod_map _ _ (hf d) (measurable_mapTreeInputs f hf U), ih]

private theorem treeInputMeasure_original {m n : ℕ} (T : FiniteTerminalGenealogy n) :
    treeInputMeasure (fun _ => vectorBrownianMeasure m)
      (Measure.count : Measure (Configuration m)) T = referenceContinuation m T := by
  induction T <;> simp_all only [treeInputMeasure, referenceContinuation]

private theorem spinAt_mapTreeInputs {E E' S : Type} (f : ℕ → E → E') {n : ℕ}
    (T : FiniteTerminalGenealogy n) (i : SpinAddress T) (w : Records E S T) :
    spinAt i (mapTreeInputs f T w) = spinAt i w := by
  induction T with
  | leaf => rfl
  | fork T U ihT ihU =>
    cases i with
    | inl i => exact ihT i w.1
    | inr i => exact ihU i w.2
  | advance U ih => exact ih i w.2

private theorem measurable_spinAt_input {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    {n : ℕ} (T : FiniteTerminalGenealogy n) (i : SpinAddress T) :
    Measurable (spinAt (E := E) (S := S) i) := by
  induction T with
  | leaf => exact measurable_id
  | fork T U ihT ihU =>
    cases i with
    | inl i => exact (ihT i).comp measurable_fst
    | inr i => exact (ihU i).comp measurable_snd
  | advance U ih => exact (ih i).comp measurable_snd

private def pathField {m : ℕ} (x : Field m) (w : PathInput m) (q : Level) : Field m :=
  x + WithLp.toLp 2 (fun i => w i q)

private theorem measurable_pathField {m : ℕ} {A : Type} [MeasurableSpace A]
    {x : A → Field m} {w : A → PathInput m} {q : A → Level}
    (hx : Measurable x) (hw : Measurable w) (hq : Measurable q) :
    Measurable (fun z => pathField (x z) (w z) (q z)) := by
  refine hx.add ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_))
  exact (show Continuous (fun p : C(Level, ℝ) × Level => p.1 p.2) from continuous_eval).measurable.comp
    (((measurable_pi_apply i).comp hw).prodMk hq)

private def pathEdgeLog {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Field m) (w : PathInput m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (WithLp.ofLp (pathField x w b)) -
    Paper.parisiCDF R.μ a * rowPotential R g a (WithLp.ofLp x) -
    ∫ q in Ioo a b, rowPotential R g q (WithLp.ofLp (pathField x w q))
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

private def pathTreeLog {m n : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy n) (x : Field m) : Records (PathInput m) (Configuration m) T → ℝ :=
  match T with
  | .leaf => fun σ => rowEnergy R g (WithLp.ofLp x) σ - rowPotential R g 1 (WithLp.ofLp x)
  | .fork T U => fun w => pathTreeLog R g q T x w.1 + pathTreeLog R g q U x w.2
  | @advance d U => fun w => pathEdgeLog R g (q (d+1)) (q d) x w.1 +
    pathTreeLog R g q U (pathField x w.1 (q d)) w.2

private theorem rowPotential_terminal_eq {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (x : Fin m → ℝ) :
    rowPotential R g 1 x = Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) :=
  rowPotential_eq_marked_grid_of_flat R hR g 1 (fun _ => 1) 0 (fun _ _ _ => le_rfl) rfl rfl
    (fun _ h => (Nat.not_lt_zero _ h).elim) x

private theorem exp_pathTreeLog_eq {m n : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (T : FiniteTerminalGenealogy n)
    (x : Field m) (w : Records (VectorBrownianSample m) (Configuration m) T) :
    Real.exp (pathTreeLog R g q T x
      (mapTreeInputs (fun d => rowPath R hR (q (d+1))) T w)) =
      rowTreeWeight R g q T (WithLp.ofLp x) w := by
  induction T generalizing x with
  | leaf =>
    simp only [pathTreeLog, rowTreeWeight, mapTreeInputs, id_eq, rowPotential_terminal_eq R hR,
      Real.exp_sub, Real.exp_log (rowPartition_pos R g _), rowGibbsWeight]
  | fork T U ihT ihU => simp only [pathTreeLog, mapTreeInputs, Prod.map_fst, Prod.map_snd,
      rowTreeWeight, Real.exp_add, ihT, ihU]
  | @advance d U ih =>
    have he (p : Level) : WithLp.ofLp (pathField x (rowPath R hR (q (d+1)) w.1) p) =
        edgeField R (q (d+1)) (WithLp.ofLp x) w.1 p := rfl
    simp only [pathTreeLog, mapTreeInputs, Prod.map_fst, Prod.map_snd, Real.exp_add, rowTreeWeight,
      ih, pathEdgeLog, he, edgeLogWeight]

set_option maxHeartbeats 1400000 in
private theorem measurable_pathTreeLog {m n : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy n) {A : Type} [MeasurableSpace A]
    {g : A → Couplings m} {x : A → Field m} {w : A → Records (PathInput m) (Configuration m) T}
    (hg : Measurable g) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => pathTreeLog R (g z) q T (x z) (w z)) := by
  have hP := SKUpper.Marked.measurable_rowPotential R (fun i => (hR.2.2.2 i).2.1.measurable)
  have hp {A : Type} [MeasurableSpace A] {g : A → Couplings m} {x : A → Field m} {q : A → Level}
      (hg : Measurable g) (hx : Measurable x) (hq : Measurable q) :
      Measurable (fun z => rowPotential R (g z) (q z) (WithLp.ofLp (x z))) :=
    hP.comp (hg.prodMk (hq.prodMk ((WithLp.measurable_ofLp 2 _).comp hx)))
  induction T generalizing x with
  | leaf =>
    have hm : Measurable (fun z => rowEnergy R (g z) (WithLp.ofLp (x z)) (w z)) := by
      unfold rowEnergy
      have hs (i : Fin m) : Measurable (fun z => Paper.spinSign (w z i)) :=
        (show Measurable (Paper.spinSign : Bool → ℝ) from Measurable.of_discrete).comp
          ((measurable_pi_apply i).comp hw)
      have hf (i : Fin m) : Measurable (fun z => WithLp.ofLp (x z) i) :=
        (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hx)
      exact (Finset.measurable_sum _ (fun i _ => (hf i).mul (hs i))).add
        (Finset.measurable_sum _ (fun e _ => ((((measurable_pi_apply e).comp hg).const_mul
          _).add_const _).mul (hs e.val.1) |>.mul (hs e.val.2)))
    exact hm.sub (hp hg hx measurable_const)
  | fork T U ihT ihU => exact (ihT hx (measurable_fst.comp hw)).add (ihU hx (measurable_snd.comp hw))
  | @advance d U ih =>
    have hw₁ := measurable_fst.comp hw
    have hp₁ := measurable_pathField hx hw₁ (measurable_const (a := q d))
    have hs := ih hp₁ (measurable_snd.comp hw)
    change Measurable (fun z => pathEdgeLog R (g z) (q (d+1)) (q d) (x z) (w z).1 + _)
    refine Measurable.add ?_ hs
    by_cases h : q (d+1) = q d
    · simpa only [pathEdgeLog, ite_eq_left h] using (measurable_const : Measurable (fun _ : A => (0 : ℝ)))
    simp only [pathEdgeLog, ite_eq_right h]
    have hf := hp (hg.comp measurable_fst)
      (measurable_pathField (hx.comp measurable_fst) (hw₁.comp measurable_fst) measurable_snd) measurable_snd
    exact (((hp hg hp₁ measurable_const).const_mul _).sub ((hp hg hx measurable_const).const_mul _)).sub
      (hf.stronglyMeasurable.integral_prod_right' (ν := (QuantitativeFollowup.parisiFreeMeasure
        R.μ R.s).restrict (Ioo (q (d+1)) (q d)))).measurable

private abbrev PairRecord (m : ℕ) {n : ℕ} (T : FiniteTerminalGenealogy n) :=
  Couplings m × Records (PairInput m) (Configuration m) T

private def pairReference {m n : ℕ} (T : FiniteTerminalGenealogy n) : Measure (PairRecord m T) :=
  (couplingLaw m).prod (treeInputMeasure (fun _ => pairInputLaw m) Measure.count T)

set_option maxHeartbeats 1400000 in
private theorem paired_test_integral (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (R S : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let B := blendClocks R S t
    let W := fun z : Couplings ((D.N-1)+2) × Records (PairInput ((D.N-1)+2)) (SourceSpin D) G.tree =>
      B.s * rowPotential B z.1 0 0 + pathTreeLog B z.1 G.level G.tree 0
        (mapTreeInputs (fun d => pairedPath R S hR hS t (G.level (d+1))) G.tree z.2)
    rootNormalizer B * rowTestValue D B G P =
      ∫ z, Real.exp (W z) * P (fun i => spinAt (G.labels i) z.2) ∂pairReference G.tree := by
  intro B W
  classical
  let m := (D.N-1)+2
  have hB : AdmissibleRow B := blendClocks_admissible hR hS ht
  let f := fun d => rowPath B hB (G.level (d+1))
  let e := fun d => pairedPath R S hR hS t (G.level (d+1))
  have hf d := measurable_rowPath hB (G.level (d+1))
  have he d := measurable_pairedPath hR hS t (G.level (d+1))
  let L := fun z : Couplings m × Records (PathInput m) (Configuration m) G.tree =>
    Real.exp (B.s * rowPotential B z.1 0 0 + pathTreeLog B z.1 G.level G.tree 0 z.2) *
      P (fun i => spinAt (G.labels i) z.2)
  have hL : Measurable L := by
    have hP : Measurable P := Measurable.of_discrete
    have hp : Measurable (fun z : Couplings m × Records (PathInput m) (Configuration m) G.tree =>
        rowPotential B z.1 0 0) :=
      (SKUpper.Marked.measurable_rowPotential B (fun i => (hB.2.2.2 i).2.1.measurable)).comp
      (measurable_fst.prodMk (measurable_const (a := (0 : Level × (Fin m → ℝ)))))
    exact (((hp.const_mul _).add (measurable_pathTreeLog B hB G.level G.tree
      measurable_fst measurable_const measurable_snd)).exp).mul (hP.comp (Measurable.of_eval fun i =>
        (measurable_spinAt_input (E := PathInput m) (S := Configuration m) G.tree (G.labels i)).comp measurable_snd))
  let ν := (couplingLaw m).prod (referenceContinuation m G.tree)
  have : IsProbabilityMeasure (pairInputLaw m) := by unfold pairInputLaw; infer_instance
  have : IsFiniteMeasure (treeInputMeasure (fun _ => pairInputLaw m)
      (Measure.count : Measure (Configuration m)) G.tree) := finite_treeInputMeasure _ _ _
  have : IsFiniteMeasure (referenceContinuation m G.tree) := by
    rw [← treeInputMeasure_original]
    exact finite_treeInputMeasure _ _ _
  have hm : (pairReference (m := m) G.tree).map (Prod.map id (mapTreeInputs e G.tree)) =
      ν.map (Prod.map id (mapTreeInputs f G.tree)) := by
    unfold pairReference ν
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_mapTreeInputs e he _),
      ← Measure.map_prod_map _ _ measurable_id (measurable_mapTreeInputs f hf _),
      ← treeInputMeasure_original, map_treeInputMeasure e he, map_treeInputMeasure f hf]
    have heq : (fun d => (pairInputLaw m).map (e d)) =
        fun d => (vectorBrownianMeasure m).map (f d) := funext fun d =>
      pairedPath_law hR hS ht (G.level (d+1))
    rw [heq]
  have hmap := congrArg (fun μ => ∫ z, L z ∂μ) hm
  rw [integral_map (measurable_id.prodMap (measurable_mapTreeInputs e he _)).aemeasurable
      hL.aestronglyMeasurable, integral_map (measurable_id.prodMap (measurable_mapTreeInputs f hf _)).aemeasurable
      hL.aestronglyMeasurable] at hmap
  simp only [L, Prod.map_fst, Prod.map_snd, id_eq, spinAt_mapTreeInputs, Real.exp_add,
    f, exp_pathTreeLog_eq, WithLp.ofLp_zero] at hmap
  have hd : Measurable (fun w : Couplings m × Records (VectorBrownianSample m) (Configuration m) G.tree =>
      ENNReal.ofReal (oldWeight B w.1 * rowTreeWeight B w.1 G.level G.tree 0 w.2)) :=
    ((measurable_oldWeight B hB |>.comp measurable_fst).mul
      (measurable_rowTreeWeight B hB G.level G.tree measurable_fst measurable_const measurable_snd)).ennreal_ofReal
  unfold rowTestValue
  rw [rawLaw_eq_density B hB, integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  have hZ : rootNormalizer B ≠ 0 := (normalizedRowLawsV3.1 _ B hB).2.2.2.2.2.2.1.ne'
  calc
    _ = ∫ z, (Real.exp (B.s * rowPotential B z.1 0 0) * rowTreeWeight B z.1 G.level G.tree 0 z.2) *
        P (fun i => spinAt (G.labels i) z.2) ∂ν := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp only [smul_eq_mul, oldWeight]
      rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Real.exp_pos _).le
        (normalizedRowLawsV3.1 _ B hB).2.2.2.2.2.2.1.le) (rowTreeWeight_nonneg B _ _ _ _ _))]
      field_simp [hZ]
    _ = _ := by
      rw [← hmap]
      simp only [W, Real.exp_add, e]
      rfl

private structure CurveBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (f : ℝ → E) (C : ℝ) : Prop where
  value : ∀ t ∈ J, ‖f t‖ ≤ C
  diff : ∀ t ∈ J, HasDerivAt f (deriv f t) t
  cont : ContinuousOn (deriv f) J
  slope : ∀ t ∈ J, ‖deriv f t‖ ≤ C

private theorem curveBound_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f d : ℝ → E} {C : ℝ}
    (hvalue : ∀ t ∈ J, ‖f t‖ ≤ C) (hd : ∀ t ∈ J, HasDerivAt f (d t) t)
    (hc : ContinuousOn d J) (hb : ∀ t ∈ J, ‖d t‖ ≤ C) : CurveBound J f C := by
  have h (t : ℝ) (ht : t ∈ J) := (hd t ht).deriv
  exact ⟨hvalue, fun t ht => h t ht ▸ hd t ht, hc.congr h, fun t ht => h t ht ▸ hb t ht⟩

private theorem CurveBound.mono_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f : ℝ → E} {C D : ℝ} (h : CurveBound J f C) (hCD : C ≤ D) : CurveBound J f D :=
  ⟨fun t ht => (h.value t ht).trans hCD, h.diff, h.cont, fun t ht => (h.slope t ht).trans hCD⟩

private theorem CurveBound.continuousOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f : ℝ → E} {C : ℝ} (h : CurveBound J f C) : ContinuousOn f J :=
  fun t ht => (h.diff t ht).continuousAt.continuousWithinAt

private theorem curveBound_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (e : E) : CurveBound J (fun _ => e) ‖e‖ :=
  curveBound_of (fun _ _ => le_rfl) (fun _ _ => hasDerivAt_const _ e) continuousOn_const
    (fun _ _ => by simp)

private theorem CurveBound.add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f g : ℝ → E} {C D : ℝ} (hf : CurveBound J f C) (hg : CurveBound J g D) :
    CurveBound J (fun t => f t + g t) (C+D) :=
  curveBound_of (fun t ht => (norm_add_le _ _).trans (add_le_add (hf.value t ht) (hg.value t ht)))
    (fun t ht => (hf.diff t ht).add (hg.diff t ht)) (hf.cont.add hg.cont)
    (fun t ht => (norm_add_le _ _).trans (add_le_add (hf.slope t ht) (hg.slope t ht)))

private theorem CurveBound.neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f : ℝ → E} {C : ℝ} (hf : CurveBound J f C) : CurveBound J (fun t => -f t) C :=
  curveBound_of (by simpa only [norm_neg] using hf.value) (fun t ht => (hf.diff t ht).neg) hf.cont.neg
    (by simpa only [norm_neg] using hf.slope)

private theorem CurveBound.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f g : ℝ → E} {C D : ℝ} (hf : CurveBound J f C) (hg : CurveBound J g D) :
    CurveBound J (fun t => f t - g t) (C+D) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem CurveBound.clm {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {J : Set ℝ} {f : ℝ → E} {C : ℝ}
    (hf : CurveBound J f C) (L : E →L[ℝ] E') : CurveBound J (fun t => L (f t)) (‖L‖ * C) :=
  curveBound_of
    (fun t ht => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.value t ht) (norm_nonneg _)))
    (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hf.diff t ht))
    (L.continuous.comp_continuousOn hf.cont)
    (fun t ht => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.slope t ht) (norm_nonneg _)))

private theorem CurveBound.const_mul {J : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : CurveBound J f C)
    (c : ℝ) : CurveBound J (fun t => c * f t) (|c| * C) :=
  curveBound_of
    (fun t ht => by rw [norm_mul, Real.norm_eq_abs c]; exact mul_le_mul_of_nonneg_left (hf.value t ht) (abs_nonneg _))
    (fun t ht => (hf.diff t ht).const_mul c) (hf.cont.const_mul c)
    (fun t ht => by rw [norm_mul, Real.norm_eq_abs c]; exact mul_le_mul_of_nonneg_left (hf.slope t ht) (abs_nonneg _))

private theorem CurveBound.exp {J : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hf : CurveBound J f C)
    (hC : 0 ≤ C) : CurveBound J (fun t => Real.exp (f t)) (Real.exp (2*C)) := by
  have h (t : ℝ) (ht : t ∈ J) : Real.exp (f t) ≤ Real.exp C :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hf.value t ht))
  apply curveBound_of (d := fun t => Real.exp (f t) * deriv f t)
    (fun t ht => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact (h t ht).trans (Real.exp_le_exp.mpr (by linarith)))
    (fun t ht => (hf.diff t ht).exp) ((Real.continuous_exp.comp_continuousOn hf.continuousOn).mul hf.cont)
  intro t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, two_mul, Real.exp_add]
  exact mul_le_mul (h t ht) ((hf.slope t ht).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp C))) (norm_nonneg _) (Real.exp_pos _).le

private theorem measurable_curve_deriv {A : Type} [MeasurableSpace A] {J : Set ℝ} (hJ : IsOpen J)
    (F : ℝ → A → ℝ) (hm : ∀ t ∈ J, Measurable (F t))
    (t : ℝ) (ht : t ∈ J) (hd : ∀ z, HasDerivAt (fun u => F u z) (deriv (fun u => F u z) t) t) :
    Measurable (fun z => deriv (fun u => F u z) t) := by
  classical
  let U := fun u z => if u ∈ J then F u z else 0
  have hU (u : ℝ) : Measurable (U u) := by
    by_cases hu : u ∈ J
    · simpa only [U, ite_eq_left hu] using hm u hu
    · simp only [U, ite_eq_right hu, measurable_const]
  apply measurable_of_tendsto_metrizable' (𝓝[≠] t) (f := fun u z => slope (fun v => U v z) t u)
  · intro u
    simp only [slope_def_field]
    exact ((hU u).sub (hU t)).div_const _
  · apply tendsto_pi_nhds.mpr
    intro z
    exact hasDerivAt_iff_tendsto_slope.mp ((hd z).congr_of_eventuallyEq (by
      filter_upwards [hJ.mem_nhds ht] with u hu using (ite_eq_left hu : U u z = F u z)))

private theorem curveBound_integral {A : Type} [MeasurableSpace A] {μ : Measure A}
    {J : Set ℝ} (hJ : IsOpen J) (F : ℝ → A → ℝ) (B : A → ℝ)
    (hm : ∀ t ∈ J, Measurable (F t)) (hB : Integrable B μ)
    (hF : ∀ a, CurveBound J (fun t => F t a) (B a)) :
    CurveBound J (fun t => ∫ a, F t a ∂μ) (∫ a, B a ∂μ) := by
  let F' := fun t a => deriv (fun u => F u a) t
  have hm' t ht := measurable_curve_deriv hJ F hm t ht (fun a => (hF a).diff t ht)
  have hc := continuousOn_of_dominated (fun t ht => (hm' t ht).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun a => (hF a).slope t ht) hB (Eventually.of_forall fun a => (hF a).cont)
  refine curveBound_of (d := fun t => ∫ a, F' t a ∂μ) ?_ ?_ hc ?_
  · intro t ht
    exact norm_integral_le_of_norm_le hB (.of_forall fun a => (hF a).value t ht)
  · intro t ht
    have hint := hB.mono' (hm t ht).aestronglyMeasurable (.of_forall fun a => (hF a).value t ht)
    have hme : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) μ := by
      filter_upwards [hJ.mem_nhds ht] with u hu using (hm u hu).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hJ.mem_nhds ht)
      hme hint (hm' t ht).aestronglyMeasurable
      (.of_forall fun a => (hF a).slope) hB (.of_forall fun a => (hF a).diff)).2
  · intro t ht
    exact norm_integral_le_of_norm_le hB (.of_forall fun a => (hF a).slope t ht)

private theorem CurveBound.smul_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (h : CurveBound J f C) (a : E) :
    CurveBound J (fun t => f t • a) (C * ‖a‖) :=
  curveBound_of (fun t ht => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (h.value t ht) (norm_nonneg _))
    (fun t ht => (h.diff t ht).smul_const a) (h.cont.smul continuousOn_const)
    (fun t ht => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (h.slope t ht) (norm_nonneg _))

private theorem sqrt_curve_bounds {δ : ℝ} (hδ : 0 < δ) :
    let J := Ioo δ (1-δ)
    let C := 1 + 1/(2*Real.sqrt δ)
    CurveBound J Real.sqrt C ∧ CurveBound J (fun t => Real.sqrt (1-t)) C := by
  intro J C
  have h' (t : ℝ) (ht : t ∈ J) : 0 < t ∧ 0 < 1-t :=
    ⟨hδ.trans ht.1, sub_pos.mpr (ht.2.trans (sub_lt_self _ hδ))⟩
  have hval {t : ℝ} (ht : t ≤ 1) : ‖Real.sqrt t‖ ≤ C := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ((Real.sqrt_le_sqrt ht).trans_eq Real.sqrt_one).trans (le_add_of_nonneg_right (by positivity))
  have hsl {t : ℝ} (ht : δ ≤ t) : ‖1/(2*Real.sqrt t)‖ ≤ C := by
    have hp : 0 < Real.sqrt t := Real.sqrt_pos.mpr (hδ.trans_le ht)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hc₁ : ContinuousOn (fun t => 1/(2*Real.sqrt t)) J :=
    continuousOn_const.div (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
      (fun t ht => by positivity [(h' t ht).1])
  have hc₂ : ContinuousOn (fun t => 1/(2*Real.sqrt (1-t))) J :=
    continuousOn_const.div (continuousOn_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn)
      (fun t ht => by positivity [(h' t ht).2])
  refine ⟨curveBound_of (fun t ht => hval (by linarith [ht.2])) ?_ hc₁ (fun t ht => hsl ht.1.le),
    curveBound_of (d := fun t => -(1/(2*Real.sqrt (1-t)))) (fun t ht => hval (by linarith [(h' t ht).1]))
      ?_ hc₂.neg (fun t ht => by rw [norm_neg]; exact hsl (by linarith [ht.2]))⟩
  · exact fun t ht => Real.hasDerivAt_sqrt (h' t ht).1.ne'
  · intro t ht
    simpa only [id_eq, zero_sub, mul_neg_one, Function.comp_def] using (Real.hasDerivAt_sqrt (h' t ht).2.ne').comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))

private def pairNoiseSize {m : ℕ} (H : ℝ≥0) (z : PairInput m) : ℝ :=
  ∑ i, (rowPathSize H (z i).1 + rowPathSize H (z i).2)

private theorem pairNoise_nonneg {m : ℕ} (H : ℝ≥0) (z : PairInput m) : 0 ≤ pairNoiseSize H z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem pairField_curveBound {m : ℕ} (R S : CascadeRow m) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    {δ : ℝ} (hδ : 0 < δ) {H : ℝ≥0} (hH : 0 < H)
    (hU : ∀ i, (R.clock i 1).toNNReal ≤ H) (hV : ∀ i, (S.clock i 1).toNNReal ≤ H) :
    ∃ K ≥ (0 : ℝ), ∀ (a p : Level) (w : PairInput m),
      CurveBound (Ioo δ (1-δ)) (fun t => pathField 0 (pairedPath R S hR hS t a w) p)
        (K * pairNoiseSize H w) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  let C := 1 + 1/(2*Real.sqrt δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨2*C*‖L‖, by positivity, fun a p w => ?_⟩
  let A := fun i => Paper.canonicalBrownian (rowTime R hR a i p) (w i).1
  let B := fun i => Paper.canonicalBrownian (rowTime S hS a i p) (w i).2
  have htime (U : CascadeRow m) (h : AdmissibleRow U) (hh : ∀ i, (U.clock i 1).toNNReal ≤ H) (i : Fin m) :
      rowTime U h a i p ≤ H := by
    have ha : 0 ≤ U.clock i a := (h.2.2.2 i).1 ▸ (h.2.2.2 i).2.1 a.property.1
    exact (Real.toNNReal_mono ((sub_le_self _ ha).trans ((h.2.2.2 i).2.1 p.property.2))).trans (hh i)
  have ha : ‖A‖ ≤ pairNoiseSize H w := by
    rw [pi_norm_le_iff_of_nonneg (pairNoise_nonneg H w)]
    intro i
    exact (canonicalBrownian_le_pathSize H hH (htime R hR hU i) (w i).1).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (Finset.single_le_sum
        (f := fun i => rowPathSize H (w i).1 + rowPathSize H (w i).2)
        (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)))
  have hb : ‖B‖ ≤ pairNoiseSize H w := by
    rw [pi_norm_le_iff_of_nonneg (pairNoise_nonneg H w)]
    intro i
    exact (canonicalBrownian_le_pathSize H hH (htime S hS hV i) (w i).2).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (Finset.single_le_sum
        (f := fun i => rowPathSize H (w i).1 + rowPathSize H (w i).2)
        (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)))
  have h := ((sqrt_curve_bounds hδ).2.smul_const A).add ((sqrt_curve_bounds hδ).1.smul_const B)
  have h' := h.clm L
  have he : (fun t => pathField 0 (pairedPath R S hR hS t a w) p) =
      fun t => L (Real.sqrt (1-t) • A + Real.sqrt t • B) := by
    funext t
    simp only [pathField, zero_add]
    rfl
  rw [he]
  apply h'.mono_bound
  calc
    _ ≤ ‖L‖ * (C * pairNoiseSize H w + C * pairNoiseSize H w) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha hC)
        (mul_le_mul_of_nonneg_left hb hC)) (norm_nonneg _)
    _ = _ := by ring

private def treePairSize {m n : ℕ} (H : ℝ≥0) (T : FiniteTerminalGenealogy n) :
    Records (PairInput m) (Configuration m) T → ℝ :=
  match T with
  | .leaf => fun _ => 0
  | .fork T U => fun w => treePairSize H T w.1 + treePairSize H U w.2
  | .advance U => fun w => pairNoiseSize H w.1 + treePairSize H U w.2

private theorem treePairSize_nonneg {m n : ℕ} (H : ℝ≥0) (T : FiniteTerminalGenealogy n)
    (w : Records (PairInput m) (Configuration m) T) : 0 ≤ treePairSize H T w := by
  induction T with
  | leaf => exact le_rfl
  | fork T U ihT ihU => exact add_nonneg (ihT w.1) (ihU w.2)
  | advance U ih => exact add_nonneg (pairNoise_nonneg H w.1) (ih w.2)

private theorem measurable_treePairSize {m n : ℕ} (H : ℝ≥0) (T : FiniteTerminalGenealogy n) :
    Measurable (treePairSize (m := m) H T) := by
  have h : Measurable (rowPathSize H) := (measurable_clockBrownianPath (clockLine H)).norm
  induction T with
  | leaf => exact measurable_const
  | fork T U ihT ihU => exact (ihT.comp measurable_fst).add (ihU.comp measurable_snd)
  | advance U ih =>
    have hm : Measurable (pairNoiseSize (m := m) H) := Finset.measurable_sum _
      (fun i _ => (h.comp (measurable_fst.comp (measurable_pi_apply i))).add
        (h.comp (measurable_snd.comp (measurable_pi_apply i))))
    exact (hm.comp measurable_fst).add (ih.comp measurable_snd)

private theorem integrable_exp_pairNoise {m : ℕ} {H : ℝ≥0} (hH : 0 < H) (A : ℝ) :
    Integrable (fun w : PairInput m => Real.exp (A * pairNoiseSize H w)) (pairInputLaw m) := by
  unfold pairNoiseSize pairInputLaw
  simp_rw [Finset.mul_sum, Real.exp_sum, mul_add, Real.exp_add]
  exact Integrable.fintype_prod (fun _ => (integrable_exp_rowPathSize H hH A).mul_prod
    (integrable_exp_rowPathSize H hH A))

private theorem integrable_exp_treePairSize {m n : ℕ} {H : ℝ≥0} (hH : 0 < H) (A : ℝ)
    (T : FiniteTerminalGenealogy n) :
    Integrable (fun w : Records (PairInput m) (Configuration m) T => Real.exp (A*treePairSize H T w))
      (treeInputMeasure (fun _ => pairInputLaw m) Measure.count T) := by
  have : IsProbabilityMeasure (pairInputLaw m) := by unfold pairInputLaw; infer_instance
  induction T with
  | leaf => simpa only [treePairSize, treeInputMeasure, mul_zero, Real.exp_zero] using
      (integrable_const (μ := (Measure.count : Measure (Configuration m))) (1 : ℝ))
  | fork T U ihT ihU =>
    have := finite_treeInputMeasure (fun _ => pairInputLaw m) (Measure.count : Measure (Configuration m)) T
    have := finite_treeInputMeasure (fun _ => pairInputLaw m) (Measure.count : Measure (Configuration m)) U
    simpa only [treePairSize, treeInputMeasure, mul_add, Real.exp_add] using ihT.mul_prod ihU
  | advance U ih =>
    have := finite_treeInputMeasure (fun _ => pairInputLaw m) (Measure.count : Measure (Configuration m)) U
    simpa only [treePairSize, treeInputMeasure, mul_add, Real.exp_add] using
      (integrable_exp_pairNoise hH A).mul_prod ih

private theorem potential_curve_growth {m : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (R S : CascadeRow m) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    {J : Set ℝ} (hJ : J ⊆ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (0 : ℝ), ∀ j g (q : Level) (x : ℝ → Field m) (X : ℝ), 0 ≤ X →
      CurveBound J x X → CurveBound J
        (fun t => rowPotential (M.row (blendClocks R S t) j) g q (WithLp.ofLp (x t)))
          (C * (1+‖g‖+X)) := by
  choose U hU using fun i => (hR.2.2.2 i).2.2
  choose V hV using fun i => (hS.2.2.2 i).2.2
  let K := fun i => U i + V i
  let P := rowPotentialConst R K
  let A := (m : ℝ) * ‖rowGaussianEnergy m‖^2 * (rowClockIncrement R 0 1 + rowClockIncrement S 0 1)
  let C := P + ‖rowBondLinear R‖ + ‖rowFieldEnergy m‖ + A + ‖rowGaussianEnergy m‖
  have hP := rowPotentialConst_nonneg R K
  have hA : 0 ≤ A := by
    unfold A
    positivity [rowClockIncrement_nonneg R (fun i => (hR.2.2.2 i).2.1) (show (0 : Level) ≤ 1 from zero_le_one),
      rowClockIncrement_nonneg S (fun i => (hS.2.2.2 i).2.1) (show (0 : Level) ≤ 1 from zero_le_one)]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₁ : P ≤ C := by
    dsimp only [C]
    linarith only [hA, norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy m),
      norm_nonneg (rowGaussianEnergy m)]
  have hC₂ : ‖rowBondLinear R‖ ≤ C := by
    dsimp only [C]
    linarith only [hA, hP, norm_nonneg (rowFieldEnergy m), norm_nonneg (rowGaussianEnergy m)]
  have hC₃ : ‖rowFieldEnergy m‖ ≤ C := by
    dsimp only [C]
    linarith only [hA, hP, norm_nonneg (rowBondLinear R), norm_nonneg (rowGaussianEnergy m)]
  refine ⟨C, hC, fun j g q x X hX hx => ?_⟩
  have hr := admissible_rounded R hR M j
  have hs := admissible_rounded S hS M j
  obtain ⟨d, hd, hc, hb⟩ := rounded_potential_blend_line M j R S hr hs g q hJ
    x (deriv x) hx.continuousOn hx.diff hx.cont
  refine curveBound_of ?_ hd hc ?_
  · intro t ht
    let B := M.row (blendClocks R S t) j
    have ht' := Ioo_subset_Icc_self (hJ ht)
    have hB : AdmissibleRow B := blendClocks_admissible hr hs ht'
    have hK (i : Fin m) : LipschitzWith (K i) (B.clock i) := by
      have hh := ((lipschitzWith_smul (β := ℝ) (1-t)).comp (hU i)).add
        ((lipschitzWith_smul (β := ℝ) t).comp (hV i))
      apply hh.weaken
      change ‖1-t‖₊ * U i + ‖t‖₊ * V i ≤ U i + V i
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs,
        abs_of_nonneg ht'.1, abs_of_nonneg (sub_nonneg.mpr ht'.2)]
      exact add_le_add (mul_le_of_le_one_left (U i).coe_nonneg (by linarith only [ht'.1]))
        (mul_le_of_le_one_left (V i).coe_nonneg ht'.2)
    have hi := rowPotential_abs_bound B hB K hK g q (WithLp.ofLp (x t))
    change |rowPotential B g q (WithLp.ofLp (x t))| ≤
      P + ‖rowBondLinear R‖ * ‖g‖ + ‖rowFieldEnergy m‖ * ‖(x t).ofLp‖ at hi
    have hx' : ‖(x t).ofLp‖ ≤ X := by
      rw [pi_norm_le_iff_of_nonneg hX]
      exact fun i => (PiLp.norm_apply_le (x t) i).trans (hx.value t ht)
    rw [Real.norm_eq_abs]
    refine hi.trans ?_
    calc
      _ ≤ P + ‖rowBondLinear R‖ * ‖g‖ + ‖rowFieldEnergy m‖ * X :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx' (norm_nonneg _)) _
      _ ≤ C*(1+‖g‖+X) := by
        rw [mul_add, mul_add, mul_one]
        exact add_le_add (add_le_add hC₁
          (mul_le_mul_of_nonneg_right hC₂ (norm_nonneg g))) (mul_le_mul_of_nonneg_right hC₃ hX)
  · intro t ht
    have hincr (V : CascadeRow m) (hv : AdmissibleRow V) : rowClockIncrement V q 1 ≤ rowClockIncrement V 0 1 := by
      apply Finset.sum_le_sum
      exact fun i _ => sub_le_sub_left ((hv.2.2.2 i).2.1 q.property.1) _
    rw [Real.norm_eq_abs]
    refine (hb t ht).trans ?_
    calc
      _ ≤ A + ‖rowGaussianEnergy m‖ * X :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hincr R hR) (hincr S hS)) (by positivity))
          (mul_le_mul_of_nonneg_left (hx.slope t ht) (norm_nonneg _))
      _ ≤ C*(1+‖g‖+X) := by
        rw [mul_add, mul_add, mul_one]
        have h₁ : A ≤ C := by
          dsimp only [C]
          linarith only [hP, norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy m),
            norm_nonneg (rowGaussianEnergy m)]
        have h₂ : ‖rowGaussianEnergy m‖ ≤ C := by
          dsimp only [C]
          linarith only [hA, hP, norm_nonneg (rowBondLinear R), norm_nonneg (rowFieldEnergy m)]
        exact add_le_add (h₁.trans (le_add_of_nonneg_right (by positivity)))
          (mul_le_mul_of_nonneg_right h₂ hX)

private theorem terminal_curve_growth {m : ℕ} (R : CascadeRow m) {J : Set ℝ} :
    ∃ C ≥ (0 : ℝ), ∀ (g : Couplings m) (σ : Configuration m) (x : ℝ → Field m) (X : ℝ),
      0 ≤ X → CurveBound J x X →
      CurveBound J (fun t => rowEnergy R g (WithLp.ofLp (x t)) σ) (C * (1+‖g‖+X)) := by
  classical
  let C := ∑ σ : Configuration m, |rowEnergy R 0 0 σ|
  let B := C + ‖rowBondLinear R‖ + ‖rowGaussianEnergy m‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, by positivity, fun g σ x X hX hx => ?_⟩
  let L := (EuclideanSpace.proj σ : FiniteStateField (Configuration m) →L[ℝ] ℝ)
  have hL (y : FiniteStateField (Configuration m)) : ‖L y‖ ≤ ‖y‖ := PiLp.norm_apply_le _ _
  have he : (fun t => rowEnergy R g (WithLp.ofLp (x t)) σ) =
      fun t => L (rowGaussianEnergy m (x t)) + rowEnergy R g 0 σ := by
    funext t
    rw [show L (rowGaussianEnergy m (x t)) = rowGaussianEnergy m (x t) σ from rfl,
      rowGaussianEnergy_apply]
    simp [rowEnergy]
  rw [he]
  have hc := (hx.clm (rowGaussianEnergy m)).clm L
  have hL' : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun y => by simpa using hL y)
  have h0 : |rowEnergy R g 0 σ| ≤ C + ‖rowBondLinear R‖*‖g‖ := by
    rw [rowBondLinear_add]
    exact (abs_add_le _ _).trans (add_le_add (Finset.single_le_sum
      (f := fun τ => |rowEnergy R 0 0 τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ))
      ((hL _).trans ((rowBondLinear R).le_opNorm g)))
  apply (hc.add (curveBound_const J (rowEnergy R g 0 σ))).mono_bound
  rw [Real.norm_eq_abs, mul_add, mul_add, mul_one]
  have h₂ := mul_le_of_le_one_left (mul_nonneg (norm_nonneg (rowGaussianEnergy m)) hX) hL'
  have hB₁ : C ≤ B := by dsimp only [B]; linarith [norm_nonneg (rowBondLinear R), norm_nonneg (rowGaussianEnergy m)]
  have hB₂ : ‖rowBondLinear R‖ ≤ B := by dsimp only [B]; linarith [norm_nonneg (rowGaussianEnergy m)]
  have hB₃ : ‖rowGaussianEnergy m‖ ≤ B := by dsimp only [B]; linarith [norm_nonneg (rowBondLinear R)]
  have hh : C + ‖rowBondLinear R‖*‖g‖ + ‖rowGaussianEnergy m‖*X ≤ B + B*‖g‖ + B*X :=
    add_le_add (add_le_add hB₁ (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hB₃ hX)
  linarith only [h₂, h0, hh]

set_option maxHeartbeats 2200000 in
private theorem rounded_tree_log_growth {m n : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (R S : CascadeRow m) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy n) {δ : ℝ} (hδ : 0 < δ)
    {H : ℝ≥0} (hH : 0 < H)
    (hU : ∀ i, (R.clock i 1).toNNReal ≤ H) (hV : ∀ i, (S.clock i 1).toNNReal ≤ H) :
    let J := Ioo δ (1-δ)
    ∃ C ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ), ∀ j (g : Couplings m)
      (w : Records (PairInput m) (Configuration m) T),
      CurveBound J (fun t => (M.row R j).s *
        rowPotential (M.row (blendClocks R S t) j) g 0 0 +
        pathTreeLog (M.row (blendClocks R S t) j) g q T 0
          (mapTreeInputs (fun d => pairedPath R S hR hS t (q (d+1))) T w))
        (C * (1+‖g‖+E*treePairSize H T w)) := by
  intro J
  have hJ : J ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨hδ.trans ht.1, by linarith [ht.2]⟩
  obtain ⟨K, hK, hfield⟩ := pairField_curveBound R S hR hS hδ hH hU hV
  obtain ⟨A, hA, hpot⟩ := potential_curve_growth M R S hR hS hJ
  obtain ⟨B, hB, henergy⟩ := terminal_curve_growth R (J := J)
  let Rj := fun j t => M.row (blendClocks R S t) j
  have tree : ∃ C ≥ (0 : ℝ), ∀ j (g : Couplings m) (w : Records (PairInput m) (Configuration m) T)
      (x : ℝ → Field m) (X : ℝ), 0 ≤ X → CurveBound J x X →
      CurveBound J (fun t => pathTreeLog (Rj j t) g q T (x t)
        (mapTreeInputs (fun d => pairedPath R S hR hS t (q (d+1))) T w))
        (C*(1+‖g‖+X+K*treePairSize H T w)) := by
    induction T with
    | leaf =>
      refine ⟨B+A, add_nonneg hB hA, fun j g w x X hX hx => ?_⟩
      have hh := (henergy g w x X hX hx).sub (hpot j g 1 x X hX hx)
      exact hh.mono_bound (by simp [treePairSize, add_mul])
    | fork T U ihT ihU =>
      obtain ⟨C, hC, hc⟩ := ihT
      obtain ⟨D, hD, hd⟩ := ihU
      refine ⟨C+D, add_nonneg hC hD, fun j g w x X hX hx => ?_⟩
      apply ((hc j g w.1 x X hX hx).add (hd j g w.2 x X hX hx)).mono_bound
      simp only [treePairSize, add_mul, mul_add]
      have ht := mul_nonneg hK (treePairSize_nonneg H T w.1)
      have hu := mul_nonneg hK (treePairSize_nonneg H U w.2)
      nlinarith only [mul_nonneg hD ht, mul_nonneg hC hu]
    | @advance d U ih =>
      obtain ⟨C, hC, hc⟩ := ih
      refine ⟨C+3*A, by positivity, fun j g w x X hX hx => ?_⟩
      let a := q (d+1)
      let b := q d
      let p := fun t => pairedPath R S hR hS t a w.1
      let Y := X+K*pairNoiseSize H w.1
      have hY : 0 ≤ Y := add_nonneg hX (mul_nonneg hK (pairNoise_nonneg H w.1))
      have hpath (r : Level) : CurveBound J (fun t => pathField (x t) (p t) r) Y := by
        have hh := hx.add (hfield a r w.1)
        simpa only [pathField, zero_add, p, Y] using hh
      let E := A*(1+‖g‖+Y)
      have hE : 0 ≤ E := by dsimp only [E]; positivity
      have hedge : CurveBound J (fun t => pathEdgeLog (Rj j t) g a b (x t) (p t)) (3*E) := by
        by_cases he : a = b
        · simpa only [pathEdgeLog, ite_eq_left he] using
            (curveBound_const J (0 : ℝ)).mono_bound (by simp only [norm_zero]; positivity : ‖(0:ℝ)‖ ≤ 3*E)
        let μ := (M.row R j).μ
        let s := R.s
        let ν := (QuantitativeFollowup.parisiFreeMeasure μ s).restrict (Ioo a b)
        let U := fun t r => rowPotential (Rj j t) g r (WithLp.ofLp (pathField (x t) (p t) r))
        have hU (r : Level) : CurveBound J (fun t => U t r) E :=
          hpot j g r _ Y hY (hpath r)
        have hm (t : ℝ) (ht : t ∈ J) : Measurable (U t) := by
          have hr := blendClocks_admissible (admissible_rounded R hR M j) (admissible_rounded S hS M j)
            (Ioo_subset_Icc_self (hJ ht))
          have hp := SKUpper.Marked.measurable_rowPotential (Rj j t) (fun i => (hr.2.2.2 i).2.1.measurable)
          exact hp.comp (measurable_const.prodMk (measurable_id.prodMk ((WithLp.measurable_ofLp 2 _).comp
            (measurable_pathField measurable_const measurable_const measurable_id))))
        have hν : ν.real univ ≤ 1 := by
          have hl : ν univ ≤ QuantitativeFollowup.parisiFreeMeasure μ s univ := by
            rw [show ν univ = QuantitativeFollowup.parisiFreeMeasure μ s (Ioo a b) from
              Measure.restrict_apply_univ _]
            exact measure_mono (subset_univ _)
          apply (ENNReal.toReal_mono (measure_ne_top _ _) hl).trans
          rw [QuantitativeFollowup.parisiFreeMeasure_univ, ENNReal.toReal_ofReal (by linarith [hR.1.2])]
          linarith [hR.1.1]
        have hI := curveBound_integral isOpen_Ioo U (fun _ => E) hm (integrable_const (μ := ν) E) hU
        have hsmall : A*(1+‖g‖+X) ≤ E := by
          dsimp only [E, Y]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (le_add_of_nonneg_right (mul_nonneg hK (pairNoise_nonneg H w.1))) _) hA
        have hstart := ((hpot j g a x X hX hx).mono_bound hsmall).const_mul (Paper.parisiCDF μ a)
        simp only [pathEdgeLog, ite_eq_right he]
        apply ((((hU b).const_mul ((μ : Measure Level).real (Iio b))).sub hstart).sub hI).mono_bound
        have hp : (μ : Measure Level).real (Iio b) ≤ 1 := by
          simpa only [probReal_univ] using measureReal_mono (μ := (μ : Measure Level))
            (subset_univ (Iio b))
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (Paper.parisiCDF_nonneg _ _),
          integral_const, smul_eq_mul]
        linarith only [mul_le_of_le_one_left hE hp, mul_le_of_le_one_left hE (Paper.parisiCDF_le_one μ a),
          mul_le_of_le_one_left hE hν]
      apply (hedge.add (hc j g w.2 _ Y hY (hpath b))).mono_bound
      simp only [treePairSize]
      dsimp only [E, Y]
      have hne := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hA)
        (mul_nonneg hK (treePairSize_nonneg H U w.2))
      ring_nf at hne ⊢
      linarith
  obtain ⟨C, hC, hc⟩ := tree
  refine ⟨C+A, add_nonneg hC hA, K, hK, fun j g w => ?_⟩
  have ht := hc j g w (fun _ => 0) 0 le_rfl (by simpa using curveBound_const J (0 : Field m))
  have hr := (hpot j g 0 (fun _ => 0) 0 le_rfl (by simpa using curveBound_const J (0 : Field m))).const_mul R.s
  apply (hr.add ht).mono_bound
  have hs : |R.s| ≤ 1 := abs_le.mpr ⟨by linarith [hR.1.1], hR.1.2.le⟩
  have hg : 0 ≤ A*(1+‖g‖+0) := by positivity
  have hk : 0 ≤ K*treePairSize H T w := mul_nonneg hK (treePairSize_nonneg H T w)
  simp only [add_zero]
  rw [add_mul]
  linarith only [mul_le_of_le_one_left hg hs, mul_nonneg hA hk]

private theorem CurveBound.congr {J : Set ℝ} (hJ : IsOpen J) {f g : ℝ → ℝ} {C : ℝ}
    (hf : CurveBound J f C) (he : EqOn f g J) : CurveBound J g C := by
  refine curveBound_of (fun t ht => he ht ▸ hf.value t ht) ?_ hf.cont hf.slope
  intro t ht
  apply (hf.diff t ht).congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds ht] with u hu using (he hu).symm

private theorem CurveBound.div {J : Set ℝ} {f g : ℝ → ℝ} {C D η : ℝ}
    (hf : CurveBound J f C) (hg : CurveBound J g D)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hη : 0 < η) (hlo : ∀ t ∈ J, η ≤ g t) :
    CurveBound J (fun t => f t / g t) (C/η + (2*C*D)/η^2) := by
  have hp (t : ℝ) (ht : t ∈ J) : 0 < g t := hη.trans_le (hlo t ht)
  have hn (t : ℝ) (ht : t ∈ J) : g t ≠ 0 := (hp t ht).ne'
  refine curveBound_of (d := fun t => (deriv f t * g t - f t * deriv g t)/(g t)^2) ?_
    (fun t ht => (hf.diff t ht).div (hg.diff t ht) (hn t ht))
    (((hf.cont.mul hg.continuousOn).sub (hf.continuousOn.mul hg.cont)).div
      (hg.continuousOn.pow 2) (fun t ht => pow_ne_zero _ (hn t ht))) ?_
  · intro t ht
    rw [norm_div, Real.norm_of_nonneg (hp t ht).le]
    exact ((div_le_div_of_nonneg_right (hf.value t ht) (hp t ht).le).trans
      (div_le_div_of_nonneg_left hC hη (hlo t ht))).trans (le_add_of_nonneg_right (by positivity))
  · intro t ht
    rw [norm_div, norm_pow, Real.norm_of_nonneg (hp t ht).le]
    have h₁ : ‖deriv f t * g t‖ ≤ C*D := by
      rw [norm_mul]
      exact mul_le_mul (hf.slope t ht) (hg.value t ht) (norm_nonneg _) hC
    have h₂ : ‖f t * deriv g t‖ ≤ C*D := by
      rw [norm_mul]
      exact mul_le_mul (hf.value t ht) (hg.slope t ht) (norm_nonneg _) hC
    have hab := (norm_sub_le (deriv f t * g t) (f t * deriv g t)).trans (add_le_add h₁ h₂)
    have h : C*D+C*D = 2*C*D := by ring
    rw [h] at hab
    exact ((div_le_div_of_nonneg_right hab (sq_nonneg _)).trans (div_le_div_of_nonneg_left
      (by positivity) (sq_pos_of_pos hη) (pow_le_pow_left₀ hη.le (hlo t ht) 2))).trans
      (le_add_of_nonneg_left (by positivity))

set_option maxHeartbeats 2100000 in
private theorem rounded_blended_test_control (D : Trial) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) (R S : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ j, CurveBound (Ioo δ (1-δ))
      (fun t => rowTestValue D ((sourceMesh G).row (blendClocks R S t) j) G P) C := by
  classical
  let m := (D.N-1)+2
  let M := sourceMesh G
  let J := Ioo δ (1-δ)
  let H : ℝ≥0 := 1 + (∑ i, (R.clock i 1).toNNReal) + (∑ i, (S.clock i 1).toNNReal)
  have hH : 0 < H := by unfold H; positivity
  have hU (i : Fin m) : (R.clock i 1).toNNReal ≤ H := by
    have h := Finset.single_le_sum (f := fun i => (R.clock i 1).toNNReal)
      (fun _ _ => zero_le) (Finset.mem_univ i)
    exact h.trans ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
  have hV (i : Fin m) : (S.clock i 1).toNNReal ≤ H := by
    have h := Finset.single_le_sum (f := fun i => (S.clock i 1).toNNReal)
      (fun _ _ => zero_le) (Finset.mem_univ i)
    exact h.trans (le_add_of_nonneg_left zero_le)
  have hJ : J ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨(hδ.trans ht.1).le, by linarith [ht.2]⟩
  obtain ⟨A, hA, E, hE, hW⟩ := rounded_tree_log_growth M R S hR hS G.level G.tree hδ hH hU hV
  let ν := pairReference (m := m) G.tree
  have : IsProbabilityMeasure (pairInputLaw m) := by unfold pairInputLaw; infer_instance
  have : IsFiniteMeasure (treeInputMeasure (fun _ => pairInputLaw m)
      (Measure.count : Measure (Configuration m)) G.tree) := finite_treeInputMeasure _ _ _
  let Rj := fun j t => M.row (blendClocks R S t) j
  let W := fun j t (z : PairRecord m G.tree) => R.s * rowPotential (Rj j t) z.1 0 0 +
    pathTreeLog (Rj j t) z.1 G.level G.tree 0
      (mapTreeInputs (fun d => pairedPath R S hR hS t (G.level (d+1))) G.tree z.2)
  let B := fun z : PairRecord m G.tree => A*(1+‖z.1‖+E*treePairSize H G.tree z.2)
  have hB (z : PairRecord m G.tree) : 0 ≤ B z := by
    dsimp only [B]
    positivity [treePairSize_nonneg H G.tree z.2]
  have hcontrol (j : ℕ) (z : PairRecord m G.tree) : CurveBound J (fun t => W j t z) (B z) := hW j z.1 z.2
  have hνint : Integrable (fun z => Real.exp (2*B z)) ν := by
    have hr := integrable_exp_couplingNorm m (show 0 ≤ 2*A by positivity)
    have hs := integrable_exp_treePairSize (m := m) hH (2*A*E) G.tree
    refine ((hr.mul_prod hs).const_mul (Real.exp (2*A))).congr (.of_forall fun z => ?_)
    change Real.exp (2*A) * (Real.exp (2*A*‖z.1‖) * Real.exp (2*A*E*treePairSize H G.tree z.2)) =
      Real.exp (2*B z)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [B]
    ring
  let F := fun z : PairRecord m G.tree => P (fun i => spinAt (G.labels i) z.2)
  have hF : Measurable F := (show Measurable P from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => (measurable_spinAt_input (E := PairInput m) G.tree (G.labels i)).comp measurable_snd)
  let L := ∑ σ : Fin k → SourceSpin D, |P σ|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFbd (z : PairRecord m G.tree) : |F z| ≤ L :=
    Finset.single_le_sum (f := fun σ => |P σ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hm (j : ℕ) (t : ℝ) (ht : t ∈ J) : Measurable (W j t) := by
    have hr : AdmissibleRow (Rj j t) := blendClocks_admissible
      (admissible_rounded R hR M j) (admissible_rounded S hS M j) (hJ ht)
    have hp : Measurable (fun z : PairRecord m G.tree => rowPotential (Rj j t) z.1 0 0) :=
      (SKUpper.Marked.measurable_rowPotential _ (fun i => (hr.2.2.2 i).2.1.measurable)).comp
        (measurable_fst.prodMk (measurable_const (a := (0 : Level × (Fin m → ℝ)))))
    exact (hp.const_mul R.s).add (measurable_pathTreeLog (Rj j t) hr _ _ measurable_fst measurable_const
      ((measurable_mapTreeInputs _ (fun d => measurable_pairedPath hR hS t (G.level (d+1))) _).comp measurable_snd))
  let f := fun j t => ∫ z, F z * Real.exp (W j t z) ∂ν
  let g := fun j t => ∫ z, Real.exp (W j t z) ∂ν
  let C := ∫ z, L * Real.exp (2*B z) ∂ν
  let C' := ∫ z, Real.exp (2*B z) ∂ν
  have hC : 0 ≤ C := integral_nonneg (fun z => mul_nonneg hL (Real.exp_pos _).le)
  have hC' : 0 ≤ C' := integral_nonneg (fun z => (Real.exp_pos _).le)
  have hf (j : ℕ) : CurveBound J (f j) C :=
    curveBound_integral isOpen_Ioo _ _ (fun t ht => hF.mul (hm j t ht).exp) (hνint.const_mul L)
      (fun z => (((hcontrol j z).exp (hB z)).const_mul (F z)).mono_bound
        (mul_le_mul_of_nonneg_right (hFbd z) (Real.exp_pos _).le))
  have hg (j : ℕ) : CurveBound J (g j) C' :=
    curveBound_integral isOpen_Ioo _ _ (fun t ht => (hm j t ht).exp) hνint
      (fun z => (hcontrol j z).exp (hB z))
  have hmom (P : SourceTest D k) (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      rootNormalizer (Rj j t) * rowTestValue D (Rj j t) G P =
        ∫ z, P (fun i => spinAt (G.labels i) z.2) * Real.exp (W j t z) ∂ν := by
    have h := paired_test_integral D G P (M.row R j) (M.row S j)
      (admissible_rounded R hR M j) (admissible_rounded S hS M j) ht
    change rootNormalizer (Rj j t) * rowTestValue D (Rj j t) G P =
      ∫ z, Real.exp (W j t z) * P (fun i => spinAt (G.labels i) z.2) ∂ν at h
    exact h.trans (integral_congr_ae (.of_forall fun z => mul_comm _ _))
  have hn (j : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rootNormalizer (Rj j t) = g j t := by
    have h := hmom (fun _ => 1) j ht
    have hr := blendClocks_admissible (admissible_rounded R hR M j) (admissible_rounded S hS M j) ht
    have hnormal : IsProbabilityMeasure (rawLaw (Rj j t) G.level G.tree) :=
      (normalizedRowLawsV3.1 _ (Rj j t) hr).2.2.2.2.2.2.2 G.depth G.level G.tree
        G.schedule.2.1 G.schedule.1 G.schedule.2.2
    have he : rowTestValue D (Rj j t) G (fun _ => 1) = 1 := by
      unfold rowTestValue
      simp
    simpa only [he, mul_one, one_mul] using h
  have hnz : NeZero ν := ⟨by
    intro he
    have ht : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
    have hr := blendClocks_admissible (admissible_rounded R hR M 0) (admissible_rounded S hS M 0) ht
    have hp := (normalizedRowLawsV3.1 _ (Rj 0 (1/2)) hr).2.2.2.2.2.2.1
    rw [hn 0 ht] at hp
    simp only [g, he, integral_zero_measure, lt_self_iff_false] at hp⟩
  let η := ∫ z, Real.exp (-B z) ∂ν
  have hηi : Integrable (fun z => Real.exp (-B z)) ν := by
    have hm : Measurable B := ((measurable_fst.norm.const_add (1 : ℝ)).add
      (((measurable_treePairSize H G.tree).comp measurable_snd).const_mul E)).const_mul A
    apply hνint.mono' hm.neg.exp.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    change -B z ≤ 2*B z
    linarith only [hB z]
  have hη : 0 < η := integral_exp_pos hηi
  have hlower (j : ℕ) (t : ℝ) (ht : t ∈ J) : η ≤ g j t := by
    apply integral_mono hηi (hνint.mono' (hm j t ht).exp.aestronglyMeasurable
      (.of_forall fun z => ((hcontrol j z).exp (hB z)).value t ht))
    intro z
    have hab : |W j t z| ≤ B z := by simpa only [Real.norm_eq_abs] using (hcontrol j z).value t ht
    exact Real.exp_le_exp.mpr (abs_le.mp hab).1
  refine ⟨C/η+(2*C*C')/η^2, by positivity, fun j => ?_⟩
  apply (CurveBound.div (hf j) (hg j) hC hC' hη (hlower j)).congr isOpen_Ioo
  intro t ht
  have hv := hmom P j (hJ ht)
  rw [hn j (hJ ht), mul_comm] at hv
  exact ((eq_div_iff (hη.trans_le (hlower j t ht)).ne').2 hv).symm

end SKUpper.Marked

open SKUpper SKUpper.Marked Set
open scoped Topology

public theorem SKUpper.W.K_marked_clock_normalized_finite_control_145c02519286.main :
    SKUpper.Marked.ClockNormalizedFiniteScoreControlV4 := by
  intro D K tag domain ζ color X hk
  obtain ⟨R, S, ε, hR, hS, hε, hcurve⟩ := physical_clock_open_segment D K tag domain ζ color
  let a (t : ℝ) := (t+ε)/(1+2*ε)
  let δ := ε/(2*(1+2*ε))
  have hden : 0 < 1+2*ε := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : δ = (ε/2)/(1+2*ε) := by
    dsimp only [δ]
    rw [div_div]
  have hright : 1-δ = (1+2*ε-ε/2)/(1+2*ε) := by
    rw [hδeq, sub_div]
    rw [div_self hden.ne']
  have ha : MapsTo a (Icc (0:ℝ) 1) (Ioo δ (1-δ)) := by
    intro x hx
    constructor
    · change δ < (x+ε)/(1+2*ε)
      rw [hδeq, div_lt_div_iff_of_pos_right hden]
      linarith [hx.1]
    · change (x+ε)/(1+2*ε) < 1-δ
      rw [hright, div_lt_div_iff_of_pos_right hden]
      linarith [hx.2]
  let G := X.history.original
  let F := PartialVarianceDirection.clock.profile D ζ color X
  let V := fun j t => rowTestValue D ((sourceMesh G).row (blendClocks R S t) j) G X.test
  obtain ⟨C, hC, hv⟩ := rounded_blended_test_control D G X.test R S hR hS hδ
  have he (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : F j x = V j (a x) := by
    change rowTestValue D ((sourceMesh G).row (compensatingOnlyRow D ζ color x) j)
      ((sourceMesh G).tree G j) X.test = _
    unfold rowTestValue
    rw [hcurve x hx, retained_tree_levels]
    rfl
  have had (t : ℝ) : HasDerivAt a (1/(1+2*ε)) t :=
    ((hasDerivAt_id t).add_const ε).div_const _
  let d := fun j x => deriv (V j) (a x) * (1/(1+2*ε))
  have hd (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (F j) (d j x) (Icc 0 1) x := by
    apply (((hv j).diff _ (ha hx)).comp x (had x)).hasDerivWithinAt.congr_of_mem _ hx
    exact fun y hy => he j y hy
  have hs (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : profileSlope F j x = d j x :=
    (hd j x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨fun j => ⟨fun x hx => (hd j x hx).differentiableWithinAt, ?_⟩,
    C * ‖1/(1+2*ε)‖, fun j x hx => ?_⟩
  · have hca : Continuous a := (continuous_id.add continuous_const).div_const _
    exact ((((hv j).cont.comp hca.continuousOn ha).mul continuousOn_const) :
      ContinuousOn (d j) (Icc 0 1)).congr (fun x hx => hs j x hx)
  · rw [hs j x hx, show d j x = _ from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hv j).slope _ (ha hx)) (norm_nonneg _)
