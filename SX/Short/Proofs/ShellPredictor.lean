module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set
open SKUpper

private theorem dyadic_cover (a : ℝ) (n : ℕ) :
    ∀ b : ℝ, a < b → b ≤ a * (2:ℝ) ^ n →
      ∃ i < n, a * (2:ℝ) ^ i < b ∧ b ≤ 2 * (a * (2:ℝ) ^ i) := by
  induction n with
  | zero =>
    intro b hab hb
    rw [pow_zero, mul_one] at hb
    linarith
  | succ n ih =>
    intro b hab hb
    by_cases h : b ≤ a * (2:ℝ) ^ n
    · obtain ⟨i, hi, h1, h2⟩ := ih b hab h
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · refine ⟨n, Nat.lt_succ_self n, not_le.mp h, ?_⟩
      have e : a * (2:ℝ) ^ (n + 1) = 2 * (a * (2:ℝ) ^ n) := by ring
      linarith

private theorem pointwise_bound (a p c : ℝ) (n : ℕ) (ha : 0 < a) (hp : 2 < p)
    (hn : 1 ≤ a * (2:ℝ) ^ n) (hc : |c| ≤ 1) :
    |c| ^ p ≤ a ^ p + ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
      (if a * (2:ℝ) ^ i < |c| ∧ |c| ≤ 2 * (a * (2:ℝ) ^ i) then c ^ 2 else 0) := by
  have hnn : ∀ i ∈ Finset.range n, 0 ≤ (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
      (if a * (2:ℝ) ^ i < |c| ∧ |c| ≤ 2 * (a * (2:ℝ) ^ i) then c ^ 2 else 0) := by
    intro i _
    apply mul_nonneg
    · exact Real.rpow_nonneg (mul_nonneg two_pos.le (mul_nonneg ha.le (pow_nonneg two_pos.le i))) _
    · split_ifs <;> positivity
  have hsumnn : 0 ≤ ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
      (if a * (2:ℝ) ^ i < |c| ∧ |c| ≤ 2 * (a * (2:ℝ) ^ i) then c ^ 2 else 0) :=
    Finset.sum_nonneg hnn
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha.le p
  by_cases h : |c| ≤ a
  · have h' : |c| ^ p ≤ a ^ p := Real.rpow_le_rpow (abs_nonneg c) h (by linarith)
    linarith
  · replace h : a < |c| := not_le.mp h
    obtain ⟨i, hi, h1, h2⟩ := dyadic_cover a n |c| h (le_trans hc hn)
    have hpos : 0 < |c| := lt_trans ha h
    have hsplit : |c| ^ p = |c| ^ (p - 2) * c ^ 2 := by
      rw [← sq_abs c, ← Real.rpow_natCast, ← Real.rpow_add hpos]
      congr 1
      push_cast
      ring
    have hle : |c| ^ (p - 2) ≤ (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) :=
      Real.rpow_le_rpow hpos.le h2 (by linarith)
    have hsingle : (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
        (if a * (2:ℝ) ^ i < |c| ∧ |c| ≤ 2 * (a * (2:ℝ) ^ i) then c ^ 2 else 0) ≤
        ∑ j ∈ Finset.range n, (2 * (a * (2:ℝ) ^ j)) ^ (p - 2) *
          (if a * (2:ℝ) ^ j < |c| ∧ |c| ≤ 2 * (a * (2:ℝ) ^ j) then c ^ 2 else 0) :=
      Finset.single_le_sum hnn (Finset.mem_range.mpr hi)
    have hite : (if a * (2:ℝ) ^ i < |c| ∧ |c| ≤ 2 * (a * (2:ℝ) ^ i) then c ^ 2 else 0) = c ^ 2 := by
      split_ifs with hh
      · rfl
      · exact absurd (And.intro h1 h2) hh
    rw [hite] at hsingle
    have hmain : |c| ^ p ≤ (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) * c ^ 2 := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg c)
    linarith

private theorem integrated_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : Ω → ℝ) (hm : Measurable c) (hb : ∀ ω, |c ω| ≤ 1)
    (a p : ℝ) (n : ℕ) (ha : 0 < a) (hp : 2 < p) (hn : 1 ≤ a * (2:ℝ) ^ n) :
    ∫ ω, |c ω| ^ p ∂P ≤ a ^ p + ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
      ∫ ω, (if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0) ∂P := by
  have habs : Measurable (fun ω => |c ω|) := continuous_abs.measurable.comp hm
  have hmeas : ∀ i : ℕ, Measurable (fun ω =>
      if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0) := by
    intro i
    refine Measurable.ite ?_ (hm.pow_const 2) measurable_const
    exact (measurableSet_lt measurable_const habs).inter (measurableSet_le habs measurable_const)
  have hint : ∀ i : ℕ, Integrable (fun ω =>
      if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0) P := by
    intro i
    refine (integrable_const (1:ℝ)).mono' (hmeas i).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (c ω)]
      exact pow_le_one₀ (abs_nonneg _) (hb ω)
    · simp
  have hpt : ∀ ω, |c ω| ^ p ≤ a ^ p + ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
      (if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0) :=
    fun ω => pointwise_bound a p (c ω) n ha hp hn (hb ω)
  have hsumI : Integrable (fun ω => ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
      (if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0)) P :=
    integrable_finsetSum _ fun i _ => (hint i).const_mul _
  calc ∫ ω, |c ω| ^ p ∂P
      ≤ ∫ ω, (a ^ p + ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
          (if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0)) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)
          ((integrable_const _).add hsumI) (Eventually.of_forall hpt)
    _ = a ^ p + ∑ i ∈ Finset.range n, (2 * (a * (2:ℝ) ^ i)) ^ (p - 2) *
          ∫ ω, (if a * (2:ℝ) ^ i < |c ω| ∧ |c ω| ≤ 2 * (a * (2:ℝ) ^ i) then c ω ^ 2 else 0) ∂P := by
        rw [integral_add (integrable_const _) hsumI, integral_const, probReal_univ, one_smul,
          integral_finsetSum _ fun i _ => (hint i).const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

private theorem nu_integral_bound {Q : Type*} [MeasurableSpace Q] (ν : Measure Q)
    [IsFiniteMeasure ν] (F : Q → ℝ) (H : ℕ → Q → ℝ) (w : ℕ → ℝ) (A : ℝ) (n : ℕ)
    (hF0 : ∀ q, 0 ≤ F q) (hF : ∀ q, F q ≤ A + ∑ i ∈ Finset.range n, w i * H i q)
    (hH : ∀ i ∈ Finset.range n, Integrable (H i) ν) :
    ∫ q, F q ∂ν ≤ A * ν.real Set.univ + ∑ i ∈ Finset.range n, w i * ∫ q, H i q ∂ν := by
  have hsumI : Integrable (fun q => ∑ i ∈ Finset.range n, w i * H i q) ν :=
    integrable_finsetSum _ fun i hi => (hH i hi).const_mul _
  have hrhs : ∫ q, (A + ∑ i ∈ Finset.range n, w i * H i q) ∂ν =
      A * ν.real Set.univ + ∑ i ∈ Finset.range n, w i * ∫ q, H i q ∂ν := by
    rw [integral_add (integrable_const A) hsumI, integral_const, smul_eq_mul,
      integral_finsetSum _ fun i hi => (hH i hi).const_mul _]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  calc ∫ q, F q ∂ν ≤ ∫ q, (A + ∑ i ∈ Finset.range n, w i * H i q) ∂ν :=
        integral_mono_of_nonneg (Eventually.of_forall hF0) ((integrable_const A).add hsumI)
          (Eventually.of_forall hF)
    _ = _ := hrhs

private theorem centered_measurable (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => centeredSelf D q z) :=
  (QuantitativeFollowup.measurable_vectorSelfOverlap _ _ _ _ _).sub_const _

private theorem centered_abs_le_one (D : Trial) (q : Level) (z : Sample D) :
    |centeredSelf D q z| ≤ 1 := by
  have hs : 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1:=
    QuantitativeFollowup.vectorSelfOverlap_bounds (n := D.N) D.positiveSize D.profile.val D.β
      (oldTime D) (oldTimeBound D) q z
  have hm : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  unfold centeredSelf
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, hm.1, hm.2]

public theorem ShellPredictor : SKSharp.Shell.ShellPredictorStatement := by
  unfold SKSharp.Shell.ShellPredictorStatement SKSharp.Shell.Step
  intro s j
  filter_upwards [Filter.eventually_ge_atTop (j + 2)] with k hk
  refine Filter.Eventually.of_forall fun n x _ _ hyp => ?_
  simp only [SKSharp.Shell.both, SKSharp.Shell.base, SKSharp.Shell.comparison,
    SKSharp.Shell.binsPaid, SKSharp.Shell.summed] at hyp
  obtain ⟨⟨hB, _, hCp⟩, hBins, hSum⟩ := hyp
  unfold SKSharp.Shell.selfPaid
  intro p hp
  have hp2 : 2 < p := by
    simp only [SKSharp.Shell.low, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hB' : SKSharp.Shell.Base x := hB
  have hv : 0 < x.v := hB'.pos
  have ha : 0 < x.radiusV := hB'.rad.1
  have hn : 1 ≤ x.radiusV * (2:ℝ) ^ SKSharp.Shell.depth x := hB'.endpt
  have hmass : (SKSharp.Shell.ν x).real Set.univ ≤ 2 * x.v := hB'.mass
  have hFreeFin : IsFiniteMeasure (freeMeasure x.D) := by
    unfold freeMeasure
    infer_instance
  have : IsFiniteMeasure (SKSharp.Shell.ν x) := by
    unfold SKSharp.Shell.ν
    infer_instance
  have : IsProbabilityMeasure (physicalLaw x.D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability x.D.profile.val x.D.β
      (oldTime x.D) x.D.s (oldTimeBound x.D)
  have hint : Integrable (SKSharp.Shell.predictor x p) (SKSharp.Shell.ν x) :=
    (hCp p hp).1
  have hcen : ∀ q, SKSharp.Shell.predictor x p q ≤ x.radiusV ^ p +
      ∑ i ∈ Finset.range (SKSharp.Shell.depth x), SKSharp.Shell.weight x p i *
        SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q := by
    intro q
    exact integrated_bound (physicalLaw x.D) (fun z => centeredSelf x.D q z)
      (centered_measurable x.D q) (fun z => centered_abs_le_one x.D q z)
      x.radiusV p (SKSharp.Shell.depth x) ha hp2 hn
  have hH_int : ∀ i ∈ Finset.range (SKSharp.Shell.depth x),
      Integrable (fun q => SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q)
        (SKSharp.Shell.ν x) := by
    intro i hi
    have hsb := hBins i (Finset.mem_range.mp hi)
    unfold SKSharp.ShortBill at hsb
    exact hsb.1
  have hH_bd : ∀ i ∈ Finset.range (SKSharp.Shell.depth x),
      ∫ q, SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q ∂(SKSharp.Shell.ν x)
        ≤ SKSharp.Shell.binCost x i := by
    intro i hi
    have hsb := hBins i (Finset.mem_range.mp hi)
    unfold SKSharp.ShortBill at hsb
    obtain ⟨hI, hL⟩ := hsb
    unfold SKSharp.UpperFlank.listAbs at hL
    exact (integral_mono hI hI.abs (fun q => le_abs_self _)).trans hL
  have hw : ∀ i, 0 ≤ SKSharp.Shell.weight x p i := fun i =>
    Real.rpow_nonneg (mul_nonneg two_pos.le (mul_nonneg ha.le (pow_nonneg two_pos.le i))) _
  have hcore : ∫ q, SKSharp.Shell.predictor x p q ∂(SKSharp.Shell.ν x) ≤
      x.radiusV ^ p * (SKSharp.Shell.ν x).real Set.univ +
        ∑ i ∈ Finset.range (SKSharp.Shell.depth x), SKSharp.Shell.weight x p i *
          ∫ q, SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q ∂(SKSharp.Shell.ν x) :=
    nu_integral_bound (SKSharp.Shell.ν x) (SKSharp.Shell.predictor x p)
      (fun i q => SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q)
      (fun i => SKSharp.Shell.weight x p i) (x.radiusV ^ p) (SKSharp.Shell.depth x)
      (fun q => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) hcen hH_int
  have hsumB : ∑ i ∈ Finset.range (SKSharp.Shell.depth x), SKSharp.Shell.weight x p i *
        ∫ q, SKSharp.physicalSquareShellAt x.D (SKSharp.Shell.y x i) q ∂(SKSharp.Shell.ν x) ≤
      ∑ i ∈ Finset.range (SKSharp.Shell.depth x), SKSharp.Shell.weight x p i *
        SKSharp.Shell.binCost x i :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hH_bd i hi) (hw i)
  have hsumS := hSum p hp
  have hT : 0 ≤ x.v * x.radiusV ^ p := mul_nonneg hv.le (Real.rpow_nonneg ha.le p)
  have hA1 : x.radiusV ^ p * (SKSharp.Shell.ν x).real Set.univ ≤ x.radiusV ^ p * (2 * x.v) :=
    mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg ha.le p)
  have hk' : (j:ℝ) + 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk2 : ((j:ℝ) + 2) * (x.v * x.radiusV ^ p) ≤ (k:ℝ) * (x.v * x.radiusV ^ p) :=
    mul_le_mul_of_nonneg_right hk' hT
  have hbound : ∫ q, SKSharp.Shell.predictor x p q ∂(SKSharp.Shell.ν x) ≤
      (k:ℝ) * x.v * x.radiusV ^ p := by
    have e1 : (k:ℝ) * x.v * x.radiusV ^ p = (k:ℝ) * (x.v * x.radiusV ^ p) := by ring
    have e2 : (j:ℝ) * x.v * x.radiusV ^ p = (j:ℝ) * (x.v * x.radiusV ^ p) := by ring
    have e3 : ((j:ℝ) + 2) * (x.v * x.radiusV ^ p) =
        (j:ℝ) * (x.v * x.radiusV ^ p) + 2 * (x.v * x.radiusV ^ p) := by ring
    have e4 : x.radiusV ^ p * (2 * x.v) = 2 * (x.v * x.radiusV ^ p) := by ring
    linarith
  have hLA : ∫ z, |SKSharp.Shell.predictor x p z| ∂(SKSharp.Shell.ν x) =
      ∫ q, SKSharp.Shell.predictor x p q ∂(SKSharp.Shell.ν x) :=
    integral_congr_ae (Eventually.of_forall fun q =>
      abs_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _))
  unfold SKSharp.ShortBill
  refine ⟨hint, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  rw [hLA]
  exact hbound

end SKSharp.Short.Proofs
