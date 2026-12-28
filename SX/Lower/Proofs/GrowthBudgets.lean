module
public import SX.Lower.Statements.Growth

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

private lemma eta_pos {P : SKSharp.Low.Parameters} : 0 < P.η := by
  unfold SKSharp.Low.Parameters.η
  exact div_pos (sub_pos.mpr P.J.width) (by norm_num)

private lemma eta_buf {P : SKSharp.Low.Parameters} : 2 * P.η ≤ P.J.c - P.J.a := by
  unfold SKSharp.Low.Parameters.η
  have := P.J.width
  linarith

private lemma radius_small : ∀ᶠ n : ℕ in atTop, 2 * (SKSharp.radius n) ^ 4 ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => SKSharp.radius n) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/5 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  have h0 : 0 ≤ SKSharp.radius n := by
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h4 : (SKSharp.radius n) ^ 4 ≤ (1/2) ^ 4 := pow_le_pow_left₀ h0 hn.le 4
  linarith [h4, show ((1:ℝ)/2) ^ 4 = 1/16 by norm_num]

private lemma shift_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ SKSharp.LowerFork.shift r j := by
  unfold SKSharp.LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private lemma rpow_four_le {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (d : ℕ) :
    r ^ ((4:ℝ) * ((d:ℝ) + 1)) ≤ r ^ 4 := by
  have hd : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  have h4 : (4:ℝ) ≤ 4 * ((d:ℝ) + 1) := by linarith
  calc r ^ ((4:ℝ) * ((d:ℝ) + 1)) ≤ r ^ (4:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h0 h1 h4
    _ = r ^ 4 := by rw [← Real.rpow_natCast]; norm_num

private lemma stage_bounds {r : ℝ} {d : ℕ} {u W : ℝ} (hr : 0 ≤ r)
    (h : SKSharp.Sides.Stage r d u W) : 0 ≤ u ∧ u ≤ 2 * SKSharp.LowerFork.shift r d := by
  rcases h with ⟨rfl, -⟩ | ⟨k, hk, hu, -⟩
  · exact ⟨le_rfl, by linarith [shift_nonneg hr d]⟩
  · refine ⟨hu.1, hu.2.trans ?_⟩
    have := SKSharp.LowerFork.shift_mono_public hr hk
    linarith

private lemma offset_bounds {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hr : 0 ≤ X.r) (s : History.Word) (e : Bool) :
    0 ≤ X.offset s e ∧ X.offset s e ≤ 2 * SKSharp.LowerFork.shift X.r (SKSharp.Low.depth s) := by
  cases s with
  | nil =>
    simp only [SKSharp.Low.Sample.offset]
    exact ⟨le_rfl, by linarith [shift_nonneg hr (SKSharp.Low.depth [])]⟩
  | cons f t =>
    have hd : SKSharp.Low.depth (f :: t) = t.length := by
      simp [SKSharp.Low.depth]
    rw [hd]
    have h0 := shift_nonneg hr t.length
    simp only [SKSharp.Low.Sample.offset]
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

public theorem GrowthBudgets : SKSharp.Low.GrowthBudgetsStatement := by
  intro P g
  obtain ⟨Pn, H, hH, hT⟩ := SKSharp.LowerFork.retained_translated_budget (A := 4) P.hβ P.J
    (eta_pos (P := P)) (eta_buf (P := P)) 2
  obtain ⟨C, hC, hS⟩ := SKSharp.signed_replica_fourth P.hβ P.J
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C * (P.A + 1)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨max Pn N, ?_⟩
  unfold SKSharp.Low.Along
  refine Filter.Eventually.of_forall fun b => ?_
  filter_upwards [hT, hS P.A, radius_small] with n h1 h2 h3
  intro X hXb hXn
  subst hXn
  intro hG hCh
  have := hG.finite
  obtain ⟨B0, M0, hD0⟩ := hG.design
  have hr0 : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hrnn : 0 ≤ X.r := hr0.le
  have hr1 : X.r ≤ 1 := SKSharp.radius_le (by have := X.hn; omega)
  have hregion_meas : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregion_meas
  have hχle : X.χ ≤ volume := Measure.restrict_le_self
  have hη : 0 < P.η := eta_pos
  have hfits : SKSharp.Sides.Fits X.r X.d P.η := hG.fits
  refine ⟨?_, ?_, ?_⟩
  · exact h3
  ·
    have hRle : X.r / X.b ^ 3 ≤ X.r := div_le_self hrnn (one_le_pow₀ X.hb)
    have hq : (X.r / X.b ^ 3) ^ 2 ≤ X.r ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hrnn (pow_nonneg (le_trans zero_le_one X.hb) 3)) hRle 2
    have hdefle : SKUpper.defect X.D ≤ P.A * X.r ^ 2 :=
      X.small.trans (mul_le_mul_of_nonneg_left hq P.hA.le)
    have key := h2 X.b X.hb hD0 X.formula X.hN X.hρ X.hs hRle hdefle
    have hr20 : X.r ^ 20 ≤ X.r ^ 3 := pow_le_pow_of_le_one hrnn hr1 (by norm_num)
    have e : ((P.A:ℝ) + 1) * X.r ^ 3 = X.r * (P.A * X.r ^ 2) + X.r ^ 3 := by ring
    have hsum : X.r * SKUpper.defect X.D + X.r ^ 20 ≤ ((P.A:ℝ) + 1) * X.r ^ 3 := by
      have h1' : X.r * SKUpper.defect X.D ≤ X.r * (P.A * X.r ^ 2) :=
        mul_le_mul_of_nonneg_left hdefle hrnn
      linarith
    have hC3 : C * (X.r * SKUpper.defect X.D + X.r ^ 20) ≤ C * (((P.A:ℝ) + 1) * X.r ^ 3) :=
      mul_le_mul_of_nonneg_left hsum hC.le
    calc (∫ q, Heat.Spine.fourthReplica X.D q ∂freeMeasure X.D)
        ≤ C * (X.r * SKUpper.defect X.D + X.r ^ 20) := key
      _ ≤ C * (((P.A:ℝ) + 1) * X.r ^ 3) := hC3
      _ = (C * ((P.A:ℝ) + 1)) * X.r ^ 3 := by ring
      _ ≤ (2:ℝ) ^ N * X.r ^ 3 := mul_le_mul_of_nonneg_right hN.le (pow_nonneg hrnn 3)
      _ ≤ (2:ℝ) ^ (max Pn N) * X.r ^ 3 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
          (pow_nonneg hrnn 3)
  ·
    intro s hs
    have hd : SKSharp.Low.depth s ≤ X.d := by
      unfold SKSharp.Low.depth; omega
    have hord : SKSharp.Low.growthOrder s - 1 + 1 = 2 * (SKSharp.Low.depth s + 1) := by
      unfold SKSharp.Low.growthOrder; omega
    have hord' : SKSharp.Low.growthOrder s - 1 + 1 = SKSharp.Low.growthOrder s := by
      unfold SKSharp.Low.growthOrder; omega
    have hfit : SKSharp.Sides.Fits X.r (SKSharp.Low.depth s) P.η :=
      ⟨hfits.1, fun i hi => hfits.2 i (hi.trans hd)⟩
    obtain ⟨hsq, hG0, hGw⟩ := h1 (SKSharp.Low.growthOrder s - 1) (SKSharp.Low.depth s)
      hord.le (by rw [hord]; exact even_two_mul _)
      (fun i hi => X.least i (lt_of_lt_of_le hi hd)) X.b X.hb hD0 X.formula X.hN X.hρ X.hs
      (χ := X.χ) hχle hae
    have hstage := hCh.stages s hd
    have hslot : ∀ i : Fin s.length, ∃ a : SKSharp.Path.Budget,
        a.Valid X.D X.χ (SKSharp.LowerFork.translatedMark (X.offsets s i)) ∧
        a.h = Real.sqrt X.r ∧ a.w = X.widths s i ∧
        a.j = SKSharp.Low.growthOrder s - 1 ∧
        SKSharp.Moving.primary a (SKSharp.BudgetScale.threshold X.n) ≤
          (2:ℝ) ^ (Pn * (SKSharp.Low.depth s + 1) ^ 2) ∧
        SKSharp.Moving.secondary a (SKSharp.BudgetScale.threshold X.n) ≤
          (SKSharp.radius X.n) ^ ((4:ℝ) * ((SKSharp.Low.depth s : ℝ) + 1)) := by
      intro i
      rcases (hstage.1 i) with ⟨h0u, h0w⟩ | ⟨k, hk, hu, hw⟩
      · obtain ⟨a, ha1, ha2, ha3, ha4, -, ha6, ha7⟩ := hG0
        refine ⟨a, ?_, ?_, ?_, ha4, ha6, ha7⟩
        · rw [h0u]; exact ha1
        · exact ha2
        · rw [h0w]; exact ha3
      · obtain ⟨a, ha1, ha2, ha3, ha4, -, ha6, ha7⟩ := hGw k hk (X.offsets s i) hu
        refine ⟨a, ha1, ha2, ?_, ha4, ha6, ha7⟩
        rw [hw]; exact ha3
    choose B hB using hslot
    have hw_ge : ∀ i, X.r ≤ X.widths s i := fun i =>
      (SKSharp.Sides.Stage.admissible (hstage.1 i) hr0 hfit).1
    have hj1 : ∀ i, (B i).j + 1 = SKSharp.Low.growthOrder s := fun i => by
      rw [(hB i).2.2.2.1]; exact hord'
    have hoff_le : ∀ i, X.offsets s i ≤ Real.sqrt X.r := fun i =>
      (stage_bounds hrnn (hstage.1 i)).2.trans hsq
    have hoff_nonneg : ∀ i, 0 ≤ X.offsets s i := fun i => (stage_bounds hrnn (hstage.1 i)).1
    have hsupp : ∀ i : Fin s.length, ∀ x ∈ X.region, x + X.offsets s i ∈ Icc (0:ℝ) 1 :=
      fun i x hx => by
        have hI := SKSharp.Sides.Stage.support (hstage.1 i) hr0 hη hfit hx
        exact ⟨hI.1.le, hI.2⟩
    have helig : ∀ (e : Bool) (i : Fin s.length) (l : Option (Fin s.length)),
        ∀ x ∈ X.region, SKSharp.Moving.eligible (B i) (X.past s x i) 0 (X.cutLevel s e l x) := by
      intro e i l x hx
      have hbh : ∀ u : ℝ, u ≤ Real.sqrt X.r → u ≤ (B i).h := fun u hu => by
        rw [(hB i).2.1]; exact hu
      cases l with
      | none =>
        exact SKSharp.LowerFork.translatedMark_eligible (p := 0) (v := X.offset s e)
          (hoff_nonneg i) (offset_bounds X hrnn s e).1
          (hbh _ (hoff_le i)) (hbh _ ((offset_bounds X hrnn s e).2.trans hsq)) (hsupp i x hx)
      | some j =>
        exact SKSharp.LowerFork.translatedMark_eligible (p := 0) (v := X.offsets s j)
          (hoff_nonneg i) (hoff_nonneg j)
          (hbh _ (hoff_le i)) (hbh _ (hoff_le j)) (hsupp i x hx)
    refine ⟨B, fun i => (hB i).1, fun i => (hB i).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      intro i
      rw [(hB i).2.2.1]
      exact lt_of_lt_of_le hr0 (hw_ge i)
    ·
      intro i
      rw [(hB i).2.2.1]
      exact hw_ge i
    ·
      intro i
      exact hj1 i
    ·
      intro i
      refine le_trans (hB i).2.2.2.2.1 ?_
      unfold SKSharp.Sides.price
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    ·
      intro i
      exact le_trans (hB i).2.2.2.2.2 (rpow_four_le hr0 hr1 (SKSharp.Low.depth s))
    ·
      intro i
      refine (ae_restrict_mem hregion_meas).mono fun x hx => ?_
      have hbound := hG.localMoment (SKSharp.Low.depth s) hd (X.offsets s i) (X.widths s i)
        (hstage.1 i) x hx (2 * SKSharp.Low.growthOrder s)
        (by unfold SKSharp.Low.growthOrder; omega)
      rw [hj1 i, (hB i).2.2.1]
      unfold SKSharp.Low.growthMoment
      exact hbound
    ·
      intro e i l
      exact (ae_restrict_mem hregion_meas).mono fun x hx => helig e i l x hx

end SKSharp.Lower.Proofs
