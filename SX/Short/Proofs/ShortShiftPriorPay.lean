module
public import SX.Short.Statements.ShiftArms

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper SKUpper
open scoped Classical InnerProductSpace
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.CompactShape

noncomputable section

private theorem inner_eq_sum (D : Trial) {O : Type} (S : Spine O)
    (g : SideOutcome D.N S → ℝ) (ω : Sample D) :
    (∫ y, g y ∂S.trialSideKernel D ω) = ∑ y, (S.trialSideKernel D ω {y}).toReal * g y := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  exact integral_fintype Integrable.of_finite

private theorem inner_norm_le (D : Trial) {O : Type} (S : Spine O)
    (f : Path.Point D → SideOutcome D.N S → ℝ) (B : SideOutcome D.N S → ℝ) (ω : Sample D)
    (hω : ∀ y, |f ω y| ≤ B y) :
    |∫ y, f ω y ∂S.trialSideKernel D ω| ≤ ∑ y, |B y| := by
  let _ := S.trialSideKernel_markov D
  have hC : ∀ y, ‖f ω y‖ ≤ ∑ y', |B y'| := fun y => by
    rw [Real.norm_eq_abs]
    refine (hω y).trans ((le_abs_self (B y)).trans ?_)
    exact Finset.single_le_sum (f := fun y' => |B y'|) (fun y' _ => abs_nonneg _)
      (Finset.mem_univ y)
  have h := norm_integral_le_of_norm_le_const (μ := S.trialSideKernel D ω) (f := fun y => f ω y)
    (C := ∑ y', |B y'|) (Filter.Eventually.of_forall hC)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem inner_measurable (D : Trial) {O : Type} (S : Spine O)
    (f : Path.Point D → SideOutcome D.N S → ℝ) (hf : ∀ y, Measurable (fun ω => f ω y)) :
    Measurable (fun ω : Path.Point D => ∫ y, f ω y ∂S.trialSideKernel D ω) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  have he : (fun ω : Path.Point D => ∫ y, f ω y ∂S.trialSideKernel D ω) =
      fun ω => ∑ y, (S.trialSideKernel D ω {y}).toReal * f ω y :=
    funext fun ω => inner_eq_sum D S (fun y => f ω y) ω
  rw [he]
  refine Finset.measurable_sum _ fun y _ => ?_
  have hk : Measurable (fun ω : Path.Point D => S.trialSideKernel D ω {y}) :=
    ((S.trialSideKernel D).measurable_coe (measurableSet_singleton y)).comp
      (Path.measurable_sample D)
  exact hk.ennreal_toReal.mul (hf y)

private theorem inner_integrable (D : Trial) {O : Type} (S : Spine O)
    (f : Path.Point D → SideOutcome D.N S → ℝ) (hf : ∀ y, Measurable (fun ω => f ω y))
    (B : SideOutcome D.N S → ℝ) (hB : ∀ ω y, |f ω y| ≤ B y) :
    Integrable (fun ω : Path.Point D => ∫ y, f ω y ∂S.trialSideKernel D ω) (Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  refine Integrable.of_bound (inner_measurable D S f hf).aestronglyMeasurable (∑ y, |B y|) ?_
  exact Filter.Eventually.of_forall fun ω =>
    (Real.norm_eq_abs _).trans_le (inner_norm_le D S f B ω (hB ω))

private theorem inner_cross_le (D : Trial) {O : Type} (S : Spine O)
    (c : SideOutcome D.N S → ℝ) (a b : Path.Point D → SideOutcome D.N S → ℝ) (ω : Sample D) :
    |∫ y, c y * (a ω y * b ω y) ∂S.trialSideKernel D ω| ≤
      ((∫ y, |c y| * a ω y ^ 2 ∂S.trialSideKernel D ω) +
        (∫ y, |c y| * b ω y ^ 2 ∂S.trialSideKernel D ω)) / 2 := by
  rw [inner_eq_sum D S (fun y => c y * (a ω y * b ω y)) ω,
    inner_eq_sum D S (fun y => |c y| * a ω y ^ 2) ω,
    inner_eq_sum D S (fun y => |c y| * b ω y ^ 2) ω, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hk : 0 ≤ (S.trialSideKernel D ω {y}).toReal := ENNReal.toReal_nonneg
  have h1 : |a ω y| * |b ω y| ≤ (a ω y ^ 2 + b ω y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|a ω y| - |b ω y|), sq_abs (a ω y), sq_abs (b ω y)]
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (c y))
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  rw [abs_mul, abs_of_nonneg hk, abs_mul, abs_mul]
  calc _ ≤ _ := h3
    _ = _ := by ring

private theorem cross_le (D : Trial) {O : Type} (S : Spine O) (c : SideOutcome D.N S → ℝ)
    (a b : Path.Point D → SideOutcome D.N S → ℝ)
    (ha : ∀ y, Measurable (fun ω => a ω y)) (hb : ∀ y, Measurable (fun ω => b ω y))
    (ha2 : ∀ ω y, |a ω y| ≤ 2) (hb2 : ∀ ω y, |b ω y| ≤ 2) :
    |∫ ω, ∫ y, c y * (a ω y * b ω y) ∂S.trialSideKernel D ω ∂Path.law D| ≤
      ((∫ ω, ∫ y, |c y| * a ω y ^ 2 ∂S.trialSideKernel D ω ∂Path.law D) +
        (∫ ω, ∫ y, |c y| * b ω y ^ 2 ∂S.trialSideKernel D ω ∂Path.law D)) / 2 := by
  have sq4 : ∀ t : ℝ, |t| ≤ 2 → t ^ 2 ≤ 4 := fun t ht => by
    nlinarith [sq_abs t, abs_nonneg t]
  have hA : Integrable (fun ω : Path.Point D =>
      ∫ y, |c y| * a ω y ^ 2 ∂S.trialSideKernel D ω) (Path.law D) :=
    inner_integrable D S (fun ω y => |c y| * a ω y ^ 2)
      (fun y => measurable_const.mul ((ha y).pow_const 2)) (fun y => |c y| * 4)
      (fun ω y => by
        rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (a ω y))]
        exact mul_le_mul_of_nonneg_left (sq4 _ (ha2 ω y)) (abs_nonneg _))
  have hB : Integrable (fun ω : Path.Point D =>
      ∫ y, |c y| * b ω y ^ 2 ∂S.trialSideKernel D ω) (Path.law D) :=
    inner_integrable D S (fun ω y => |c y| * b ω y ^ 2)
      (fun y => measurable_const.mul ((hb y).pow_const 2)) (fun y => |c y| * 4)
      (fun ω y => by
        rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (b ω y))]
        exact mul_le_mul_of_nonneg_left (sq4 _ (hb2 ω y)) (abs_nonneg _))
  have hF : Integrable (fun ω : Path.Point D =>
      ∫ y, c y * (a ω y * b ω y) ∂S.trialSideKernel D ω) (Path.law D) :=
    inner_integrable D S (fun ω y => c y * (a ω y * b ω y))
      (fun y => measurable_const.mul ((ha y).mul (hb y))) (fun y => |c y| * 4)
      (fun ω y => by
        rw [abs_mul, abs_mul]
        have h : |a ω y| * |b ω y| ≤ 4 := by
          nlinarith [abs_nonneg (a ω y), abs_nonneg (b ω y), ha2 ω y, hb2 ω y]
        exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
  have hAB : Integrable (fun ω : Path.Point D =>
      ((∫ y, |c y| * a ω y ^ 2 ∂S.trialSideKernel D ω) +
        (∫ y, |c y| * b ω y ^ 2 ∂S.trialSideKernel D ω)) / 2) (Path.law D) :=
    (hA.add hB).div_const 2
  rw [← integral_add hA hB, ← integral_div]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hF.abs hAB fun ω => inner_cross_le D S c a b ω)

private lemma side_nonneg {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (z : Z) (ω : SKSharp.Path.Point x.D) :
    0 ≤ u.side f w z ω := by
  unfold SKSharp.ShortRun.side SKSharp.ShortRun.avg SKSharp.jointSideAverage
  exact integral_nonneg fun _ => abs_nonneg _

private lemma early_nonneg {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (y : SKUpper.Level) (z : Z) :
    0 ≤ u.early f w y z := by
  unfold SKSharp.ShortRun.early
  split_ifs
  · refine integral_nonneg fun ω => mul_nonneg (side_nonneg u f w z ω) ?_
    unfold SKSharp.Path.read
    exact integral_nonneg fun _ => sq_nonneg _
  · exact le_rfl

private lemma late_nonneg {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (a b : SKUpper.Level) (z : Z) :
    0 ≤ u.late f w a b z := by
  unfold SKSharp.ShortRun.late
  dsimp only
  exact integral_nonneg fun ω =>
    mul_nonneg (side_nonneg u f w z ω) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma earlySum_nonneg {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (R : SKSharp.ShortRoute (u.len w))
    (σ : SKSharp.Heat.Placement.Times) (z : Z) :
    0 ≤ (R.freeSlots.map fun t => u.early f w (σ t) z).sum :=
  List.sum_nonneg fun v hv => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact early_nonneg u f w (σ t) z

private lemma join_nonneg {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (R : SKSharp.ShortRoute (u.len w)) (σ : SKSharp.Heat.Placement.Times)
    (U : Z → ℝ) (z : Z) (hU : 0 ≤ U z) :
    0 ≤ u.joins f w R [] σ U z := by
  unfold SKSharp.ShortRun.joins
  rw [List.diff_nil]
  exact add_nonneg hU (earlySum_nonneg u f w R σ z)

private lemma dirCost_nonneg {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (z : Z) (S : u.Net w) (j : Twig.Label (u.len w)) :
    0 ≤ u.dirCost f w z S j := by
  unfold SKSharp.ShortRun.dirCost
  exact integral_nonneg fun ω => integral_nonneg fun _ =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _)

private lemma retain_le_join {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (R : SKSharp.ShortRoute (u.len w))
    (σ : SKSharp.Heat.Placement.Times) (U : Z → ℝ) (z : Z)
    (S : u.Net w) (j : Twig.Label (u.len w)) (hU : 0 ≤ U z)
    (hOld : ∀ (a : Twig.Arm (u.len w)) (K : Twig.Weight x.D (u.len w)),
      Twig.PastLaw x.D a (u.past w z) K → ∀ q : Bool,
        Twig.integrated K (fun ω y =>
          |u.centered f w z (Twig.lifted y)| *
            ⟪Path.unitSpin x.D (y.2 q),
              Path.x x.D (u.hi w z) ω - Path.x x.D (u.lo w z) ω⟫_ℝ^2) ≤ U z)
    (hRet : u.Retains f w R z σ S j) :
    u.dirCost f w z S j ≤ u.joins f w R [] σ U z := by
  have hsum0 := earlySum_nonneg u f w R σ z
  unfold SKSharp.ShortRun.joins
  rw [List.diff_nil]
  rcases hRet with hprior | ⟨t, ht, _, hearly⟩
  · obtain ⟨a, K, hPast, q, hcost⟩ := hprior
    have hbound := hOld a K hPast q
    rw [hcost]
    linarith
  · have hterm : u.early f w (σ t) z ≤
        (R.freeSlots.map fun q => u.early f w (σ q) z).sum :=
      List.single_le_sum
        (fun v hv => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
          exact early_nonneg u f w (σ q) z)
        (u.early f w (σ t) z) (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rw [hearly]
    linarith

private lemma sideRead_bound {s n} {x : SKSharp.ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : History.Word) (z : Z) (S : u.Net w) (j l : Twig.Label (u.len w)) :
    |u.sideRead f w z S (fun ω y =>
      u.sideSlope w z S j ω y * u.sideSlope w z S l ω y)| ≤
        (u.dirCost f w z S j + u.dirCost f w z S l) / 2 := by
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hm (q : Twig.Label (u.len w)) (y : SideOutcome x.D.N S) :
      Measurable (fun ω : Path.Point x.D => u.sideSlope w z S q ω y) := by
    unfold SKSharp.ShortRun.sideSlope
    exact (SKSharp.UpperFlank.terminalIncrement_measurable x.D hN hρ
      (u.lo w z) (u.hi w z)).comp (measurable_id.prodMk measurable_const)
  have hb (q : Twig.Label (u.len w)) (ω : Path.Point x.D) (y : SideOutcome x.D.N S) :
      |u.sideSlope w z S q ω y| ≤ 2 := by
    unfold SKSharp.ShortRun.sideSlope
    exact SKSharp.UpperFlank.terminalIncrement_abs_le x.D (u.lo w z) (u.hi w z) _
  unfold SKSharp.ShortRun.sideRead SKSharp.ShortRun.dirCost
  exact cross_le x.D S (fun y => u.centered f w z (fun o => S.readSide y (.inl o)))
    (u.sideSlope w z S j) (u.sideSlope w z S l) (hm j) (hm l) (hb j) (hb l)

public theorem ShortShiftPriorPay : SKSharp.ShortShiftPriorPayStatement := by
  intro hCount
  obtain ⟨m, hCount⟩ := hCount
  unfold SKSharp.ShortThen
  intro Z _ s a
  refine Filter.eventually_atTop.2 ⟨9 * m, ?_⟩
  intro k hmk
  refine Filter.Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hP
  obtain ⟨⟨_, hPruned⟩, hTwoPrior⟩ := hP
  have hlen : u.len w ≤ w.length + 2 := by
    dsimp only [SKSharp.ShortRun.len, SKSharp.ShortRun.seed]
    split_ifs <;> omega
  have hexp : m * (u.len w + 1) ^ 2 ≤ k * (w.length + 1) ^ 2 := by
    have hsmall : u.len w + 1 ≤ 3 * (w.length + 1) := by omega
    have hsq : (u.len w + 1) ^ 2 ≤ 9 * (w.length + 1) ^ 2 := by
      have := Nat.mul_le_mul hsmall hsmall
      nlinarith
    calc m * (u.len w + 1) ^ 2 ≤ m * (9 * (w.length + 1) ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = (9 * m) * (w.length + 1) ^ 2 := by ring
      _ ≤ k * (w.length + 1) ^ 2 := Nat.mul_le_mul_right _ hmk
  have hpow : (2:ℝ) ^ (m * (u.len w + 1) ^ 2) ≤ SKSharp.Sides.price w.length k := by
    unfold SKSharp.Sides.price
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hprice : 0 ≤ SKSharp.Sides.price w.length k := (SKSharp.Sides.price_pos _ _).le
  show u.SlicesFor f w k (fun e => e.prior)
  intro U hU d R hreg e he
  obtain ⟨r, s', hrs, y, y', hy, hy'⟩ := he
  have hcoef (z : Z) (σ : SKSharp.Heat.Placement.Times) :
      |u.scalar f w d.c R true z σ| ≤ SKSharp.Sides.price w.length k :=
    ((hCount d.c (by decide)).2 f R hreg.1.1 (u.upper w true z) σ).trans hpow
  have hdi : d.i ∈ Finset.range 2 := by rw [d.pool]; simp
  have hdj : d.j ∈ Finset.range 2 := by rw [d.pool]; simp
  have hp := hPruned d R hreg e
  have ht := hTwoPrior d R hreg e r s' hrs y y' hy hy'
  refine ⟨[], ?_⟩
  unfold SKSharp.ShortRun.Slice
  refine ⟨List.nodup_nil, fun t ht => by simp at ht, ?_⟩
  rw [List.diff_nil]
  refine (SKSharp.Heat.Placement.SlotsAE.and R.freeSlots id hp ht).mono R.freeSlots id ?_
  rintro σ ⟨hpr, htp⟩
  refine ⟨0, 0, 0, 0, ?_⟩
  filter_upwards [hpr, htp, hU] with z hpr htp hcover
  have hlate := late_nonneg u f w 0 0 z
  have hjoin0 := join_nonneg u f w R σ U z hcover.1
  show |u.frozen f w d.c R z σ| ≤ _
  by_cases hout : u.outside w d.c R z σ
  · obtain ⟨_, hretain⟩ := hpr hout
    have hj1 := retain_le_join u f w R σ U z (u.sides w d R e z σ) y hcover.1 hcover.2
      (hretain d.i hdi r y hy)
    have hj2 := retain_le_join u f w R σ U z (u.sides w d R e z σ) y' hcover.1 hcover.2
      (hretain d.j hdj s' y' hy')
    have hread := sideRead_bound u f w z (u.sides w d R e z σ) y y'
    have hmean : (u.dirCost f w z (u.sides w d R e z σ) y +
        u.dirCost f w z (u.sides w d R e z σ) y') / 2 ≤
          u.joins f w R [] σ U z + u.late f w 0 0 z + u.late f w 0 0 z := by
      linarith
    have heq := htp hout
    rw [heq, abs_mul]
    exact (mul_le_mul (hcoef z σ) hread (abs_nonneg _) hprice).trans
      (mul_le_mul_of_nonneg_left hmean hprice)
  · have h0 : u.frozen f w d.c R z σ = 0 := by simp [SKSharp.ShortRun.frozen, hout]
    rw [h0, abs_zero]
    exact mul_nonneg hprice (by linarith)

end

end SKSharp.Short.Proofs
