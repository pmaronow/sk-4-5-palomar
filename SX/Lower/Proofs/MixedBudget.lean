module
public import SX.Lower.Statements.Mixed
public import Curvature
public import ExactOrder
public import Separation
public import SidesStage
public import PathDelay
public import LowerMarkMarginal
public import KTrialStability
public import EnergyTailClock
public import EnergyThermalLowerApply
public import EnergyThermalSignedGeometry
public import ShortMixedEarlierDirect
public import MovingPhysical

namespace SKSharp.Lower.Proofs

open MeasureTheory Set SKUpper

private lemma shift_mono_aux {r : ℝ} (hr : 0 ≤ r) {i d : ℕ} (h : i ≤ d) :
    SKSharp.LowerFork.shift r i ≤ SKSharp.LowerFork.shift r d := by
  unfold SKSharp.LowerFork.shift
  have hexp : 32 * (i + 1) ^ 2 ≤ 32 * (d + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  have h2 : (2:ℝ) ^ (32 * (i + 1) ^ 2) ≤ (2:ℝ) ^ (32 * (d + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hr)

private lemma shift_nonneg_aux {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ SKSharp.LowerFork.shift r j := by
  unfold SKSharp.LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private lemma stage_window {r u W : ℝ} {j d : ℕ} (hr : 0 ≤ r) (hjd : j ≤ d)
    (h : SKSharp.Sides.Stage r j u W) :
    0 ≤ u ∧ u ≤ 2 * SKSharp.LowerFork.shift r d := by
  unfold SKSharp.Sides.Stage at h
  rcases h with ⟨hu, _⟩ | ⟨i, hi, hu, _⟩
  · subst hu
    exact ⟨le_rfl, by linarith [shift_nonneg_aux hr d]⟩
  · have hm := shift_mono_aux hr (hi.trans hjd)
    exact ⟨hu.1, hu.2.trans (by linarith)⟩

private lemma translated_val {u x : ℝ} (h : x + u ∈ Icc (0:ℝ) 1) :
    (SKSharp.LowerFork.translatedMark u x : ℝ) = x + u := by
  unfold SKSharp.LowerFork.translatedMark SKSharp.Path.level
  exact congrArg Subtype.val (projIcc_of_mem _ h)

private lemma div_clock_le {K G M r B : ℝ} (hM : 0 < M) (hMr : M * r ^ 3 = B)
    (hK : K ≤ G * B) : K / M ≤ G * r ^ 3 := by
  rw [div_le_iff₀ hM]
  have h : G * r ^ 3 * M = G * B := by rw [← hMr]; ring
  linarith

private lemma earlier_const {E M W B r : ℝ} (hW : 0 < W) (hM : 0 < M) (hr : 0 < r)
    (hMr : M * r ^ 3 = B) (hE : M * W ≤ E) :
    8640 / E ≤ (8640 / (B * W)) * r ^ 3 := by
  have hMW : 0 < M * W := mul_pos hM hW
  have h1 : 8640 / E ≤ 8640 / (M * W) := div_le_div_of_nonneg_left (by norm_num) hMW hE
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  have h2 : 8640 / (M * W) = (8640 / (B * W)) * r ^ 3 := by
    rw [← hMr, div_mul_eq_mul_div, div_eq_div_iff hMW.ne'
      (mul_ne_zero (mul_ne_zero hM.ne' hr3) hW.ne')]
    ring
  linarith

public theorem MixedBudget : SKSharp.Low.MixedBudgetStatement := by
  intro P d
  obtain ⟨M₀, hm⟩ := SKSharp.shapeBound
  have ha0 : 0 < P.J.a := P.J.start
  have hac : P.J.a < P.J.c := P.J.width
  have hcq : P.J.c < P.J.q := P.J.interior
  have hq1 : P.J.q < 1 := P.J.top.2
  have hβ0 : 0 < P.β := by linarith [P.hβ]
  have hβ2 : 0 < P.β ^ 2 := pow_pos hβ0 2
  have hv0 : 0 < P.J.a / 2 := half_pos ha0
  have hv1 : P.J.a / 2 ≤ 1 := by linarith
  have hw0 : 0 < P.J.a / 4 := by linarith
  have hw1 : 2 * (P.J.a / 4) ≤ 1 := by linarith
  obtain ⟨A, C, dd, Q, S, K, H, hA, hC, hdd, hQ, hS, hK, hH, hE⟩ :=
    SKSharp.Energy.signedThermalData_eventually P.hβ P.J hm P.hA hv0 hv1
  obtain ⟨Kt, hKt, hT⟩ := SKSharp.Thermal.signedThermalTail P.hβ P.J hm P.hA hw0 hw1

  have hWpos : 0 < P.β ^ 2 * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2)) :=
    mul_pos hβ2 (mul_pos (pow_pos (mul_pos hA hv0) 2) hv0)
  have hE0 : 0 ≤ 8640 / (P.β ^ 2 * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))) :=
    div_nonneg (by norm_num) hWpos.le
  have hKt' : 0 ≤ Kt / P.β ^ 2 := div_nonneg hKt.le hβ2.le
  have hSQ' : 0 ≤ (2 * S + 8 * Q) / P.β ^ 2 := div_nonneg (by linarith) hβ2.le
  obtain ⟨g, hg⟩ := pow_unbounded_of_one_lt
    (8640 / (P.β ^ 2 * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))) + Kt / P.β ^ 2
      + (2 * S + 8 * Q) / P.β ^ 2)
    (by norm_num : (1:ℝ) < 2)
  have hgE : 8640 / (P.β ^ 2 * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))) ≤ (2:ℝ) ^ g := by
    linarith
  have hgK : Kt ≤ (2:ℝ) ^ g * P.β ^ 2 := (div_le_iff₀ hβ2).mp (by linarith)
  have hgS : 2 * S + 8 * Q ≤ (2:ℝ) ^ g * P.β ^ 2 := (div_le_iff₀ hβ2).mp (by linarith)
  refine ⟨g, ?_⟩
  unfold SKSharp.Low.Along
  filter_upwards [hE, hT] with b hEb hTb
  filter_upwards [hEb, hTb] with n hEn hTn
  intro X hXb hXn
  subst hXb
  subst hXn
  intro hGeo hCh
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr0 : 0 < X.r := SKSharp.radius_pos hn0
  have hrr : 0 ≤ X.r := hr0.le
  have hM0 : 0 < clockMass X.D.N X.D.β X.D.ρ := SKSharp.Energy.clockMass_pos X.D X.ht.1
  have hr5 : (X.n : ℝ) * X.r ^ 5 = 1 := by
    have h := SKSharp.radius_five X.n
    have hn : (X.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    show (X.n : ℝ) * (SKSharp.radius X.n) ^ 5 = 1
    rw [h, mul_inv_cancel₀ hn]
  have hM : clockMass X.D.N X.D.β X.D.ρ * X.r ^ 3 = P.β ^ 2 := by
    unfold clockMass fieldSpeed
    rw [X.hN, X.hβ, X.hρ]
    show (X.n : ℝ) * (P.β ^ 2 * (X.r ^ 2)) * X.r ^ 3 = P.β ^ 2
    linear_combination P.β ^ 2 * hr5

  have hSTDf := hEn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small
  have hTailf := hTn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small

  have hmarks : ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      P.J.a ≤ (X.mark s e x : ℝ) ∧ ∀ i, P.J.a ≤ (X.past s x i : ℝ) := by
    intro s hs e x hx
    have hdep : SKSharp.Low.depth s ≤ X.d := by unfold SKSharp.Low.depth; omega
    have hwin : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * SKSharp.LowerFork.shift X.r X.d →
        P.J.a ≤ (SKSharp.LowerFork.translatedMark u x : ℝ) := by
      intro u h0 h1
      obtain ⟨hz, -⟩ := hGeo.supp x hx (x + u) ⟨by linarith, by linarith⟩
      have h01 : x + u ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [translated_val h01]
      exact hz.1.le
    obtain ⟨hpast, hmark⟩ := hCh.stages s hdep
    refine ⟨?_, fun i => ?_⟩
    · obtain ⟨h0, h1⟩ := stage_window hrr hdep (hmark e)
      exact hwin _ h0 h1
    · obtain ⟨h0, h1⟩ := stage_window hrr hdep (hpast i)
      exact hwin _ h0 h1

  have hearly : ∀ z p : Level, (z : ℝ) < P.J.a / 2 → P.J.a ≤ (p : ℝ) →
      (∫ y, (SKSharp.Path.partner X.D p y) ^ 2 ∂SKSharp.Path.branchLaw X.D z)
        ≤ X.mixReserve g := by
    intro z p hz hp
    have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
    let s : Level := ⟨P.J.a / 2, hv0.le, hv1⟩
    have hsv : (s : ℝ) = P.J.a / 2 := rfl
    have hzs : z ≤ s := by
      show (z : ℝ) ≤ (s : ℝ)
      rw [hsv]; exact hz.le
    have hsp : s < p := by
      show (s : ℝ) < (p : ℝ)
      rw [hsv]; linarith
    have h1 := SKSharp.Path.retainedExterior_prediction_delayed (D := X.D) hN2 X.ht.1 hzs hsp
    have hc : A * (P.J.a / 2) ≤ SKUpper.cdf X.D (P.J.a / 2) :=
      hSTDf.cdf (P.J.a / 2) ⟨by linarith, hv1⟩
    have hV : 0 ≤ A * (P.J.a / 2) := (mul_pos hA hv0).le
    have hEc := SKSharp.Energy.elapsedClock_lower X.D X.ht.1 hV s p hsp.le hc
    have hgap : P.J.a / 2 ≤ (p : ℝ) - (s : ℝ) := by rw [hsv]; linarith
    have hMV : 0 ≤ clockMass X.D.N X.D.β X.D.ρ * (A * (P.J.a / 2)) ^ 2 :=
      mul_nonneg hM0.le (sq_nonneg _)
    have hEb : clockMass X.D.N X.D.β X.D.ρ * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))
        ≤ elapsedClock X.D s p := by
      have h3 := mul_le_mul_of_nonneg_left hgap hMV
      calc clockMass X.D.N X.D.β X.D.ρ * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))
          = clockMass X.D.N X.D.β X.D.ρ * (A * (P.J.a / 2)) ^ 2 * (P.J.a / 2) := by ring
        _ ≤ clockMass X.D.N X.D.β X.D.ρ * (A * (P.J.a / 2)) ^ 2 * ((p : ℝ) - (s : ℝ)) := h3
        _ ≤ elapsedClock X.D s p := hEc
    have hbound := earlier_const (E := elapsedClock X.D s p)
      (mul_pos (pow_pos (mul_pos hA hv0) 2) hv0) hM0 hr0 hM hEb
    show _ ≤ (2:ℝ) ^ g * X.r ^ 3
    exact h1.trans (hbound.trans (mul_le_mul_of_nonneg_right hgE (pow_nonneg hrr 3)))

  have htail : (∫ z, physicalThermalSquare X.D z ∂X.mixTail) ≤ X.mixReserve g := by
    have h2 : 2 * (P.J.a / 4) = P.J.a / 2 := by ring
    have hT' := hTailf
    rw [h2] at hT'
    have hmix : X.mixTail = (freeMeasure X.D).restrict (SKSharp.Thermal.cutoffBand (P.J.a / 2)) :=
      rfl
    rw [hmix]
    exact hT'.trans (div_clock_le hM0 hM hgK)

  have hscore : 16 * (∫ z, SKSharp.Moving.meanEnergy X.D z ∂X.mixTail)
      + 8 * (∫ z, SKUpper.longitudinal X.D z ∂X.mixTail) ≤ X.mixReserve g := by
    have hmix : X.mixTail = (freeMeasure X.D).restrict (SKSharp.Thermal.cutoffBand (P.J.a / 2)) :=
      rfl
    rw [hmix]
    have hS' := hSTDf.score
    have hL' := hSTDf.longitudinal
    have hsr : (∫ z, SKSharp.Moving.scoreRate X.D z ∂((freeMeasure X.D).restrict
          (SKSharp.Thermal.cutoffBand (P.J.a / 2))))
        = 8 * ∫ z, SKSharp.Moving.meanEnergy X.D z ∂((freeMeasure X.D).restrict
          (SKSharp.Thermal.cutoffBand (P.J.a / 2))) := by
      simp only [SKSharp.Moving.scoreRate]
      exact integral_const_mul _ _
    have hkey := div_clock_le (K := 2 * S + 8 * Q) hM0 hM hgS
    have hsplit : (2 * S + 8 * Q) / clockMass X.D.N X.D.β X.D.ρ
        = 2 * (S / clockMass X.D.N X.D.β X.D.ρ) + 8 * (Q / clockMass X.D.N X.D.β X.D.ρ) := by
      ring
    show _ ≤ (2:ℝ) ^ g * X.r ^ 3
    linarith [hsr, hS', hL', hkey, hsplit]
  exact ⟨hmarks, hearly, htail, hscore⟩

end SKSharp.Lower.Proofs
