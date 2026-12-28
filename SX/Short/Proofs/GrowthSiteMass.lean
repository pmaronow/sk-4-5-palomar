module
public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape

noncomputable section

private theorem clip_abs_le' {b x : ℝ} (hb : 0 ≤ b) : |SKUpper.clip b x| ≤ b := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem width_ge' (r A : ℝ) (hr : 0 < r) (hA : 1 ≤ A) :
    r ≤ SKSharp.UpperFlank.width r A := by
  unfold SKSharp.UpperFlank.width
  have h1 : (1:ℝ) ≤ A ^ (89/100:ℝ) := Real.one_le_rpow hA (by norm_num)
  nlinarith

private theorem charge_abs_le' (D : Trial) (hN : 0 < D.N) (σ τ : Configuration D.N) (q : Level) :
    |overlap D.N σ τ - expectedSelfOverlap D q| ≤ 2 := by
  have h1 : |overlap D.N σ τ| ≤ 1 := SpinGlass.Targets.abs_overlap_le_one hN σ τ
  have h1' := abs_le.1 h1
  have h2 := SKSharp.UpperFlank.mean_bounds D q
  have h3 : |expectedSelfOverlap D q| ≤ 1 := by
    rw [abs_of_nonneg h2.1]; exact h2.2
  have h3' := abs_le.1 h3
  exact abs_le.2 ⟨by linarith [h1'.1, h3'.2], by linarith [h1'.2, h3'.1]⟩

private theorem slot_abs_le' (D : Trial) (H W r : ℝ) (clipped : Bool) (q : Level) (u : ℝ)
    (hH : 0 < H) (hr : 0 < r) (hr1 : r ≤ 1) (hW : r ≤ W) (hu : |u| ≤ 2) :
    |SKSharp.shortGrowthSlot D H W clipped q u| ≤ 8 / r := by
  have h8 : (2:ℝ) ≤ 8 / r := by
    rw [le_div_iff₀ hr]; linarith
  have hWpos : 0 < W := lt_of_lt_of_le hr hW
  have h8W : 8 ≤ 8 / r * W := by
    have e : 8 / r * r = 8 := div_mul_cancel₀ 8 hr.ne'
    have := mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 8 / r by positivity)
    linarith
  unfold SKSharp.shortGrowthSlot
  by_cases hc : clipped = true
  · simp only [hc, ↓reduceIte]
    have hm : |SKSharp.UpperFlank.clipMeanAt D H q| ≤ H :=
      SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le D H
        (SKSharp.UpperFlank.pairClipAt_abs_le D hH.le q)
    have hcl : |SKUpper.clip H u| ≤ H := clip_abs_le' hH.le
    have h2H : |SKUpper.clip H u - SKSharp.UpperFlank.clipMeanAt D H q| ≤ 2 * H := by
      rw [abs_le] at hcl hm ⊢
      constructor <;> linarith [hcl.1, hcl.2, hm.1, hm.2]
    rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
    have : 2 * H ≤ 8 / r * H := mul_le_mul_of_nonneg_right h8 hH.le
    linarith
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
    linarith

private theorem oldSlot_bound_aux {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T)
    (hN : 0 < R.D.N) (hH : 0 < R.H) (hr0 : 0 < R.r) (hr1 : R.r ≤ 1) (hA1 : 1 ≤ R.A)
    (i : Fin w.h) (τ : JointName w.h → Configuration R.D.N) :
    |w.oldSlot z i τ| ≤ 8 / R.r :=
  slot_abs_le' R.D R.H R.W R.r (w.flag i) ((w.times z).1 i) (w.charge z i τ) hH hr0 hr1
    (width_ge' R.r R.A hr0 hA1)
    (charge_abs_le' R.D hN (τ (some i, false)) (τ (some i, true)) ((w.times z).1 i))

private theorem radius_pow5 (N : ℕ) (hN : 0 < N) : (SKSharp.radius N)^5 = 1/(N:ℝ) := by
  unfold SKSharp.radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num [Real.rpow_neg_one]

private theorem alpha_bounds (D : Trial) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ D.N) :
    0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β^2 := by
  unfold incidentVariance oldTime
  have hN' : (1:ℝ) ≤ D.N := by exact_mod_cast hN
  have hx0 : 0 ≤ ((D.N:ℝ)-1)/D.N := div_nonneg (by linarith) (by linarith)
  have hx1 : ((D.N:ℝ)-1)/D.N ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hb : 0 ≤ D.β^2 := sq_nonneg _
  have hr0 : 0 ≤ 1 - D.ρ := by linarith [hρ.2]
  have hr1 : 1 - D.ρ ≤ 1 := by linarith [hρ.1]
  have e : D.β^2 * (1 - D.ρ) * ((D.N:ℝ)-1) / (D.N:ℝ)
      = D.β^2 * (1 - D.ρ) * (((D.N:ℝ)-1)/D.N) := by ring
  rw [e]
  constructor
  · exact mul_nonneg (mul_nonneg hb hr0) hx0
  · calc D.β^2 * (1 - D.ρ) * (((D.N:ℝ)-1)/D.N)
        ≤ D.β^2 * (1 - D.ρ) * 1 := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hb hr0)
      _ ≤ D.β^2 * 1 := by
          rw [mul_one (D.β^2 * (1 - D.ρ))]
          exact mul_le_mul_of_nonneg_left hr1 hb
      _ = D.β^2 := mul_one _

private theorem price_one_le (m j : ℕ) : 1 ≤ SKSharp.Sides.price m j := by
  unfold SKSharp.Sides.price
  exact one_le_pow₀ (by norm_num)

private theorem price_grow (m j k K : ℕ) (hk : j + K ≤ k) :
    SKSharp.Sides.price m j * (2:ℝ)^K ≤ SKSharp.Sides.price m k := by
  unfold SKSharp.Sides.price
  have e : k*(m+1)^2 = j*(m+1)^2 + (k-j)*(m+1)^2 := by
    rw [← Nat.add_mul]; congr 1; omega
  have h2 : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h1 : K ≤ k - j := by omega
  have hK : K ≤ (k-j)*(m+1)^2 := by nlinarith
  rw [e, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hK) (by positivity)

private theorem pt_ineq (a b f c β : ℝ) (hc : 0 < c) (hβ : 0 ≤ β) :
    |a + b| + β * |f| ≤ a^2/c + b^2/c + c/2 + β*(f^2+1)/2 := by
  have h1 : |a + b| ≤ a^2/c + b^2/c + c/2 := by
    have key : |a+b| * c ≤ a^2 + b^2 + c^2/2 := by
      nlinarith [sq_abs (a+b), sq_nonneg (|a+b| - c), sq_nonneg (a-b)]
    have e : a^2/c + b^2/c + c/2 = (a^2 + b^2 + c^2/2)/c := by
      field_simp
    rw [e, le_div_iff₀ hc]
    linarith
  have hf2 : β * |f|^2 = β * f^2 := by rw [sq_abs]
  have h2 : β * |f| ≤ β*(f^2+1)/2 := by
    nlinarith [mul_nonneg hβ (sq_nonneg (|f| - 1))]
  linarith

private theorem int_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hI : ∀ f : X → ℝ, Integrable f μ) (A B F K : X → ℝ) (c β : ℝ) (hc : 0 < c) (hβ : 0 ≤ β)
    (hK : ∀ x, |K x| = |A x + B x|) :
    ∫ x, (|K x| + β * |F x|) ∂μ ≤
      (∫ x, (A x)^2 ∂μ)/c + (∫ x, (B x)^2 ∂μ)/c + c/2 + β*((∫ x, (F x)^2 ∂μ) + 1)/2 := by
  have pt : ∀ x, |K x| + β * |F x| ≤ (A x)^2/c + (B x)^2/c + c/2 + β*((F x)^2+1)/2 := fun x => by
    rw [hK x]; exact pt_ineq (A x) (B x) (F x) c β hc hβ
  have hint : ∫ x, (|K x| + β * |F x|) ∂μ
      ≤ ∫ x, ((A x)^2/c + (B x)^2/c + c/2 + β*((F x)^2+1)/2) ∂μ :=
    integral_mono (hI _) (hI _) pt
  have heq : ∫ x, ((A x)^2/c + (B x)^2/c + c/2 + β*((F x)^2+1)/2) ∂μ
      = (∫ x, (A x)^2 ∂μ)/c + (∫ x, (B x)^2 ∂μ)/c + c/2 + β*((∫ x, (F x)^2 ∂μ) + 1)/2 := by
    simp only [integral_add, integral_div, integral_const_mul, integral_const, hI,
      probReal_univ, smul_eq_mul, one_mul, mul_one]
  exact hint.trans heq.le

private theorem final_arith (r P Pk α X : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hP : 1 ≤ P)
    (hα0 : 0 ≤ α) (hPk : P*(5/2+α) ≤ Pk)
    (hX : X ≤ r^16 + P*r^4 + r^4/2 + α*r^5*(P+1)/2) : X ≤ Pk*r^4 := by
  have h4 : 0 < r^4 := pow_pos hr0 4
  have h5 : r^5 ≤ r^4 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
  have h12 : r^12 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hstep : α*r^5*(P+1)/2 ≤ α*r^4*(P+1)/2 := by
    have h' : α*r^5 ≤ α*r^4 := mul_le_mul_of_nonneg_left h5 hα0
    nlinarith
  have hin : r^12 + P + 1/2 + α*(P+1)/2 ≤ P*(5/2+α) := by
    nlinarith [mul_nonneg hα0 (sub_nonneg.2 hP)]
  refine hX.trans ?_
  calc r^16 + P*r^4 + r^4/2 + α*r^5*(P+1)/2
      ≤ r^16 + P*r^4 + r^4/2 + α*r^4*(P+1)/2 := by linarith [hstep]
    _ = r^4*(r^12 + P + 1/2 + α*(P+1)/2) := by ring
    _ ≤ r^4*(P*(5/2+α)) := mul_le_mul_of_nonneg_left hin h4.le
    _ ≤ r^4*Pk := mul_le_mul_of_nonneg_left hPk h4.le
    _ = Pk*r^4 := by ring

private theorem rep_ev {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) (z : p.T) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X), IsProbabilityMeasure μ ∧
      (∀ f : X → ℝ, Measurable f ∧ Integrable f μ) ∧
      ∃ c : X → (JointName w.h → Configuration R.D.N),
        ∀ G : JointTest w.h R.D.N, w.ev z G = ∫ x, G (c x) ∂μ := by
  refine ⟨Outcome (Configuration R.D.N) (shapeOf (jointTree (w.times z))).1, inferInstance,
    spinLaw (SKSharp.Thermal.trialCompleted R.D w.ht.1) R.D.profile.val R.D.s
      (shapeOf (jointTree (w.times z))).1 (shapeOf (jointTree (w.times z))).2,
    spinLaw_probability _ _ _ _ _, ?_, fun σ o => readName _ σ (.inl o), fun G => rfl⟩
  intro f
  have := outcomeSingleton (S := Configuration R.D.N) (shapeOf (jointTree (w.times z))).1
  have := spinLaw_probability (SKSharp.Thermal.trialCompleted R.D w.ht.1) R.D.profile.val R.D.s
    (shapeOf (jointTree (w.times z))).1 (shapeOf (jointTree (w.times z))).2
  exact ⟨measurable_of_finite f, Integrable.of_finite⟩

private theorem site_at {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (j k : ℕ)
    (hr0 : 0 < R.r) (hr1 : R.r ≤ 1) (hH : 0 < R.H) (hA1 : 1 ≤ R.A) (hN : 0 < R.D.N)
    (hrN : R.r^5 = 1/(R.D.N:ℝ))
    (hα0 : 0 ≤ w.Q.alpha)
    (hPk : R.price j * (5/2 + w.Q.alpha) ≤ R.price k)
    (hcut : ∀ t, w.cut z t = w.poly z (fun i => SKUpper.clip R.L (w.cutSlot z i t)))
    (hinv : ∀ i t, |w.oldSlot z i t - w.cutSlot z i (w.rest t)| ≤ 2*R.r^4)
    (hmom : ∀ i, w.ev z (fun t => |w.oldSlot z i t|^R.tailOrder)
      ≤ (SKSharp.GrowthInput.num (p := p) R.tailOrder)^R.tailOrder)
    (hcoef : w.ev z (fun t => (w.full z t)^2) ≤ R.price j)
    (hraw : w.ev z (fun t => (w.full z t - w.unscreened z (w.rest t))^2) ≤ R.price j * R.r^8)
    (hS : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (u v : Fin w.h → X → ℝ),
      (∀ i, Measurable (u i) ∧ Measurable (v i)) →
      (∀ i x, |u i x| ≤ 8/R.r ∧ |u i x - v i x| ≤ 2*R.r^4) →
      (∀ i, (∫ x, |u i x|^R.tailOrder ∂μ) ≤ (SKSharp.GrowthInput.num (p := p) R.tailOrder)^R.tailOrder) →
      Integrable (fun x => (w.poly z (fun i => v i x) - w.screened z (fun i => v i x))^2) μ ∧
      (∫ x, (w.poly z (fun i => v i x) - w.screened z (fun i => v i x))^2 ∂μ) ≤ R.r^20) :
    w.ev z (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha/(R.D.N:ℝ)*|w.full z t|)
      ≤ R.price k * R.r^4 := by
  obtain ⟨X, instX, μ, hμ, hmeas, c, hc⟩ := rep_ev w z
  have hI : ∀ f : X → ℝ, Integrable f μ := fun f => (hmeas f).2
  have hslot : ∀ i τ, |w.oldSlot z i τ| ≤ 8 / R.r := fun i τ =>
    oldSlot_bound_aux w z hN hH hr0 hr1 hA1 i τ
  obtain ⟨-, hscr⟩ := hS X μ (fun i x => w.oldSlot z i (c x))
    (fun i x => w.cutSlot z i (w.rest (c x)))
    (fun i => ⟨(hmeas _).1, (hmeas _).1⟩)
    (fun i x => ⟨hslot i (c x), hinv i (c x)⟩)
    (fun i => by have h := hmom i; rw [hc] at h; exact h)
  have hpt : ∀ x, w.poly z (fun i => w.cutSlot z i (w.rest (c x)))
      - w.screened z (fun i => w.cutSlot z i (w.rest (c x)))
      = w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x)) := by
    intro x
    have h := hcut (w.rest (c x))
    show w.poly z (fun i => w.cutSlot z i (w.rest (c x)))
        - w.poly z (fun i => SKUpper.clip R.L (w.cutSlot z i (w.rest (c x))))
        = w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x))
    rw [h]
    rfl
  have hA : ∫ x, (w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x)))^2 ∂μ ≤ R.r^20 := by
    have e : (fun x => (w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x)))^2)
        = (fun x => (w.poly z (fun i => w.cutSlot z i (w.rest (c x)))
          - w.screened z (fun i => w.cutSlot z i (w.rest (c x))))^2) := by
      funext x; rw [hpt x]
    rw [e]; exact hscr
  have hB : ∫ x, (w.full z (c x) - w.unscreened z (w.rest (c x)))^2 ∂μ ≤ R.price j * R.r^8 := by
    rw [hc] at hraw; exact hraw
  have hF : ∫ x, (w.full z (c x))^2 ∂μ ≤ R.price j := by
    rw [hc] at hcoef; exact hcoef
  have hβeq : w.Q.alpha/(R.D.N:ℝ) = w.Q.alpha * R.r^5 := by rw [hrN]; ring
  have hβ0 : 0 ≤ w.Q.alpha * R.r^5 := mul_nonneg hα0 (by positivity)
  have hc4 : 0 < R.r^4 := pow_pos hr0 4
  have hKabs : ∀ x, |w.cut z (w.rest (c x)) - w.full z (c x)|
      = |(w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x)))
          + (w.full z (c x) - w.unscreened z (w.rest (c x)))| :=
    fun x => abs_eq_abs.2 (Or.inr (by ring))
  have hP1 : 1 ≤ R.price j := price_one_le R.m j
  rw [hβeq, hc]
  refine le_trans (int_bound μ hI (fun x => w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x)))
    (fun x => w.full z (c x) - w.unscreened z (w.rest (c x)))
    (fun x => w.full z (c x))
    (fun x => w.cut z (w.rest (c x)) - w.full z (c x))
    (R.r^4) (w.Q.alpha * R.r^5) hc4 hβ0 hKabs) ?_
  have ha : (∫ x, (w.unscreened z (w.rest (c x)) - w.cut z (w.rest (c x)))^2 ∂μ) / R.r^4
      ≤ R.r^16 := by
    rw [div_le_iff₀ hc4]
    calc _ ≤ R.r^20 := hA
      _ = R.r^16 * R.r^4 := by ring
  have hb : (∫ x, (w.full z (c x) - w.unscreened z (w.rest (c x)))^2 ∂μ) / R.r^4
      ≤ R.price j * R.r^4 := by
    rw [div_le_iff₀ hc4]
    calc _ ≤ R.price j * R.r^8 := hB
      _ = R.price j * R.r^4 * R.r^4 := by ring
  have hc' : w.Q.alpha * R.r^5 * ((∫ x, (w.full z (c x))^2 ∂μ) + 1) / 2
      ≤ w.Q.alpha * R.r^5 * (R.price j + 1) / 2 := by
    have := mul_le_mul_of_nonneg_left (show (∫ x, (w.full z (c x))^2 ∂μ) + 1 ≤ R.price j + 1 by
      linarith) hβ0
    linarith
  exact final_arith R.r (R.price j) (R.price k) w.Q.alpha _ hr0 hr1 hP1 hα0 hPk (by linarith)

public theorem GrowthSiteMass : SKSharp.GrowthSiteMassStatement := by
  unfold SKSharp.GrowthSiteMassStatement SKSharp.GrowthNext
  intro _ p j
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (5/2 + p.β^2) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (j + K)] with k hk
  refine Filter.Eventually.of_forall fun N R hF => ?_
  obtain ⟨hD, hS0, hRC0⟩ := hF
  obtain ⟨⟨⟨hsc, -⟩, ⟨hord, -⟩⟩, ⟨⟨hexp, -⟩, hinv, hslotM, hcoef⟩⟩ := hD
  obtain ⟨hN2, hDN, hβD, -, -, hr0, hr1, hA1, -, hH0, -⟩ := hsc
  obtain ⟨-, -, -, -, hT2, -, hroot⟩ := hord
  have hNpos : 0 < R.D.N := by rw [hDN]; omega
  have hrN : R.r^5 = 1/(R.D.N:ℝ) := radius_pow5 R.D.N hNpos
  have hle : ((2*R.tailOrder : ℕ) : ℝ) ≤ ((20*R.order + 2*R.tailOrder + 16384 : ℕ) : ℝ) :=
    Nat.cast_le.2 (by omega)
  have hTroot := le_trans hle hroot
  have hP1 : 1 ≤ R.price j := price_one_le R.m j
  have hPkgrow := price_grow R.m j k K hk
  intro w
  have hαeq : w.Q.alpha = incidentVariance R.D :=
    SKSharp.Heat.CompactRow.ofTrial_alpha R.D w.hn w.hN w.ht w.hc
  have hαb : 0 ≤ w.Q.alpha ∧ w.Q.alpha ≤ p.β^2 := by
    have h := alpha_bounds R.D w.ht hNpos
    rw [hβD] at h
    rw [hαeq]; exact h
  have hK1 : 5/2 + w.Q.alpha ≤ (2:ℝ)^K := by linarith [hK, hαb.2]
  have hPk : R.price j * (5/2 + w.Q.alpha) ≤ R.price k :=
    le_trans (mul_le_mul_of_nonneg_left hK1 (by linarith)) hPkgrow
  filter_upwards [hRC0 w, hS0 w, hslotM w, hcoef w] with z h1' h2' h3' h4'
  exact site_at w z j k hr0 hr1 hH0 hA1 hNpos hrN hαb.1 hPk
    ((hexp w z).2.2.1) ((hinv w z).2.2.2)
    (fun i => (h3' i R.tailOrder hT2 hTroot).1) h4'.2.1 h1' h2'

end

end SKSharp.Short.Proofs
