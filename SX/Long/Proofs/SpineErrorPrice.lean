module
public import SX.Long.Statements.Spine

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper
open scoped Classical ENNReal

private theorem free_real_le_one (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  have h1 : (0:ℝ) ≤ 1 - D.s := by linarith [D.floorRange.2]
  rw [measureReal_def, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal h1]
  linarith [D.floorRange.1]

private theorem pi_real_le_one {ι : Type} [Fintype ι] (D : Trial) :
    (Measure.pi fun _ : ι => freeMeasure D).real univ ≤ 1 := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  apply Finset.prod_le_one₀
  · intro i _
    exact ENNReal.toReal_nonneg
  · intro i _
    exact free_real_le_one D

private theorem aux_finite (d : Row) (r : Spine.Rte) : IsFiniteMeasure (Spine.auxLaw d r) := by
  unfold Spine.auxLaw
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  infer_instance

private theorem aux_sfinite (d : Row) (r : Spine.Rte) : SFinite (Spine.auxLaw d r) := by
  unfold Spine.auxLaw
  have : IsFiniteMeasure (freeMeasure d.D) := by unfold freeMeasure; infer_instance
  infer_instance

private theorem aux_real_le_one (d : Row) (r : Spine.Rte) : (Spine.auxLaw d r).real univ ≤ 1 :=
  pi_real_le_one d.D

private theorem abs_integral_le_of_ae {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] (hP : P.real univ ≤ 1) (g : α → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂P, |g x| ≤ C) : |∫ x, g x ∂P| ≤ C := by
  have h' : ∀ᵐ x ∂P, ‖g x‖ ≤ C := by
    filter_upwards [h] with x hx
    rwa [Real.norm_eq_abs]
  have h1 := norm_integral_le_of_norm_le_const h'
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_of_le_one_right hC hP)

private theorem paid_of_ae_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p f : α → ℝ) {K T : ℝ} (hK : 0 ≤ K) (hp : Integrable p μ)
    (hf : Integrable (fun x => |f x|) μ) (hT : ∫ x, |f x| ∂μ ≤ T)
    (hb : ∀ᵐ x ∂μ, |p x| ≤ K * |f x|) :
    Integrable p μ ∧ ∫ x, |p x| ∂μ ≤ K * T := by
  refine ⟨hp, ?_⟩
  have h1 : ∫ x, |p x| ∂μ ≤ ∫ x, K * |f x| ∂μ :=
    integral_mono_ae hp.abs (hf.const_mul K) hb
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hT hK)

private theorem loss_nonneg' (d : Row) (hD : Spine.Data d) (b : Bool) (z : LongList) :
    0 ≤ Spine.loss d b z := by
  have hH : 0 < d.H := hD.pos.1
  have hHB : d.H ≤ d.B := hD.pos.2.1
  have hB : 0 ≤ d.B := by linarith
  unfold Spine.loss
  apply mul_nonneg (by norm_num)
  split_ifs
  · exact add_nonneg (mul_nonneg hB (Real.sqrt_nonneg _))
      (mul_nonneg hH.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  · exact Real.sqrt_nonneg _

private theorem scale_nonneg' (d : Row) (hD : Spine.Data d) (b : Bool) : 0 ≤ Spine.scale d b := by
  have hH : 0 < d.H := hD.pos.1
  have hM : 0 < d.M := hD.pos.2.2.2.1
  unfold Spine.scale
  split_ifs
  · exact le_trans (div_nonneg hH.le hM.le) hD.rest
  · exact div_nonneg zero_le_one hM.le

private theorem final_ineq (t s : ℝ) (ht : 16 ≤ t) (hs : 0 ≤ s) :
    2 * t ^ 2 * (t ^ 5 * s) ≤ t ^ 8 * s := by
  have ht0 : 0 ≤ t := by linarith
  have h7 : 2 * t ^ 7 ≤ t ^ 8 := by
    have := mul_nonneg (show (0:ℝ) ≤ t - 2 by linarith) (pow_nonneg ht0 7)
    nlinarith
  calc 2 * t ^ 2 * (t ^ 5 * s) = (2 * t ^ 7) * s := by ring
    _ ≤ t ^ 8 * s := mul_le_mul_of_nonneg_right h7 hs

private theorem piece_old_bound (d : Row) (hD : Spine.Data d) (t : ℝ) (ht : 16 ≤ t)
    (b : Bool) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) (r : Spine.Rte) (hr : r ∈ Spine.panels)
    (hold : Spine.old r) (j : Spine.Stage) (hj : Spine.Err j) (z : LongList)
    (hz : Spine.Good d z) (hOG : Spine.OldGate d t) (hOP : Spine.OldPair d) :
    |Spine.piece d b h r j z| ≤
      2 * t ^ 2 * |(d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z| := by
  have hv : 0 < d.v := hD.pos.2.2.2.2.1
  have hM : 0 < d.M := hD.pos.2.2.2.1
  have hloss : 0 ≤ Spine.loss d b z := loss_nonneg' d hD b z
  have htau : 0 ≤ Spine.tau d z.2 := Real.sqrt_nonneg _
  have hc : 0 ≤ 1 / Real.sqrt d.M := by positivity
  have hA : ∀ᵐ u ∂Spine.auxLaw d r,
      |Spine.slice d b h r u j z| ≤ t * d.v * Spine.tau d z.2 * Spine.loss d b z := by
    filter_upwards [hOG b h hh r hr hold z hz, hOP b h hh r hr hold j hj z hz] with u h1 h2
    calc |Spine.slice d b h r u j z|
        ≤ |Spine.weight d b h r u z z.2| * Spine.tau d z.2 * Spine.loss d b z := h2
      _ ≤ t * d.v * Spine.tau d z.2 * Spine.loss d b z := by
          apply mul_le_mul_of_nonneg_right _ hloss
          exact mul_le_mul_of_nonneg_right h1 htau
  have hX : 0 ≤ t * d.v * Spine.tau d z.2 * Spine.loss d b z :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hv.le) htau) hloss
  have := aux_finite d r
  have hint : |Spine.piece d b h r j z| ≤ t * d.v * Spine.tau d z.2 * Spine.loss d b z :=
    abs_integral_le_of_ae (Spine.auxLaw d r) (aux_real_le_one d r)
      (fun u => Spine.slice d b h r u j z) hX hA
  have hfnn : 0 ≤ (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z :=
    mul_nonneg (add_nonneg (mul_nonneg hv.le htau) hc) hloss
  rw [abs_of_nonneg hfnn]
  have ht2 : t ≤ 2 * t ^ 2 := by nlinarith
  have hsplit : (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z
      = d.v * Spine.tau d z.2 * Spine.loss d b z + 1 / Real.sqrt d.M * Spine.loss d b z := by
    ring
  have hcl : 0 ≤ 1 / Real.sqrt d.M * Spine.loss d b z := mul_nonneg hc hloss
  have hY : d.v * Spine.tau d z.2 * Spine.loss d b z
      ≤ (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z := by
    rw [hsplit]; linarith
  have hX' : 0 ≤ d.v * Spine.tau d z.2 * Spine.loss d b z :=
    mul_nonneg (mul_nonneg hv.le htau) hloss
  calc |Spine.piece d b h r j z|
      ≤ t * d.v * Spine.tau d z.2 * Spine.loss d b z := hint
    _ = t * (d.v * Spine.tau d z.2 * Spine.loss d b z) := by ring
    _ ≤ 2 * t ^ 2 * (d.v * Spine.tau d z.2 * Spine.loss d b z) :=
        mul_le_mul_of_nonneg_right ht2 hX'
    _ ≤ 2 * t ^ 2 * ((d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z) :=
        mul_le_mul_of_nonneg_left hY (by positivity)

private theorem piece_fresh_bound (d : Row) (hD : Spine.Data d) (t : ℝ) (ht : 16 ≤ t)
    (hTP : Spine.TrackPriceStatement) (hE : Spine.Energy d t) (hR : Spine.Regular d)
    (hW : Spine.Windows d t) (j : Spine.Stage) (hTr : Spine.Tracks d j)
    (b : Bool) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) (r : Spine.Rte) (hr : r ∈ Spine.panels)
    (hold : ¬ Spine.old r) (z : LongList) (hz : Spine.Good d z) :
    |Spine.piece d b h r j z| ≤
      2 * t ^ 2 * |(d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z| := by
  unfold Spine.Regular at hR
  have hv : 0 < d.v := hD.pos.2.2.2.2.1
  have hM : 0 < d.M := hD.pos.2.2.2.1
  have hloss : 0 ≤ Spine.loss d b z := loss_nonneg' d hD b z
  have htau : 0 ≤ Spine.tau d z.2 := Real.sqrt_nonneg _
  have hc : 0 ≤ 1 / Real.sqrt d.M := by positivity
  have hsq : 0 ≤ Real.sqrt d.M := Real.sqrt_nonneg _
  have hA : ∀ᵐ u ∂Spine.auxLaw d r,
      |Spine.slice d b h r u j z| ≤ 2 * t ^ 2 * Spine.loss d b z / Real.sqrt d.M := by
    filter_upwards [hW b h hh r hr hold, hTr b h hh r hr hold z hz] with u hwu htr
    obtain ⟨hmeas, l, u', a, -, -, -, hab, -, hcind⟩ := hwu
    have hmz : Measurable (Spine.weight d b h r u z) :=
      Measurable.of_uncurry_left hmeas (x := z)
    have hc' : ∀ᵐ y ∂freeMeasure d.D, |Spine.weight d b h r u z y| ≤ t := by
      have ht0 : (0:ℝ) ≤ t := by linarith
      filter_upwards [hcind z hz] with y hy
      rw [hy]
      by_cases hyI : y ∈ Icc (l z) (u' z)
      · simp only [Set.indicator_apply, hyI, ↓reduceIte]
        exact hab z y
      · simp [hyI, ht0]
    have hint : Integrable (Spine.integrand d b h r u j z) (freeMeasure d.D) :=
      (hR.1 b h hh r hr j).1 u z
    have key := hTP d t hD ht hE (Spine.loss d b z) hloss (Spine.weight d b h r u z)
      (Spine.integrand d b h r u j z) hmz hc' hint htr
    simp only [Spine.slice, hold, ↓reduceIte]
    exact key
  have hC : 0 ≤ 2 * t ^ 2 * Spine.loss d b z / Real.sqrt d.M :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg t)) hloss) hsq
  have := aux_finite d r
  have hpc : |Spine.piece d b h r j z| ≤ 2 * t ^ 2 * Spine.loss d b z / Real.sqrt d.M :=
    abs_integral_le_of_ae (Spine.auxLaw d r) (aux_real_le_one d r)
      (fun u => Spine.slice d b h r u j z) hC hA
  have hc1 : Spine.loss d b z / Real.sqrt d.M
      ≤ (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z := by
    rw [div_eq_mul_one_div, mul_comm (Spine.loss d b z) (1 / Real.sqrt d.M)]
    have hsplit : (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z
        = d.v * Spine.tau d z.2 * Spine.loss d b z + 1 / Real.sqrt d.M * Spine.loss d b z := by
      ring
    rw [hsplit]
    have : 0 ≤ d.v * Spine.tau d z.2 * Spine.loss d b z :=
      mul_nonneg (mul_nonneg hv.le htau) hloss
    linarith
  have hfnn : 0 ≤ (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z :=
    mul_nonneg (add_nonneg (mul_nonneg hv.le htau) hc) hloss
  rw [abs_of_nonneg hfnn]
  have hC2 : 2 * t ^ 2 * Spine.loss d b z / Real.sqrt d.M
      ≤ 2 * t ^ 2 * ((d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc1 (by positivity)
  exact hpc.trans hC2

private theorem piece_bound (d : Row) (hD : Spine.Data d) (t : ℝ) (ht : 16 ≤ t)
    (hTP : Spine.TrackPriceStatement) (hE : Spine.Energy d t) (hR : Spine.Regular d)
    (hOG : Spine.OldGate d t) (hOP : Spine.OldPair d) (hW : Spine.Windows d t)
    (hTc : Spine.Tracks d .currentError) (hTcl : Spine.Tracks d .clipError)
    (b : Bool) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) (r : Spine.Rte) (hr : r ∈ Spine.panels)
    (j : Spine.Stage) (hj : Spine.Err j) (z : LongList) (hz : Spine.Good d z) :
    |Spine.piece d b h r j z| ≤
      2 * t ^ 2 * |(d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z| := by
  have hTr : Spine.Tracks d j := by
    rcases hj with rfl | rfl
    · exact hTc
    · exact hTcl
  by_cases hold : Spine.old r
  · exact piece_old_bound d hD t ht b h hh r hr hold j hj z hz hOG hOP
  · exact piece_fresh_bound d hD t ht hTP hE hR hW j hTr b h hh r hr hold z hz

public theorem SpineErrorPrice : SKSharp.Long.Spine.ErrorPriceStatement := by
  unfold SKSharp.Long.Spine.ErrorPriceStatement
  intro hTP d t hD hB hR hL hOG hOP hW hE hTc hTcl
  unfold SKSharp.Long.Spine.ErrorPrice
  intro b h hh r hr j hj s
  have ht : (16:ℝ) ≤ t := by
    unfold SKSharp.Long.Spine.Band at hB
    exact hB.2.1
  have hL' : SKSharp.Long.Paid (Spine.law d s)
      (fun z => (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z)
      (t ^ 5 * Spine.scale d b) := (hL s b).1
  obtain ⟨hpf, hpb⟩ := hL'
  have hgood : ∀ᵐ z ∂Spine.law d s, Spine.Good d z := (hD.bounds s).2.2.2.2.2
  have hb : ∀ᵐ z ∂Spine.law d s, |Spine.piece d b h r j z| ≤
      2 * t ^ 2 * |(d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z| := by
    filter_upwards [hgood] with z hz
    exact piece_bound d hD t ht hTP hE hR hOG hOP hW hTc hTcl b h hh r hr j hj z hz
  have := (hD.bounds s).1
  have := aux_sfinite d r
  have hRr := hR
  unfold SKSharp.Long.Spine.Regular at hRr
  have hp : Integrable (Spine.piece d b h r j) (Spine.law d s) :=
    ((hRr.1 b h hh r hr j).2.2.2 s).swap.integral_prod_left
  have hbound := paid_of_ae_bound (Spine.law d s) (Spine.piece d b h r j)
    (fun z => (d.v * Spine.tau d z.2 + 1 / Real.sqrt d.M) * Spine.loss d b z)
    (K := 2 * t ^ 2) (T := t ^ 5 * Spine.scale d b) (by positivity) hp hpf.abs hpb hb
  unfold SKSharp.Long.Paid
  refine ⟨hbound.1, ?_⟩
  exact hbound.2.trans (final_ineq t (Spine.scale d b) ht (scale_nonneg' d hD b))

end SKSharp.Long.Proofs
