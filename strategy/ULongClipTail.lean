module
public import UShortTail
public import UNativeNearData
import all UShortTail
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private shell_telescopes from UShortTail
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP mcq)

theorem physicalClipTail_eq_shells (D : Trial) {H : ℝ} {n : ℕ}
    (hEnd : 1 ≤ (H/2)*(2:ℝ)^n) (q : Level) :
    clipTailAt D H q = ∑ k ∈ Finset.range n, physicalSquareShellAt D ((H/2)*(2:ℝ)^k) q := by
  let h := H/2
  let f (k : ℕ) (z : Sample D) := if h*(2:ℝ)^k < |centeredSelf D q z| ∧
      |centeredSelf D q z| ≤ 2*(h*(2:ℝ)^k) then centeredSelf D q z^2 else 0
  have hInt (k : ℕ) : Integrable (f k) (physicalLaw D) := by
    have hm := mcq D q
    refine intP D ((hm.pow_const 2).ite
      ((measurableSet_lt measurable_const hm.abs).inter (measurableSet_le hm.abs measurable_const))
      measurable_const) 1 (fun z => ?_)
    unfold f
    split_ifs
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z)
    · simp
  have he (z : Sample D) :
      (if h < |centeredSelf D q z| then centeredSelf D q z^2 else 0) =
        ∑ k ∈ Finset.range n, f k z := by
    have hNo : ¬h*(2:ℝ)^n < |centeredSelf D q z| :=
      not_lt_of_ge ((actualCenteredSelf_abs_le D q z).trans hEnd)
    conv_lhs => rw [shell_telescopes (centeredSelf D q z) h n]
    simp only [hNo, ↓reduceIte,add_zero]
    rfl
  calc
    clipTailAt D H q = ∫ z, (∑ k ∈ Finset.range n, f k z) ∂physicalLaw D :=
      integral_congr_ae (.of_forall he)
    _ = _ := integral_finsetSum _ fun k _ => hInt k

private theorem physicalFree_univ_le (D : Trial) : freeMeasure D univ ≤ 1 := by
  rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)

theorem physicalShell_log_arg {n : ℕ} {β m u M v C : ℝ}
    (hm : 0 ≤ m ∧ m ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (hM : 0 ≤ M ∧ M ≤ (n:ℝ)*β^2)
    (hv : 0 ≤ v ∧ v ≤ 1) (hC : 1 ≤ C) :
    Real.log (1+m*u^2*(M*v)/(16*C)) ≤ (1+Real.log (1+β^2))*logSize n := by
  have hNum : m*u^2*(M*v) ≤ (n:ℝ)*β^2 := by
    exact (mul_le_of_le_one_left (mul_nonneg hM.1 hv.1)
        ((mul_le_of_le_one_right hm.1 (pow_le_one₀ hu.1 hu.2 : u^2 ≤ 1)).trans hm.2)).trans
      ((mul_le_of_le_one_right hM.1 hv.2).trans hM.2)
  have hArg : 1+m*u^2*(M*v)/(16*C) ≤ ((n:ℝ)+2)*(1+β^2) := by
    have hSmall : m*u^2*(M*v)/(16*C) ≤ ((n:ℝ)*β^2) :=
      (div_le_self (by positivity [hm.1,hM.1,hv.1]) (by linarith)).trans hNum
    nlinarith only [hSmall,sq_nonneg β,show (0:ℝ) ≤ n from Nat.cast_nonneg n]
  refine (Real.log_le_log (by positivity [hm.1,hM.1,hv.1]) hArg).trans ?_
  rw [Real.log_mul (by positivity : (n:ℝ)+2 ≠ 0) (by positivity : 1+β^2 ≠ 0),
      logSize,add_comm (2:ℝ)]
  have h1 : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have h2 : 0 ≤ Real.log (1+β^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  nlinarith only [mul_nonneg h1 h2]

set_option maxHeartbeats 1400000 in
theorem long_clip_tail_price (D : Trial) (hTrial : MomentTrial D)
    (η : Measure Level) (i : ℕ) (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    {H C : ℝ} (hH : 0 < H) (hC : 0 ≤ C) (hρ : D.ρ ≤ 1)
    (hV : bandValue D.s i ≤ 1)
    (hRange : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ C*bandValue D.s i) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ
    let n := ⌈Real.logb 2 (2/H)⌉₊
    let cβ := 256*(1+Real.log (1+D.β^2))
    (∫ q, clipTailAt D H q ∂η) ≤
       cβ*logSize D.N*((n:ℝ)/(M*v)+8*C/(M*H)) := by
  intro v M n cβ
  let h := H/2
  let u (k : ℕ) := h*(2:ℝ)^k
  have hh : 0 < h := half_pos hH
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hTrial.2.2.1)
  have hMu : M ≤ (D.N:ℝ)*D.β^2 := by
    unfold M clockMass fieldSpeed
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg D.β) hρ)
      (Nat.cast_nonneg _))
  have hEnd : 1 ≤ u n := by
    have he : (1:ℝ)/h = 2/H := by unfold h; field_simp
    apply (div_le_iff₀ hh).mp ?_ |>.trans_eq (mul_comm _ _)
    rw [he,← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact Nat.le_ceil _
  have hU (k : ℕ) : 0 < u k := by unfold u; positivity
  have hUb (k : ℕ) (hk : k < n) : u k ≤ 1 := by
    have he : 2/H = 1/h := by unfold h; field_simp
    have hlt := Nat.lt_ceil.mp hk
    rw [he,Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity),Real.rpow_natCast] at hlt
    exact (mul_comm _ _).le.trans ((lt_div_iff₀ hh).mp hlt).le
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans Measure.restrict_le_self)
  have hm : η.real univ ≤ 1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (((hη.trans Measure.restrict_le_self) univ).trans (physicalFree_univ_le D))
  let f := fun k => physicalSquareShellAt D (u k)
  have hI (k : ℕ) : Integrable (f k) η := by
    refine Integrable.of_bound (physicalSquareShellAt_measurable D (u k)).aestronglyMeasurable (8*(u k)^2)
      (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (physicalSquareShellAt_bounds D _ (hU k).le q).1]
    exact (physicalSquareShellAt_bounds D _ (hU k).le q).2
  have hCoef : 0 ≤ cβ*logSize D.N := by
    unfold cβ
    positivity [Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg D.β) : 1 ≤ 1+D.β^2),upperLogSize_ge_one D.N]
  have hShell (k : ℕ) (hk : k ∈ Finset.range n) :
      (∫ q, f k q ∂η) ≤ cβ*logSize D.N*(1/(M*v)+2*C/(M*u k)) := by
    let count := 1+2*(C*v)/u k
    have hCount : 1 ≤ count := le_add_of_nonneg_right (by positivity)
    have hp := physicalSquareShell_on_range D hTrial i η hη (hU k) (mul_nonneg hC hv.le) hRange
    have hp' := physicalShell_log_arg (n:=D.N) ⟨measureReal_nonneg,hm⟩
      ⟨(hU k).le,hUb k (Finset.mem_range.mp hk)⟩ ⟨hM.le,hMu⟩ ⟨hv.le,hV⟩ hCount
    exact hp.trans ((mul_le_mul_of_nonneg_left hp' (show 0 ≤ 256*count/(M*v) by positivity [hCount])).trans_eq
      (by unfold cβ count; field_simp [hM.ne',hv.ne',(hU k).ne']))
  have hGeom : (∑ k ∈ Finset.range n, (1/2:ℝ)^k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    have hb : 0 ≤ (1/2:ℝ)^n := by positivity
    rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg_eq_neg_div]
    apply neg_le.mp
    exact (le_div_iff₀ (by norm_num : 0 < (1/2:ℝ))).2 (by linarith only [hb])
  have hSum : (∑ k ∈ Finset.range n, 2*C/(M*u k)) ≤ 8*C/(M*H) := by
    have he (k : ℕ) : 2*C/(M*u k) = (4*C/(M*H))*(1/2:ℝ)^k := by
      unfold u h
      rw [div_pow,one_pow]
      field_simp [hM.ne',hH.ne',show (2:ℝ)^k ≠ 0 by positivity]; ring
    simp_rw [he]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hGeom (by positivity)).trans_eq (by ring)
  simp_rw [physicalClipTail_eq_shells D hEnd]
  rw [integral_finsetSum _ (fun k _ => hI k)]
  refine (Finset.sum_le_sum hShell).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hCoef
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_eq_mul_inv (n:ℝ)]
  simpa only [div_eq_mul_inv,one_div,one_mul] using add_le_add_right hSum ((n:ℝ)/(M*v))

end
end SKSharp.UpperFlank
