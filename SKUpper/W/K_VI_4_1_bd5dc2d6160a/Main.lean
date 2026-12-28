module
public import SKUpper.Statements.VI.ScalarNativePremises
public import SKUpper.Native.Scalar
public import SKUpper.Statements.VI.PositiveMultiplierExcessParts
import FRSB.BackwardsConstantTime
import Paper.ParisiGridCDF
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
open Set Filter MeasureTheory Paper FRSB
open scoped Topology BigOperators ContDiff

namespace SKUpper

private abbrev Jets := ℕ → ℝ → ℝ → ℝ
private abbrev clockInterval := Icc (0 : ℝ) 1
private abbrev JointContinuous (u : Jets) :=
  ∀ j, Continuous (fun p : ℝ × ℝ => u j p.1 p.2)
private abbrev SpatialJets (u : Jets) :=
  ∀ j q, q ∈ clockInterval → ∀ x, HasDerivAt (u j q) (u (j+1) q x) x
private abbrev RightTimeJets (u ut : Jets) :=
  ∀ j q, q ∈ Ico (0 : ℝ) 1 → ∀ x,
    HasDerivWithinAt (fun t => u j t x) (ut j q x) (Ici q) q

private theorem right_deriv_nonpos {f : ℝ → ℝ} {q d : ℝ}
    (hd : HasDerivWithinAt f d (Ici q) q) (hm : IsLocalMaxOn f (Ici q) q) :
    d ≤ 0 := by
  have he : (1 : ℝ) ∈ posTangentConeAt (Ici q) q := by
    rw [one_mem_posTangentConeAt_iff_mem_closure]
    rw [inter_eq_left.mpr Ioi_subset_Ici_self, closure_Ioi]
    exact le_rfl
  simpa using hm.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt he

private theorem jet_comparison (u ut : Jets) (J : ℕ) (c K : ℝ)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (b : ℝ → ℝ → ℝ) (H : ℝ → ℝ)
    (hH : Continuous H) (hH0 : ∀ q ∈ clockInterval, 0 ≤ H q)
    (hu : JointContinuous u) (hx : SpatialJets u) (ht : RightTimeJets u ut)
    (hub : ∃ M, 0 ≤ M ∧ ∀ j ≤ J, ∀ q ∈ clockInterval, ∀ x, |u j q x| ≤ M)
    (hb : ∀ q ∈ Ico (0 : ℝ) 1, ∀ x, |b q x| ≤ K)
    (he : ∀ j ≤ J, ∀ x, u j 1 x = 0)
    (hpde : ∀ j ≤ J, ∀ q ∈ Ico (0 : ℝ) 1, ∀ x A,
      (∀ i ≤ J, |u i q x| ≤ A) →
      |ut j q x + c * u (j+2) q x + b q x * u (j+1) q x| ≤ K * A + H q) :
    ∀ j ≤ J, ∀ q ∈ clockInterval, ∀ x,
      |u j q x| ≤ Real.exp K * ∫ r in q..1, H r := by
  classical
  let E := fun q : ℝ => Real.exp (K*q)
  let B := fun q : ℝ => ∫ r in q..1, E r * H r
  let L := 2*c + K + 1
  let F := fun q : ℝ => Real.exp (L*(1-q))
  have hE : ∀ q, 0 < E q := fun _ => Real.exp_pos _
  have hF : ∀ q, 0 < F q := fun _ => Real.exp_pos _
  have hEc : Continuous E := by dsimp [E]; fun_prop
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hFi (q : ℝ) (hq : q ≤ 1) : 1 ≤ F q :=
    Real.one_le_exp (mul_nonneg hL (sub_nonneg.mpr hq))
  have hBi : ∀ q ∈ clockInterval, 0 ≤ B q := fun q hq =>
    intervalIntegral.integral_nonneg hq.2 (fun r hr =>
      mul_nonneg (hE r).le (hH0 r ⟨hq.1.trans hr.1, hr.2⟩))
  have hI := hEc.mul hH
  have hBd (q : ℝ) : HasDerivAt B (-(E q * H q)) q :=
    intervalIntegral.integral_hasDerivAt_left
      (hI.intervalIntegrable q 1) hI.stronglyMeasurable.stronglyMeasurableAtFilter
      hI.continuousAt
  have hBc : Continuous B := continuous_iff_continuousAt.mpr (fun q => (hBd q).continuousAt)
  have hEd (q : ℝ) : HasDerivAt E (K * E q) q := by
    simpa [E, mul_comm] using ((hasDerivAt_id q).const_mul K).exp
  have hFd (q : ℝ) : HasDerivAt F (-L * F q) q := by
    simpa [F, mul_comm, mul_neg] using
      (((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).const_mul L).exp
  have hbound : ∀ j ≤ J, ∀ q ∈ clockInterval, ∀ x, E q * |u j q x| ≤ B q := by
    intro j hj q hq x
    by_contra! hn
    obtain ⟨M, hM, hMbound⟩ := hub
    let ε := (E q * |u j q x| - B q) / (2 * (F q * (1+x^2)))
    have hε : 0 < ε := by dsimp [ε]; positivity
    let R := max |x| 1 + Real.exp K * M / ε + 1
    have hRterm : 0 ≤ Real.exp K * M / ε := by positivity
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [le_max_right |x| 1]
    have hRx : |x| < R := by dsimp [R]; linarith [le_max_left |x| 1]
    have hR : 0 < R := by linarith
    have hRg : Real.exp K * M < ε * R := by
      have hh : Real.exp K * M / ε < R := by
        dsimp [R]; linarith [le_max_right |x| 1]
      exact (div_lt_iff₀ hε).mp hh |>.trans_eq (mul_comm R ε)
    let box := clockInterval ×ˢ Icc (-R) R
    let W := fun j (p : ℝ × ℝ) =>
      E p.1 * |u j p.1 p.2| - B p.1 - ε * F p.1 * (1+p.2^2)
    have hWc (i : ℕ) : Continuous (W i) := by
      dsimp only [W]
      exact ((hEc.comp continuous_fst).mul (hu i).abs |>.sub
        (hBc.comp continuous_fst)).sub
        ((continuous_const.mul (hFc.comp continuous_fst)).mul (by fun_prop))
    have hp : (q,x) ∈ box := ⟨hq, (abs_le.mp hRx.le)⟩
    have hpositive : 0 < W j (q,x) := by
      change 0 < E q * |u j q x| - B q - ε * F q * (1+x^2)
      have hz : F q * (1+x^2) ≠ 0 := by positivity
      have hεeq : ε * (F q * (1+x^2)) = (E q * |u j q x| - B q) / 2 := by
        dsimp [ε]
        field_simp [(hF q).ne']
      linarith only [hεeq, hn]
    have hmax (i : ℕ) : ∃ z ∈ box, IsMaxOn (W i) box z :=
      (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(q,x), hp⟩ (hWc i).continuousOn
    choose z hz hm using hmax
    obtain ⟨i, hi, hiMax⟩ := Finset.exists_max_image (Finset.range (J+1))
      (fun i => W i (z i)) ⟨j, Finset.mem_range.mpr (by omega)⟩
    have hiJ : i ≤ J := by have := Finset.mem_range.mp hi; omega
    have Hmax (k : ℕ) (hk : k ≤ J) (p : ℝ × ℝ) (hp : p ∈ box) :
        W k p ≤ W i (z i) :=
      (hm k hp).trans (hiMax k (Finset.mem_range.mpr (by omega)))
    rcases hzi : z i with ⟨t,y⟩
    have hz' : (t,y) ∈ box := by simpa only [hzi] using hz i
    have hzpos : 0 < W i (t,y) := hpositive.trans_le (by simpa only [hzi] using Hmax j hj (q,x) hp)
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne hz'.1.2 (fun ht1 => ?_)
      have h := hzpos
      rw [ht1] at h
      have hz0 : 0 ≤ ε * F 1 * (1+y^2) := by positivity
      exact (not_lt_of_ge hz0) (by
        simpa only [W, he i hiJ y, abs_zero, mul_zero, B, intervalIntegral.integral_same,
          sub_zero, zero_sub, neg_pos] using h)
    have hyR : |y| < R := by
      refine lt_of_le_of_ne (abs_le.mpr hz'.2) (fun hy => ?_)
      have hbig : E t * |u i t y| ≤ Real.exp K * M :=
        mul_le_mul (show E t ≤ Real.exp K from
          Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hz'.1.2))
          (hMbound i hiJ t hz'.1 y) (abs_nonneg _) (Real.exp_pos _).le
      have hsq : y^2 = R^2 := by rw [← sq_abs, hy]
      have hbar : ε * R ≤ ε * F t * (1+y^2) := by
        rw [hsq]
        have hh : R ≤ 1+R^2 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
        calc
          ε * R ≤ ε * (1+R^2) := mul_le_mul_of_nonneg_left hh hε.le
          _ ≤ ε * F t * (1+R^2) :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right hε.le (hFi t hz'.1.2)) (by positivity)
      have hbb := hBi t hz'.1
      dsimp only [W] at hzpos
      linarith
    let s : ℝ := if 0 ≤ u i t y then 1 else -1
    have hs (v : ℝ) : s*v ≤ |v| := by
      dsimp [s]
      split <;> simp only [one_mul, neg_mul] <;> first | exact le_abs_self _ | exact neg_le_abs _
    have hsEq : s * u i t y = |u i t y| := by
      dsimp [s]
      split <;> rename_i h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hall (k : ℕ) (hk : k ≤ J) : |u k t y| ≤ |u i t y| := by
      apply le_of_mul_le_mul_left _ (hE t)
      have h := Hmax k hk (t,y) hz'
      have hh : W k (t,y) ≤ W i (t,y) := by simpa only [hzi] using h
      dsimp only [W] at hh
      linarith
    let V := fun p : ℝ × ℝ =>
      E p.1 * (s * u i p.1 p.2) - B p.1 - ε * F p.1 * (1+p.2^2)
    have hVle (p : ℝ × ℝ) (hp : p ∈ box) : V p ≤ V (t,y) := by
      have hh := Hmax i hiJ p hp
      have hh' : W i p ≤ W i (t,y) := by simpa only [hzi] using hh
      refine (le_trans ?_ hh').trans_eq ?_
      · dsimp only [V, W]
        gcongr
        exact hs _
      · simp only [W, V, hsEq]
    have htm : IsLocalMaxOn (fun r => V (r,y)) (Ici t) t := by
      filter_upwards [self_mem_nhdsWithin,
        (show ∀ᶠ r in 𝓝 t, r < 1 from Iio_mem_nhds ht1).filter_mono nhdsWithin_le_nhds] with r hr hr1
      exact hVle _ ⟨⟨hz'.1.1.trans hr, hr1.le⟩,hz'.2⟩
    have hxm : IsLocalMax (fun v => V (t,v)) y := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hyR).1 (abs_lt.mp hyR).2] with v hv
      exact hVle _ ⟨hz'.1, ⟨hv.1.le,hv.2.le⟩⟩
    have htd : HasDerivWithinAt (fun r => V (r,y))
        (E t * (s * ut i t y) + K * E t * (s*u i t y) + E t * H t +
          L * (ε * F t * (1+y^2))) (Ici t) t := by
      convert (((hEd t).hasDerivWithinAt.mul
        ((ht i t ⟨hz'.1.1,ht1⟩ y).const_mul s)).sub (hBd t).hasDerivWithinAt).sub
          (((hFd t).hasDerivWithinAt.const_mul ε).mul_const (1+y^2)) using 1
      ring
    have hxd (v : ℝ) : HasDerivAt (fun v => V (t,v))
        (E t * (s*u (i+1) t v) - ε * F t * (2*v)) v := by
      convert (((hx i t hz'.1 v).const_mul s |>.const_mul (E t)).sub
        (hasDerivAt_const v (B t))).sub
          ((((hasDerivAt_id v).pow 2).const_add 1).const_mul (ε * F t)) using 1 <;>
        first | rfl | norm_num [id_eq]
    have hxxd : deriv (deriv (fun v => V (t,v))) y =
        E t * (s*u (i+2) t y) - ε * F t * 2 := by
      rw [show deriv (fun v => V (t,v)) = _ from funext (fun v => (hxd v).deriv)]
      exact (((hx (i+1) t hz'.1 y).const_mul s |>.const_mul (E t)).sub
        (((hasDerivAt_id y).const_mul 2).const_mul (ε * F t))).deriv.trans (by ring)
    have htn := right_deriv_nonpos htd htm
    have hxn := (hxd y).deriv.symm.trans hxm.deriv_eq_zero
    have hxxn := Paper.localMax_second_deriv_nonpos hxm (hxd y).continuousAt
    rw [hxxd] at hxxn
    let D := ut i t y + c * u (i+2) t y + b t y * u (i+1) t y
    have hD : |D| ≤ K * |u i t y| + H t := hpde i hiJ t ⟨hz'.1.1,ht1⟩ y _ hall
    have hSD : -(K * |u i t y| + H t) ≤ s * D := by
      have hd := neg_le_abs D
      have he := le_abs_self D
      dsimp [s]
      split <;> simp only [one_mul, neg_mul] <;> linarith
    have hposBarrier : 0 < ε * F t * (L*(1+y^2) - 2*c - 2*b t y*y) := by
      apply mul_pos (mul_pos hε (hF t))
      have hb' := hb t ⟨hz'.1.1,ht1⟩ y
      have hby : b t y * y ≤ K * |y| := by
        calc
          _ ≤ |b t y * y| := le_abs_self _
          _ = |b t y| * |y| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
      have hyy : 2 * |y| ≤ 1+y^2 := by nlinarith [sq_nonneg (|y|-1), sq_abs y]
      have hKyy := mul_le_mul_of_nonneg_left hyy hK
      dsimp only [L]
      nlinarith [sq_nonneg y, mul_nonneg hc (sq_nonneg y)]
    have hcxx := mul_nonpos_of_nonneg_of_nonpos hc hxxn
    have hsum := add_nonpos htn hcxx
    have hb0 := congrArg (fun z : ℝ => b t y * z) hxn
    have hsd := mul_le_mul_of_nonneg_left hSD (hE t).le
    simp only [mul_zero] at hb0
    rw [← hsEq] at hsd
    dsimp only [D] at hsd
    nlinarith only [hsum, hb0, hsd, hposBarrier]
  intro j hj q hq x
  have hh := hbound j hj q hq x
  calc
    |u j q x| ≤ B q := by
      have heq : 1 ≤ E q := Real.one_le_exp (mul_nonneg hK hq.1)
      exact (le_mul_of_one_le_left (abs_nonneg _) heq).trans hh
    _ ≤ Real.exp K * ∫ r in q..1, H r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hq.2 (hI.intervalIntegrable _ _)
        ((hH.const_mul _).intervalIntegrable _ _) (fun r hr =>
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hr.2))
            (hH0 r ⟨hq.1.trans hr.1,hr.2⟩))

private def jetProduct (f g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) * f k * g (j-k)

private theorem jetProduct_symm (f g : ℕ → ℝ) (j : ℕ) :
    jetProduct f g j = jetProduct g f j := by
  unfold jetProduct
  conv_rhs => rw [← Finset.sum_range_reflect (fun k => (j.choose k : ℝ) * g k * f (j-k)) (j+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
  simp only [add_tsub_cancel_right]
  rw [Nat.choose_symm hk', show j-(j-k)=k by omega]
  ring

private theorem jetProduct_add_left (f g h : ℕ → ℝ) (j : ℕ) :
    jetProduct (f+g) h j = jetProduct f h j + jetProduct g h j := by
  simp [jetProduct, add_mul, mul_add, Finset.sum_add_distrib]

private theorem jetProduct_sub_left (f g h : ℕ → ℝ) (j : ℕ) :
    jetProduct (f-g) h j = jetProduct f h j - jetProduct g h j := by
  simp [jetProduct, sub_mul, mul_sub, Finset.sum_sub_distrib]

private theorem jetProduct_sub_right (f g h : ℕ → ℝ) (j : ℕ) :
    jetProduct f (g-h) j = jetProduct f g j - jetProduct f h j := by
  simp [jetProduct, mul_sub, Finset.sum_sub_distrib]

private theorem jetProduct_const_left (f g : ℕ → ℝ) (d : ℝ) (j : ℕ) :
    jetProduct (fun k => d*f k) g j = d*jetProduct f g j := by
  rw [jetProduct, jetProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem jetProduct_const_right (f g : ℕ → ℝ) (d : ℝ) (j : ℕ) :
    jetProduct f (fun k => d*g k) j = d*jetProduct f g j := by
  rw [jetProduct, jetProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem jetProduct_abs_le (f g : ℕ → ℝ) (j : ℕ) (A B : ℝ)
    (hf : ∀ k ≤ j, |f k| ≤ A) (hg : ∀ k ≤ j, |g k| ≤ B) :
    |jetProduct f g j| ≤ (2 : ℝ)^j * A * B := by
  have hs : (∑ k ∈ Finset.range (j+1), (j.choose k : ℝ)) = (2 : ℝ)^j := by
    exact_mod_cast (Nat.sum_range_choose j)
  rw [← hs, Finset.sum_mul, Finset.sum_mul, ← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
  have hn : 0 ≤ (j.choose k : ℝ) := Nat.cast_nonneg _
  have hA := (abs_nonneg _).trans (hf k hk')
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf k hk') hn)
    (hg (j-k) (Nat.sub_le _ _)) (abs_nonneg _) (mul_nonneg hn hA)

private theorem jetProduct_tail_abs_le (b w : ℕ → ℝ) (j : ℕ) (M A : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hb : ∀ k ≤ j, |b k| ≤ M) (hw : ∀ k ≤ j, |w k| ≤ A) :
    |jetProduct b (fun k => w (k+1)) j - b 0 * w (j+1)| ≤ (2 : ℝ)^j * M * A := by
  let b' := fun k => if k = 0 then 0 else b k
  let w' := fun k => if k = j then 0 else w (k+1)
  have he : jetProduct b (fun k => w (k+1)) j - b 0 * w (j+1) = jetProduct b' w' j := by
    unfold jetProduct
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [b', w', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      ite_eq_left rfl, zero_mul, add_zero]
    rw [add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [show j-(k+1) ≠ j by omega]
  rw [he]
  apply jetProduct_abs_le
  · intro k hk
    by_cases h : k = 0
    · simp [b', h, hM]
    · simpa [b', h] using hb k hk
  · intro k hk
    by_cases h : k = j
    · simp [w', h, hA]
    · simpa [w', h] using hw (k+1) (by omega)

private theorem transport_comparison (u ut b : Jets) (J : ℕ) (c M : ℝ)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (H : ℝ → ℝ) (hH : Continuous H)
    (hH0 : ∀ q ∈ clockInterval, 0 ≤ H q)
    (hu : JointContinuous u) (hx : SpatialJets u) (ht : RightTimeJets u ut)
    (hub : ∃ A, 0 ≤ A ∧ ∀ j ≤ J, ∀ q ∈ clockInterval, ∀ x, |u j q x| ≤ A)
    (hb : ∀ j ≤ J, ∀ q ∈ Ico (0 : ℝ) 1, ∀ x, |b j q x| ≤ M)
    (he : ∀ j ≤ J, ∀ x, u j 1 x = 0)
    (hPDE : ∀ j ≤ J, ∀ q ∈ Ico (0 : ℝ) 1, ∀ x,
      |ut j q x + c*u (j+2) q x +
        jetProduct (fun k => b k q x) (fun k => u (k+1) q x) j| ≤ H q) :
    ∀ j ≤ J, ∀ q ∈ clockInterval, ∀ x,
      |u j q x| ≤ Real.exp ((2 : ℝ)^J*M) * ∫ r in q..1, H r := by
  have hK (j : ℕ) (hj : j ≤ J) : (2 : ℝ)^j*M ≤ (2 : ℝ)^J*M := by
    gcongr
    norm_num
  apply jet_comparison u ut J c ((2 : ℝ)^J*M) hc (by positivity)
    (b 0) H hH hH0 hu hx ht hub
    (fun q hq x => (hb 0 (Nat.zero_le _) q hq x).trans (by simpa using hK 0 (Nat.zero_le _))) he
  intro j hj q hq x A hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hh := jetProduct_tail_abs_le (fun k => b k q x) (fun k => u k q x) j M A hM hA0
    (fun k hk => hb k (hk.trans hj) q hq x) (fun k hk => hA k (hk.trans hj))
  let p := jetProduct (fun k => b k q x) (fun k => u (k+1) q x) j
  have hp := hPDE j hj q hq x
  change |ut j q x + c*u (j+2) q x + p| ≤ H q at hp
  have hf : ut j q x + c*u (j+2) q x + b 0 q x * u (j+1) q x =
      (ut j q x + c*u (j+2) q x + p) - (p - b 0 q x * u (j+1) q x) := by ring
  rw [hf]
  exact (abs_sub _ _).trans ((add_le_add hp (hh.trans
    (mul_le_mul_of_nonneg_right (hK j hj) hA0))).trans_eq (add_comm _ _))

private theorem right_grid_cell (n : ℕ) (q : ℝ) (hq : q ∈ Ico (0 : ℝ) 1) :
    ∃ i : ℕ, 0 ≤ (i : ℝ) / (n+1 : ℕ) ∧
      q ∈ Ico ((i : ℝ) / (n+1 : ℕ)) ((i+1 : ℕ) / (n+1 : ℕ)) ∧
      ((i+1 : ℕ) : ℝ) / (n+1 : ℕ) ≤ 1 := by
  let N : ℝ := (n+1 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  let i := Nat.floor (N*q)
  have hi := Nat.floor_le (mul_nonneg hN.le hq.1)
  have hi' := Nat.lt_floor_add_one (N*q)
  have hiN : i < n+1 := by
    apply (Nat.floor_lt (mul_nonneg hN.le hq.1)).mpr
    exact mul_lt_of_lt_one_right hN hq.2
  refine ⟨i, div_nonneg (Nat.cast_nonneg _) hN.le, ⟨?_,?_⟩, ?_⟩
  · exact (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact hi)
  · exact (lt_div_iff₀ hN).mpr (by rw [mul_comm]; exact_mod_cast hi')
  · exact (div_le_one hN).mpr (show ((i+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) from
      by exact_mod_cast (show i+1 ≤ n+1 by omega))

private def timeJet (β : ℝ) (μ : Paper.ParisiMeasure) : Jets :=
  fun j q x => cellTimeForcing β μ (parisiCDF μ q) j q x

private theorem continuous_parisiJets (β : ℝ) (μ : Paper.ParisiMeasure) :
    JointContinuous (parisiSpatialJet β μ) := by
  intro j
  cases j with
  | zero => simpa [parisiSpatialJet] using continuous_parisiPotential β μ
  | succ j => exact continuous_parisiSpatialJet_succ β μ j

private theorem rightTime_parisiJets (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (hcell : ∀ q ∈ Ico (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ q ∈ Ico a b ∧ b ≤ 1 ∧
      ∀ r ∈ Ico a b, parisiCDF μ r = parisiCDF μ q) :
    RightTimeJets (parisiSpatialJet β μ) (timeJet β μ) := by
  intro j q hq x
  obtain ⟨a,b,ha,hq',hb,hc⟩ := hcell q hq
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :=
    hasDerivAt_constantCDF_spatialJet_time β hβ μ ha (hq'.1.trans_lt hq'.2) hb hc j hr x
  have hqb : q < b := hq'.2
  have hI : ∀ᶠ r in 𝓝[>] q, r ∈ Ioo a b := by
    refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨(q+b)/2, by change q < (q+b)/2; linarith only [hqb], ?_⟩
    intro r hr
    exact ⟨hq'.1.trans_lt hr.1, by have : r ≤ (q+b)/2 := hr.2; linarith⟩
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a b)
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (((continuous_parisiJets β μ j).comp (continuous_id.prodMk continuous_const)).continuousWithinAt)
    hI
  have hcont := (continuous_cellTimeForcing β μ (parisiCDF μ q) j).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
    (hI.mono fun r hr => (hd r hr).deriv.symm)

private theorem primitive_continuous (μ ν : Paper.ParisiMeasure) :
    Continuous (scalarCDFPrimitive μ ν) := by
  have hI (a b : ℝ) : IntervalIntegrable (fun t => parisiCDF μ t - parisiCDF ν t) volume a b :=
    (parisiCDF_intervalIntegrable μ a b).sub (parisiCDF_intervalIntegrable ν a b)
  convert (intervalIntegral.continuous_primitive hI 1).neg using 1
  funext q
  exact intervalIntegral.integral_symm
    (f := fun t : ℝ => parisiCDF μ t - parisiCDF ν t) (μ := volume) 1 q

private theorem primitive_right_deriv (μ ν : Paper.ParisiMeasure) {q b : ℝ} (hqb : q < b)
    (hδ : ∀ r ∈ Ico q b, parisiCDF μ r - parisiCDF ν r = parisiCDF μ q - parisiCDF ν q) :
    HasDerivWithinAt (scalarCDFPrimitive μ ν) (-(parisiCDF μ q - parisiCDF ν q)) (Ici q) q := by
  let δ := parisiCDF μ q - parisiCDF ν q
  have hd : HasDerivAt (fun r => scalarCDFPrimitive μ ν q - δ * (r-q)) (-δ) q := by
    simpa only [id_eq,mul_one] using
      (((hasDerivAt_id q).sub_const q).const_mul δ).const_sub (scalarCDFPrimitive μ ν q)
  apply (hd.hasDerivWithinAt (s := Ici q)).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ r in 𝓝 q, r < b from Iio_mem_nhds hqb).filter_mono nhdsWithin_le_nhds]
      with r hr hrl
    have hI (a b : ℝ) : IntervalIntegrable (fun t => parisiCDF μ t - parisiCDF ν t) volume a b :=
      (parisiCDF_intervalIntegrable μ a b).sub (parisiCDF_intervalIntegrable ν a b)
    have he := intervalIntegral.integral_add_adjacent_intervals (hI q r) (hI r 1)
    have hqr : (∫ t in q..r, parisiCDF μ t - parisiCDF ν t) = (r-q)*δ := by
      calc
        _ = ∫ _ in q..r, δ := intervalIntegral.integral_congr (fun t ht => by
          rw [uIcc_of_le hr] at ht
          exact hδ t ⟨ht.1,ht.2.trans_lt hrl⟩)
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hqr] at he
    change (r-q)*δ + scalarCDFPrimitive μ ν r = scalarCDFPrimitive μ ν q at he
    linarith only [he]
  · simp

private abbrev BoundedJets (u : Jets) (J : ℕ) :=
  ∃ M, 0 ≤ M ∧ ∀ j ≤ J, ∀ q ∈ clockInterval, ∀ x, |u j q x| ≤ M

private theorem bounded_sub (f g : Jets) (J : ℕ) (hf : BoundedJets f J) (hg : BoundedJets g J) :
    BoundedJets (fun j q x => f j q x - g j q x) J := by
  obtain ⟨A,hA,hAf⟩ := hf
  obtain ⟨B,hB,hBg⟩ := hg
  exact ⟨A+B, add_nonneg hA hB, fun j hj q hq x =>
    (abs_sub _ _).trans (add_le_add (hAf j hj q hq x) (hBg j hj q hq x))⟩

private theorem bounded_div (f : Jets) (J : ℕ) (d : ℝ) (hf : BoundedJets f J) :
    BoundedJets (fun j q x => f j q x / d) J := by
  obtain ⟨A,hA,hb⟩ := hf
  exact ⟨A / |d|, by positivity, fun j hj q hq x => by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (hb j hj q hq x) (abs_nonneg _)⟩

private theorem bounded_parisi_difference (β : ℝ) (μ ν : Paper.ParisiMeasure) (J : ℕ) :
    BoundedJets (fun j q x => parisiSpatialJet β μ j q x - parisiSpatialJet β ν j q x) J := by
  classical
  let L (m : Paper.ParisiMeasure) (j : ℕ) := ‖bcfSpatialDerivative (parisiGradientBCF β m) j‖
  refine ⟨β^2 + ∑ j ∈ Finset.range (J+1), (L μ j + L ν j), by dsimp [L]; positivity, ?_⟩
  intro j hj q hq x
  have hc (m : Paper.ParisiMeasure) :
      |parisiDuhamelCorrection β m (parisiGradient β m) 1 q x| ≤ β^2/2 := by
    simpa only [Real.norm_eq_abs, one_pow, mul_one] using
      (norm_parisiDuhamelCorrection_le β m (parisiGradient β m) 1
        (norm_parisiGradient_le_one β m) 1 q x hq.2).trans (by
          simp only [one_pow, mul_one]
          exact mul_le_of_le_one_right (by positivity) (by linarith [hq.1]))
  have hsum : 0 ≤ ∑ j ∈ Finset.range (J+1), (L μ j + L ν j) := by dsimp [L]; positivity
  cases j with
  | zero =>
    simp only [parisiSpatialJet, ite_true,
      parisiPotential_eq_duhamel β _ q x hq.2, parisiDuhamelPotential, add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans (by linarith [hc μ, hc ν])
  | succ j =>
    have hb (m : Paper.ParisiMeasure) : |parisiSpatialJet β m (j+1) q x| ≤ L m j := by
      rw [← Real.norm_eq_abs]
      exact norm_parisiSpatialJet_succ_le β m j q x
    have hh : L μ j + L ν j ≤ ∑ j ∈ Finset.range (J+1), (L μ j + L ν j) :=
      Finset.single_le_sum (f := fun k => L μ k + L ν k)
        (fun k _ => by dsimp [L]; positivity) (Finset.mem_range.mpr (by omega))
    exact (abs_sub _ _).trans ((add_le_add (hb μ) (hb ν)).trans (by linarith [sq_nonneg β]))

private def squareJet (u : Jets) : Jets :=
  fun j q x => jetProduct (fun k => u (k+1) q x) (fun k => u (k+1) q x) j

private def squareTime (u ut : Jets) : Jets :=
  fun j q x => 2 * jetProduct (fun k => ut (k+1) q x) (fun k => u (k+1) q x) j

private theorem squareJet_continuous (u : Jets) (hu : JointContinuous u) :
    JointContinuous (squareJet u) := by
  intro j
  unfold squareJet jetProduct
  exact continuous_finsetSum _ (fun k _ =>
    ((hu (k+1)).const_mul _).mul (hu (j-k+1)))

private theorem squareJet_eq (β : ℝ) (μ : Paper.ParisiMeasure) (j : ℕ) (q x : ℝ) :
    squareJet (parisiSpatialJet β μ) j q x =
      iteratedDeriv j (fun y => (parisiSpatialJet β μ 1 q y)^2) x := by
  have h := (Paper.contDiff_parisiGradient_spatial β μ q).of_le
    (show (j : ℕ∞ω) ≤ ∞ by simp)
  simp_rw [pow_two, parisiSpatialJet_one]
  rw [iteratedDeriv_fun_mul h.contDiffAt h.contDiffAt]
  simp only [squareJet, jetProduct, parisiSpatialJet_succ_eq_gradient_derivative]

private theorem squareJet_spatial (β : ℝ) (μ : Paper.ParisiMeasure) :
    SpatialJets (squareJet (parisiSpatialJet β μ)) := by
  intro j q _ x
  change HasDerivAt (fun y => squareJet (parisiSpatialJet β μ) j q y)
    (squareJet (parisiSpatialJet β μ) (j+1) q x) x
  simp_rw [squareJet_eq, iteratedDeriv_succ]
  have hc : ContDiff ℝ ∞ (fun y => (parisiSpatialJet β μ 1 q y)^2) := by
    simp_rw [parisiSpatialJet_one]
    exact (Paper.contDiff_parisiGradient_spatial β μ q).pow 2
  exact (hc.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt

private theorem squareJet_time (u ut : Jets) (ht : RightTimeJets u ut) :
    RightTimeJets (squareJet u) (squareTime u ut) := by
  intro j q hq x
  have h k := ((ht (k+1) q hq x).const_mul (j.choose k : ℝ)).mul (ht (j-k+1) q hq x)
  convert HasDerivWithinAt.fun_sum (u := Finset.range (j+1)) (fun k _ => h k) using 1
  · rfl
  · unfold squareTime jetProduct
    simp only [Finset.sum_add_distrib]
    have hsym := jetProduct_symm (fun k => ut (k+1) q x) (fun k => u (k+1) q x) j
    unfold jetProduct at hsym
    rw [← hsym]
    ring

private theorem terminal_parisiJets (β : ℝ) (μ ν : Paper.ParisiMeasure) (j : ℕ) (x : ℝ) :
    parisiSpatialJet β μ j 1 x = parisiSpatialJet β ν j 1 x := by
  have h1 : (1 : ℝ) ∈ clockInterval := ⟨zero_le_one, le_rfl⟩
  simp_rw [parisiSpatialJet_eq_iteratedDeriv β _ _ _ _ h1, parisiPotential_terminal]

private theorem uniform_positive_jets (hjets : ScalarJetsNativeStatement) (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ μ : Paper.ParisiMeasure, ∀ j ≤ 5, ∀ q ∈ clockInterval, ∀ x,
      |parisiSpatialJet β μ (j+1) q x| ≤ K := by
  classical
  have h j := hjets.2 β hβ (j+1) (by omega)
  choose B hB hbound using h
  refine ⟨1 + ∑ j ∈ Finset.range 6, B j, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (hB j).le))
  intro μ j hj q hq x
  have hd : β^2 ∈ Icc (β^2/2) (β^2) := ⟨by linarith [sq_nonneg β], le_rfl⟩
  have hb := hbound j (β^2) hd μ q x hq
  rw [Real.sqrt_sq hβ.le, ← parisiSpatialJet_eq_iteratedDeriv β μ _ q x hq,
    Real.norm_eq_abs] at hb
  exact hb.trans ((Finset.single_le_sum (fun k _ => (hB k).le)
    (Finset.mem_range.mpr (by omega : j < 6))).trans (by linarith))

private theorem abs_cdf_sub (μ ν : Paper.ParisiMeasure) (q : ℝ) :
    |parisiCDF μ q - parisiCDF ν q| ≤ 1 :=
  abs_le.mpr ⟨by linarith [parisiCDF_nonneg μ q, parisiCDF_le_one ν q],
    by linarith [parisiCDF_nonneg ν q, parisiCDF_le_one μ q]⟩

private theorem primitive_abs_le (μ ν : Paper.ParisiMeasure) (q : ℝ) (hq : q ∈ clockInterval) :
    |scalarCDFPrimitive μ ν q| ≤ 1 := by
  rw [← Real.norm_eq_abs, scalarCDFPrimitive]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun r _ => by
    rw [Real.norm_eq_abs]
    exact abs_cdf_sub μ ν r)).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hq.2)]; linarith [hq.1])

private def jetSlope (u : ℝ → Jets) (t θ : ℝ) : Jets :=
  fun j q x => (u t j q x - u θ j q x) / (t-θ)

private theorem jetSlope_continuous (u : ℝ → Jets) (t θ : ℝ)
    (hu : ∀ t, JointContinuous (u t)) : JointContinuous (jetSlope u t θ) :=
  fun j => ((hu t j).sub (hu θ j)).div_const _

private theorem jetSlope_spatial (u : ℝ → Jets) (t θ : ℝ)
    (hu : ∀ t, SpatialJets (u t)) : SpatialJets (jetSlope u t θ) :=
  fun j q hq x => ((hu t j q hq x).sub (hu θ j q hq x)).div_const _

private theorem jetSlope_time (u ut : ℝ → Jets) (t θ : ℝ)
    (hu : ∀ t, t ∈ clockInterval → RightTimeJets (u t) (ut t))
    (ht : t ∈ clockInterval) (hθ : θ ∈ clockInterval) :
    RightTimeJets (jetSlope u t θ) (jetSlope ut t θ) :=
  fun j q hq x => ((hu t ht j q hq x).sub (hu θ hθ j q hq x)).div_const _

private theorem jetProduct_square_difference (f g : ℕ → ℝ) (j : ℕ) (d : ℝ) (hd : d ≠ 0) :
    jetProduct (f+g) (fun k => (f k-g k)/d) j * d =
      jetProduct f f j - jetProduct g g j := by
  have he : (fun k => d * ((f k-g k)/d)) = f-g := by
    funext k
    exact mul_div_cancel₀ _ hd
  rw [mul_comm _ d, ← jetProduct_const_right, he, jetProduct_add_left,
    jetProduct_sub_right, jetProduct_sub_right, jetProduct_symm g f]
  ring

private def mixtureDrift (β : ℝ) (mix : ℝ → Paper.ParisiMeasure)
    (t θ : ℝ) : Jets :=
  fun j q x => (β^2/2) * parisiCDF (mix t) q *
    (parisiSpatialJet β (mix t) (j+1) q x + parisiSpatialJet β (mix θ) (j+1) q x)

private theorem jetSlope_pde (β : ℝ) (mix : ℝ → Paper.ParisiMeasure)
    (δ : ℝ → ℝ) (t θ : ℝ) (htθ : t ≠ θ) (j : ℕ) (q x : ℝ)
    (hm : parisiCDF (mix t) q - parisiCDF (mix θ) q = (t-θ)*δ q) :
    let u := fun t => parisiSpatialJet β (mix t)
    let ut := fun t => timeJet β (mix t)
    let b := mixtureDrift β mix t θ
    jetSlope ut t θ j q x + (β^2/2) * jetSlope u t θ (j+2) q x +
      jetProduct (fun k => b k q x) (fun k => jetSlope u t θ (k+1) q x) j =
      -(β^2/2) * δ q * squareJet (u θ) j q x := by
  dsimp only
  let f := fun k => parisiSpatialJet β (mix t) (k+1) q x
  let g := fun k => parisiSpatialJet β (mix θ) (k+1) q x
  have h := jetProduct_square_difference f g j (t-θ) (sub_ne_zero.mpr htθ)
  have hα : parisiCDF (mix t) q =
      parisiCDF (mix θ) q + (t-θ)*δ q := by linarith only [hm]
  simp only [jetSlope, timeJet]
  rw [cellTimeForcing_eq, cellTimeForcing_eq]
  change (-(β^2/2) * (_ + parisiCDF (mix t) q * jetProduct f f j) -
    (-(β^2/2) * (_ + parisiCDF (mix θ) q * jetProduct g g j))) / (t-θ) +
    (β^2/2) * ((_ - _) / (t-θ)) +
      jetProduct (fun k => (β^2/2)*parisiCDF (mix t) q * (f+g) k)
        (fun k => (f k-g k)/(t-θ)) j = -(β^2/2) * δ q * jetProduct g g j
  rw [jetProduct_const_left]
  apply mul_right_cancel₀ (sub_ne_zero.mpr htθ)
  rw [add_mul, add_mul, mul_assoc (β^2/2), mul_assoc ((β^2/2)*parisiCDF (mix t) q)]
  simp only [div_mul_cancel₀ _ (sub_ne_zero.mpr htθ), h]
  rw [hα]
  ring

private theorem jetProduct_sub_transport (b d u v : ℕ → ℝ) (j : ℕ) :
    jetProduct b (fun k => u (k+1) - v (k+1)) j =
      jetProduct b (fun k => u (k+1)) j -
      jetProduct d (fun k => v (k+1)) j -
      jetProduct (b-d) (fun k => v (k+1)) j := by
  rw [jetProduct_sub_left]
  rw [show (fun k => u (k+1) - v (k+1)) =
      (fun k => u (k+1)) - (fun k => v (k+1)) from rfl, jetProduct_sub_right]
  ring

private theorem abs_jetProduct_small (f g : ℕ → ℝ) (j K : ℕ) (hj : j ≤ K) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∀ k ≤ j, |f k| ≤ A) (hg : ∀ k ≤ j, |g k| ≤ B) :
    |jetProduct f g j| ≤ (2 : ℝ)^K*A*B :=
  (jetProduct_abs_le f g j A B hf hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) hA) hB)

private theorem gridMix_cell (μ ν : Paper.ParisiMeasure) (n : ℕ) (t : ℝ) (ht : t ∈ clockInterval)
    (q : ℝ) (hq : q ∈ Ico (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ q ∈ Ico a b ∧ b ≤ 1 ∧
      ∀ r ∈ Ico a b, parisiCDF (parisiMix (parisiGridMeasure ν n) (parisiGridMeasure μ n) t) r =
        parisiCDF (parisiMix (parisiGridMeasure ν n) (parisiGridMeasure μ n) t) q := by
  obtain ⟨i,hi,hq',hb⟩ := right_grid_cell n q hq
  refine ⟨_,_,hi,hq',hb, fun r hr => ?_⟩
  rw [parisiCDF_mix _ _ _ _ ht, parisiCDF_mix _ _ _ _ ht,
    parisiCDF_grid_eq_node ν n i hr, parisiCDF_grid_eq_node μ n i hr,
    parisiCDF_grid_eq_node ν n i hq', parisiCDF_grid_eq_node μ n i hq']

private theorem interval_const_bound (A q : ℝ) (hA : 0 ≤ A) (hq : q ∈ clockInterval) :
    (∫ _ in q..(1 : ℝ), A) ≤ A := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left hA (by linarith [hq.1])

set_option maxHeartbeats 1800000 in
public theorem positiveMultiplierExcessGridMixtureDerivative_of_deps :
    VI.ScalarPDEInputStatement → ScalarJetsNativeStatement →
    PositiveMultiplierExcessGridMixtureDerivativeStatement := by
  intro _ hjets β hβ
  have hβpos : 0 < β := zero_lt_one.trans hβ
  obtain ⟨K,hK,hjet⟩ := uniform_positive_jets hjets β hβpos
  have hK0 : 0 ≤ K := by linarith
  let c := β^2/2
  have hc : 0 < c := by dsimp [c]; positivity
  let M := 2*c*K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let N := c*(K+8*K*K)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let S := 1+c*(8*N*K+c*(16*K*K)+4*M*(8*K*K))
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨Real.exp (4*M)*S, mul_pos (Real.exp_pos _) hS, ?_⟩
  intro μ ν n
  let μg := parisiGridMeasure μ n
  let νg := parisiGridMeasure ν n
  let mix := parisiMix νg μg
  let P := scalarCDFPrimitive μg νg
  let δ := fun q => parisiCDF μg q - parisiCDF νg q
  let u := fun t => parisiSpatialJet β (mix t)
  let ut := fun t => timeJet β (mix t)
  let D := jetSlope u
  let Dt := jetSlope ut
  let b := mixtureDrift β mix
  have hu : ∀ t, JointContinuous (u t) := fun t => continuous_parisiJets β (mix t)
  have hx : ∀ t, SpatialJets (u t) := fun t j q hq x =>
    hasDerivAt_parisiSpatialJet β (mix t) j q x hq
  have htj : ∀ t, t ∈ clockInterval → RightTimeJets (u t) (ut t) := fun t ht =>
    rightTime_parisiJets β hβpos.ne' (mix t) (gridMix_cell μ ν n t ht)
  have hDbd (t θ : ℝ) (J : ℕ) : BoundedJets (D t θ) J :=
    bounded_div _ J (t-θ) (bounded_parisi_difference β (mix t) (mix θ) J)
  have hDend (t θ : ℝ) (j : ℕ) (x : ℝ) : D t θ j 1 x = 0 := by
    simp only [D, jetSlope, u, terminal_parisiJets β (mix t) (mix θ) j x, sub_self, zero_div]
  have hα (t θ : ℝ) (ht : t ∈ clockInterval) (hθ : θ ∈ clockInterval) (q : ℝ) :
      parisiCDF (mix t) q - parisiCDF (mix θ) q = (t-θ)*δ q := by
    dsimp only [mix, δ]
    rw [parisiCDF_mix _ _ _ _ ht, parisiCDF_mix _ _ _ _ hθ]
    ring
  have hPDE (t θ : ℝ) (ht : t ∈ clockInterval) (hθ : θ ∈ clockInterval) (hne : t ≠ θ)
      (j : ℕ) (q x : ℝ) :
      Dt t θ j q x + c*D t θ (j+2) q x +
        jetProduct (fun k => b t θ k q x) (fun k => D t θ (k+1) q x) j =
          -c * δ q * squareJet (u θ) j q x :=
    jetSlope_pde β mix δ t θ hne j q x (hα t θ ht hθ q)
  have hb (t θ : ℝ) (j : ℕ) (hj : j ≤ 3) (q : ℝ) (hq : q ∈ Ico (0 : ℝ) 1) (x : ℝ) :
      |b t θ j q x| ≤ M := by
    have hq' : q ∈ clockInterval := ⟨hq.1,hq.2.le⟩
    have hsum := (abs_add_le (u t (j+1) q x) (u θ (j+1) q x)).trans
      (add_le_add (hjet (mix t) j (by omega) q hq' x) (hjet (mix θ) j (by omega) q hq' x))
    have hmass := parisiCDF_le_one (mix t) q
    change |c * parisiCDF (mix t) q * (u t (j+1) q x+u θ (j+1) q x)| ≤ M
    rw [abs_mul, abs_mul, abs_of_nonneg hc.le, abs_of_nonneg (parisiCDF_nonneg _ _)]
    calc
      _ ≤ (c*1)*(K+K) := mul_le_mul (mul_le_mul_of_nonneg_left hmass hc.le)
        hsum (abs_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  have hG (t : ℝ) (j l : ℕ) (hjl : j ≤ l) (hl : l ≤ 5) (q : ℝ)
      (hq : q ∈ clockInterval) (x : ℝ) :
      |squareJet (u t) j q x| ≤ (2 : ℝ)^l*K*K :=
    abs_jetProduct_small _ _ j l hjl K K hK0 hK0
      (fun k hk => hjet (mix t) k (by omega) q hq x)
      (fun k hk => hjet (mix t) k (by omega) q hq x)

  let A := c*8*K*K
  let L := Real.exp (8*M)*A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hDbound (t θ : ℝ) (ht : t ∈ clockInterval) (hθ : θ ∈ clockInterval) (hne : t ≠ θ) :
      ∀ j ≤ 3, ∀ q ∈ clockInterval, ∀ x, |D t θ j q x| ≤ L := by
    have H := transport_comparison (D t θ) (Dt t θ) (b t θ) 3 c M hc.le hM
      (fun _ => A) continuous_const (fun _ _ => hA)
      (jetSlope_continuous u t θ hu) (jetSlope_spatial u t θ hx)
      (jetSlope_time u ut t θ htj ht hθ) (hDbd t θ 3) (hb t θ)
      (fun j _ => hDend t θ j) ?_
    · intro j hj q hq x
      have he := H j hj q hq x
      norm_num only at he
      exact he.trans (mul_le_mul_of_nonneg_left (interval_const_bound A q hA hq) (Real.exp_pos _).le)
    intro j hj q hq x
    rw [hPDE t θ ht hθ hne, abs_mul, abs_mul, abs_neg, abs_of_nonneg hc.le]
    have hg := hG θ j 3 hj (by omega) q ⟨hq.1,hq.2.le⟩ x
    norm_num only at hg
    have hδ := abs_cdf_sub μg νg q
    calc
      _ ≤ (c*1)*(8*K*K) := mul_le_mul (mul_le_mul_of_nonneg_left hδ hc.le)
        hg (abs_nonneg _) (by positivity)
      _ = A := by dsimp [A]; ring
  have hUlips (s t : ℝ) (hs : s ∈ clockInterval) (ht : t ∈ clockInterval)
      (j : ℕ) (hj : j ≤ 3) (q : ℝ) (hq : q ∈ clockInterval) (x : ℝ) :
      |u s j q x - u t j q x| ≤ L * |s-t| := by
    by_cases hst : s = t
    · subst s
      simp
    have he : u s j q x - u t j q x = D s t j q x * (s-t) :=
      (div_mul_cancel₀ _ (sub_ne_zero.mpr hst)).symm
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hDbound s t hs ht hst j hj q hq x) (abs_nonneg _)
  let V := c*(2*K+L)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hbdiff (s t θ : ℝ) (hs : s ∈ clockInterval) (ht : t ∈ clockInterval)
      (j : ℕ) (hj : j ≤ 2) (q : ℝ) (hq : q ∈ clockInterval) (x : ℝ) :
      |b s θ j q x - b t θ j q x| ≤ V * |s-t| := by
    have hm : |parisiCDF (mix s) q - parisiCDF (mix t) q| ≤ |s-t| := by
      rw [hα s t hs ht, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cdf_sub _ _ _)
    let F := fun r => u r (j+1) q x
    let m := fun r => parisiCDF (mix r) q
    change |c*m s*(F s+F θ) - c*m t*(F t+F θ)| ≤ _
    rw [show c*m s*(F s+F θ) - c*m t*(F t+F θ) =
      c*((m s-m t)*(F s+F θ) + m t*(F s-F t)) by ring, abs_mul, abs_of_nonneg hc.le]
    have hF := (abs_add_le (F s) (F θ)).trans
      (add_le_add (hjet (mix s) j (by omega) q hq x) (hjet (mix θ) j (by omega) q hq x))
    rw [show V * |s-t| = c * (|s-t| * (K+K) + 1 * (L * |s-t|)) by
      dsimp [V]
      ring]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (abs_add_le _ _).trans
    have hm0 : 0 ≤ m t := parisiCDF_nonneg (mix t) q
    simp only [abs_mul, abs_of_nonneg hm0]
    exact add_le_add (mul_le_mul hm hF (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul (parisiCDF_le_one _ _) (hUlips s t hs ht (j+1) (by omega) q hq x)
        (abs_nonneg _) zero_le_one)

  let W := Real.exp (4*M)*(4*(V*L))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hDdiff (s t θ : ℝ) (hs : s ∈ clockInterval) (ht : t ∈ clockInterval) (hθ : θ ∈ clockInterval)
      (hsθ : s ≠ θ) (htθ : t ≠ θ) :
      ∀ j ≤ 2, ∀ q ∈ clockInterval, ∀ x, |D s θ j q x - D t θ j q x| ≤ W * |s-t| := by
    let U := fun j q x => D s θ j q x - D t θ j q x
    let T := fun j q x => Dt s θ j q x - Dt t θ j q x
    let G := 4*(V*L)* |s-t|
    have hG0 : 0 ≤ G := by dsimp [G]; positivity
    have H := transport_comparison U T (b s θ) 2 c M hc.le hM
      (fun _ => G) continuous_const (fun _ _ => hG0)
      (fun j => (jetSlope_continuous u s θ hu j).sub (jetSlope_continuous u t θ hu j))
      (fun j q hq x => (jetSlope_spatial u s θ hx j q hq x).sub (jetSlope_spatial u t θ hx j q hq x))
      (fun j q hq x => (jetSlope_time u ut s θ htj hs hθ j q hq x).sub
        (jetSlope_time u ut t θ htj ht hθ j q hq x))
      (bounded_sub _ _ 2 (hDbd s θ 2) (hDbd t θ 2))
      (fun j hj => hb s θ j (by omega))
      (fun j _ x => sub_eq_zero.mpr ((hDend s θ j x).trans (hDend t θ j x).symm)) ?_
    · intro j hj q hq x
      have he := H j hj q hq x
      norm_num only at he
      exact he.trans ((mul_le_mul_of_nonneg_left (interval_const_bound G q hG0 hq)
        (Real.exp_pos _).le).trans_eq (by dsimp [G,W]; ring))
    intro j hj q hq x
    let B := fun k => b s θ k q x - b t θ k q x
    have heq : T j q x + c*U (j+2) q x +
        jetProduct (fun k => b s θ k q x) (fun k => U (k+1) q x) j =
          -jetProduct B (fun k => D t θ (k+1) q x) j := by
      dsimp only [U,T,B]
      rw [jetProduct_sub_transport (fun k => b s θ k q x) (fun k => b t θ k q x)
        (fun k => D s θ k q x) (fun k => D t θ k q x) j]
      linear_combination hPDE s θ hs hθ hsθ j q x - hPDE t θ ht hθ htθ j q x
    rw [heq, abs_neg]
    have h := abs_jetProduct_small B (fun k => D t θ (k+1) q x) j 2 hj (V* |s-t|) L
      (mul_nonneg hV (abs_nonneg _)) hL
      (fun k hk => hbdiff s t θ hs ht k (hk.trans hj) q ⟨hq.1,hq.2.le⟩ x)
      (fun k hk => hDbound t θ ht hθ htθ (k+1) (by omega) q ⟨hq.1,hq.2.le⟩ x)
    exact h.trans_eq (by dsimp [G]; ring)
  have hPc : Continuous P := primitive_continuous μg νg
  have hPt (q : ℝ) (hq : q ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt P (-δ q) (Ici q) q := by
    obtain ⟨i,_,hq',_⟩ := right_grid_cell n q hq
    apply primitive_right_deriv μg νg hq'.2
    intro r hr
    have hr' : r ∈ Ico ((i : ℝ)/(n+1 : ℕ)) ((i+1 : ℕ)/(n+1 : ℕ)) :=
      ⟨hq'.1.trans hr.1,hr.2⟩
    rw [parisiCDF_grid_eq_node μ n i hr', parisiCDF_grid_eq_node ν n i hr',
      parisiCDF_grid_eq_node μ n i hq', parisiCDF_grid_eq_node ν n i hq']
  have hrem (t θ : ℝ) (ht : t ∈ clockInterval) (hθ : θ ∈ clockInterval) (hne : t ≠ θ) :
      ∀ j ≤ 2, ∀ q ∈ clockInterval, ∀ x,
        |D t θ j q x - c*P q * squareJet (u θ) j q x| ≤
          Real.exp (4*M)*S * ∫ r in q..1, |P r| := by

    let G := squareJet (u θ)
    let Gt := squareTime (u θ) (ut θ)
    let R := fun j q x => D t θ j q x - c*P q*G j q x
    let Rt := fun j q x => Dt t θ j q x - (-c*δ q*G j q x + c*P q*Gt j q x)
    have hRbound : BoundedJets R 2 := bounded_sub _ _ 2 (hDbd t θ 2)
      ⟨c*4*K*K, by positivity, fun j hj q hq x => by
        change |c*P q*G j q x| ≤ _
        rw [abs_mul, abs_mul, abs_of_nonneg hc.le]
        have hh := mul_le_mul (mul_le_mul_of_nonneg_left (primitive_abs_le μg νg q hq) hc.le)
          (hG θ j 2 hj (by omega) q hq x) (abs_nonneg _) (by positivity)
        exact hh.trans_eq (by ring)⟩
    have hRt : RightTimeJets R Rt := by
      intro j q hq x
      convert (jetSlope_time u ut t θ htj ht hθ j q hq x).sub
        (((hPt q hq).const_mul c).mul (squareJet_time (u θ) (ut θ) (htj θ hθ) j q hq x))
        using 1
      dsimp only [Rt,G,Gt]
      ring
    have H := transport_comparison R Rt (b t θ) 2 c M hc.le hM
      (fun q => S* |P q|) (hPc.abs.const_mul S) (fun q _ => mul_nonneg hS.le (abs_nonneg _))
      (fun j => (jetSlope_continuous u t θ hu j).sub
        (((hPc.comp continuous_fst).const_mul c).mul (squareJet_continuous _ (hu θ) j)))
      (fun j q hq x => (jetSlope_spatial u t θ hx j q hq x).sub
        ((squareJet_spatial β (mix θ) j q hq x).const_mul (c*P q)))
      hRt hRbound (fun j hj => hb t θ j (by omega))
      (fun j _ x => by simp only [R, hDend, P, scalarCDFPrimitive,
        intervalIntegral.integral_same, mul_zero, zero_mul, sub_zero]) ?_
    · intro j hj q hq x
      have he := H j hj q hq x
      rw [intervalIntegral.integral_const_mul] at he
      exact he.trans_eq (by norm_num; ring)
    intro j hj q hq x
    let T := Gt j q x+c*G (j+2) q x+
      jetProduct (fun k => b t θ k q x) (fun k => G (k+1) q x) j
    have he : Rt j q x + c*R (j+2) q x +
        jetProduct (fun k => b t θ k q x) (fun k => R (k+1) q x) j = -(c*P q)*T := by
      dsimp only [Rt,R,T]
      rw [show (fun k => D t θ (k+1) q x-c*P q*G (k+1) q x) =
        (fun k => D t θ (k+1) q x) - (fun k => c*P q*G (k+1) q x) from rfl,
        jetProduct_sub_right, jetProduct_const_right]
      linear_combination hPDE t θ ht hθ hne j q x
    rw [he, abs_mul, abs_neg, abs_mul, abs_of_nonneg hc.le]
    have hq' : q ∈ clockInterval := ⟨hq.1,hq.2.le⟩
    have htime (k : ℕ) (hk : k ≤ 2) : |ut θ (k+1) q x| ≤ N := by
      dsimp only [ut, timeJet]
      rw [cellTimeForcing_eq]
      change |-c*(u θ (k+1+2) q x+parisiCDF (mix θ) q*G (k+1) q x)| ≤ N
      rw [abs_mul, abs_neg, abs_of_nonneg hc.le]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg (parisiCDF_nonneg _ _)]
      exact add_le_add (hjet (mix θ) (k+2) (by omega) q hq' x)
        ((mul_le_mul (parisiCDF_le_one _ _) (hG θ (k+1) 3 (by omega) (by omega) q hq' x)
          (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
    have hGT : |Gt j q x| ≤ 8*N*K := by
      dsimp only [Gt, squareTime]
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      have hh := abs_jetProduct_small (fun k => ut θ (k+1) q x) (fun k => u θ (k+1) q x)
        j 2 hj N K hN hK0 (fun k hk => htime k (hk.trans hj))
        (fun k hk => hjet (mix θ) k (by omega) q hq' x)
      exact (mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
    have hGXX : |G (j+2) q x| ≤ 16*K*K :=
      (hG θ (j+2) 4 (by omega) (by omega) q hq' x).trans_eq (by norm_num)
    have hBG := abs_jetProduct_small (fun k => b t θ k q x) (fun k => G (k+1) q x) j 2 hj
      M (8*K*K) hM (by positivity) (fun k hk => hb t θ k (by omega) q hq x)
      (fun k hk => (hG θ (k+1) 3 (by omega) (by omega) q hq' x).trans_eq (by norm_num))
    have hT : |T| ≤ 8*N*K+c*(16*K*K)+4*M*(8*K*K) := by
      apply (abs_add_le _ _).trans
      refine add_le_add ((abs_add_le _ _).trans (add_le_add hGT ?_)) ?_
      · rw [abs_mul, abs_of_nonneg hc.le]
        exact mul_le_mul_of_nonneg_left hGXX hc.le
      · exact hBG.trans_eq (by norm_num)
    calc
      _ ≤ (c* |P q|)*(8*N*K+c*(16*K*K)+4*M*(8*K*K)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ ≤ S* |P q| := by
        rw [show (c* |P q|)*(8*N*K+c*(16*K*K)+4*M*(8*K*K)) =
          (S-1)* |P q| by dsimp [S]; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  let v := fun θ j q x => derivWithin (fun t => u t j q x) clockInterval θ
  refine ⟨mix,v, ⟨parisiMix_zero _ _,parisiMix_one _ _,?_⟩, ?_⟩
  · intro θ hθ q
    dsimp only [mix]
    rw [parisiCDF_mix _ _ _ _ hθ]
    ring
  intro θ hθ q hq x j hj
  let I := clockInterval \ {θ}
  have : (𝓝[I] θ).NeBot :=
    accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc_zero_one θ hθ).accPt
  have hDlip : LipschitzOnWith ⟨W,hW⟩ (fun t => D t θ j q x) I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp only [Real.dist_eq]
    exact hDdiff s t θ hs.1 ht.1 hθ (by simpa using hs.2) (by simpa using ht.2) j hj q hq x
  obtain ⟨g,hg,heg⟩ := hDlip.extend_real
  have hlim : Tendsto (fun t => D t θ j q x) (𝓝[I] θ) (𝓝 (g θ)) := by
    apply (hg.continuous.continuousWithinAt : ContinuousWithinAt g I θ).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heg ht).symm
  have hd : HasDerivWithinAt (fun t => u t j q x) (g θ) clockInterval θ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    change Tendsto (fun t => slope (fun t => u t j q x) θ t) (𝓝[I] θ) (𝓝 (g θ))
    simp_rw [slope_def_field]
    exact hlim
  have hv : v θ j q x = g θ := hd.derivWithin (uniqueDiffOn_Icc_zero_one θ hθ)
  change HasDerivWithinAt (fun t => u t j q x) (v θ j q x) clockInterval θ ∧
    |v θ j q x - c*P q*iteratedDeriv j (fun y => (parisiSpatialJet β (mix θ) 1 q y)^2) x| ≤ _
  rw [hv, ← squareJet_eq]
  refine ⟨hd, le_of_tendsto (hlim.sub_const (c*P q*squareJet (u θ) j q x)).abs ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hrem t θ ht.1 hθ (by simpa using ht.2) j hj q hq x

end SKUpper
