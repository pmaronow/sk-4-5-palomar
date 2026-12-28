module
public import EnergyTrace

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper SKUpper
open scoped InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def scoreStar (D : Trial) (q : Level) (ω : Path.Point D) : ℝ :=
  2*⟪Path.x D q ω,Path.spin D ω⟫_ℝ - ‖Path.x D q ω‖^2

def scoreOscillation (D : Trial) (a b : Level) (ω : Path.Point D) : ℝ :=
  Path.peak (fun p : Icc a b × Icc a b => fun ω =>
    |scoreStar D p.1.val ω-scoreStar D p.2.val ω|) ω

theorem scoreStar_increment (D : Trial) (q z t : Level) (ω : Path.Point D) :
    scoreStar D q ω-scoreStar D z ω =
      2*⟪Path.x D q ω-Path.x D z ω,Path.residual D t ω⟫_ℝ +
        ‖Path.x D t ω-Path.x D z ω‖^2 - ‖Path.x D t ω-Path.x D q ω‖^2 := by
  unfold scoreStar Path.residual
  simp only [inner_sub_left,inner_sub_right,norm_sub_sq_real]
  rw [real_inner_comm (Path.x D q ω) (Path.x D t ω),
    real_inner_comm (Path.x D z ω) (Path.x D t ω)]
  ring

theorem measurable_scoreStar (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    Measurable (scoreStar D q) := by
  have hs : Measurable (fun ω : Path.Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hy : Measurable (Path.spin D) :=
    (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt D.N)⁻¹ • spinVector σ)).comp
      (measurable_snd.comp hs)
  have hx := Path.xMeas hN ht q
  exact (measurable_const.mul (hx.inner (𝕜 := ℝ) hy)).sub (hx.norm.pow_const 2)

theorem measurable_scoreOscillation (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a b : Level} (hab : a ≤ b) : Measurable (scoreOscillation D a b) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  let F := fun (p : Icc a b × Icc a b) (ω : Path.Point D) =>
    |scoreStar D p.1.val ω-scoreStar D p.2.val ω|
  have hc (ω : Path.Point D) : Continuous (fun q => scoreStar D q ω) := by
    unfold scoreStar
    exact (continuous_const.mul ((Path.xCont hN ht ω).inner continuous_const)).sub
      ((Path.xCont hN ht ω).norm.pow 2)
  apply Path.peakMeas (F := F)
  · intro ω
    exact ((hc ω).comp (continuous_subtype_val.comp continuous_fst) |>.sub
      ((hc ω).comp (continuous_subtype_val.comp continuous_snd))).abs
  · exact fun p => ((measurable_scoreStar D hN ht p.1.val).sub
      (measurable_scoreStar D hN ht p.2.val)).abs

private theorem scoreOscillation_nonneg (D : Trial) {a b : Level} (hab : a ≤ b)
    (ω : Path.Point D) : 0 ≤ scoreOscillation D a b ω := by
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  let F := fun p : Icc a b × Icc a b =>
    |scoreStar D p.1.val ω-scoreStar D p.2.val ω|
  have hb : BddAbove (range F) := by
    refine ⟨6,forall_mem_range.mpr fun p => ?_⟩
    have h (q : Level) : ‖scoreStar D q ω‖ ≤ 3 := by
      unfold scoreStar
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul,Real.norm_ofNat,Real.norm_of_nonneg (sq_nonneg _)]
      have hs := (abs_real_inner_le_norm (Path.x D q ω) (Path.spin D ω)).trans
        (mul_le_mul_of_nonneg_right (Path.meanNorm D q ω) (norm_nonneg _))
      rw [Path.spinNorm,mul_one] at hs
      have hx := pow_le_pow_left₀ (norm_nonneg _) (Path.meanNorm D q ω) 2
      rw [Real.norm_eq_abs]
      linarith only [hs,hx]
    change |scoreStar D p.1.val ω-scoreStar D p.2.val ω| ≤ 6
    have h₁ : |scoreStar D p.1.val ω| ≤ 3 := h p.1.val
    have h₂ : |scoreStar D p.2.val ω| ≤ 3 := h p.2.val
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
  exact (abs_nonneg _).trans (le_ciSup hb (i,i))

private theorem disp_mono (D : Trial) {a b t : Level} (hab : a ≤ b) (hbt : b ≤ t)
    (ω : Path.Point D) : Path.disp D a b ω ≤ Path.disp D a t ω := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  exact ciSup_le fun i => Path.leDisp D ω (⟨i.val,i.property.1,i.property.2.trans hbt⟩ : Icc a t)

private theorem squareDistance_from_disp (D : Trial) {a t : Level}
    (q z : Icc a t) (ω : Path.Point D) :
    ‖Path.x D q.val ω-Path.x D z.val ω‖^2 ≤ 4*Path.disp D a t ω := by
  let x := Path.x D q.val ω
  let y := Path.x D z.val ω
  let c := Path.x D a ω
  have ht : ‖x-y‖ ≤ ‖x-c‖+‖y-c‖ := by
    rw [← sub_sub_sub_cancel_right x y c]
    exact norm_sub_le _ _
  have hp := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hq : ‖x-c‖^2 ≤ Path.disp D a t ω := Path.leDisp D ω q
  have hz : ‖y-c‖^2 ≤ Path.disp D a t ω := Path.leDisp D ω z
  change ‖x-y‖^2 ≤ _
  nlinarith only [hp,hq,hz,sq_nonneg (‖x-c‖-‖y-c‖)]

private theorem normFromPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hm : Measurable U) (hn : ∀ ω, 0 ≤ U ω) {C : ℝ} (hC : 0 ≤ C)
    {k : ℕ} (hk : 0 < k) (hp : (∫ ω, U ω^k ∂P) ≤ C^k) :
    lpNorm U (k:ENNReal) P ≤ C := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hk.ne') (by finiteness)
    hm.aestronglyMeasurable,ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast,Real.norm_of_nonneg (hn _)]
  refine (Real.rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (hn ω) _) hp (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul hC,mul_inv_cancel₀ (by exact_mod_cast hk.ne'),Real.rpow_one]

theorem scoreOscillation_moment (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a b t : Level} (hab : a ≤ b) (hbt : b < t)
    {W : ℝ} (hw : W ∈ Ioc (0:ℝ) 1) (k : ℕ) (hk : 2 ≤ k) :
    lpNorm (scoreOscillation D a b) (k:ENNReal) (Path.law D) ≤
      8*W + 6*lpNorm (Path.disp D a t) (k:ENNReal) (Path.law D) +
        2*(4320*k/(elapsedClock D b t*W)) := by
  obtain ⟨U,hUm,hU0,hU,hUp⟩ := Path.maximal hN ht hab hbt hw
  let B := Path.disp D a t
  let P := Path.law D
  have hat := hab.trans hbt.le
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  have hosc (ω : Path.Point D) : ‖scoreOscillation D a b ω‖ ≤ 8*W+6*B ω+2*U ω := by
    rw [Real.norm_of_nonneg (scoreOscillation_nonneg D hab ω)]
    apply ciSup_le
    intro p
    let q : Level := p.1.val
    let z : Level := p.2.val
    have hq : q ∈ Icc a b := p.1.property
    have hz : z ∈ Icc a b := p.2.property
    have hq' := hU ω q hq
    have hz' := hU ω z hz
    have hproj : 2*|⟪Path.x D q ω-Path.x D z ω,Path.residual D t ω⟫_ℝ| ≤
        8*W+2*B ω+2*U ω := by
      rw [← sub_sub_sub_cancel_right (Path.x D q ω) (Path.x D z ω) (Path.x D a ω),
        inner_sub_left]
      have hd := disp_mono D hab hbt.le ω
      have hc := abs_sub
        ⟪Path.x D q ω-Path.x D a ω,Path.residual D t ω⟫_ℝ
        ⟪Path.x D z ω-Path.x D a ω,Path.residual D t ω⟫_ℝ
      change Path.disp D a b ω ≤ B ω at hd
      linarith only [hd,hq',hz',hc]
    have hdq : ‖Path.x D t ω-Path.x D q ω‖^2 ≤ 4*B ω :=
      squareDistance_from_disp D ⟨t,hat,le_rfl⟩ ⟨q,hq.1,hq.2.trans hbt.le⟩ ω
    have hdz : ‖Path.x D t ω-Path.x D z ω‖^2 ≤ 4*B ω :=
      squareDistance_from_disp D ⟨t,hat,le_rfl⟩ ⟨z,hz.1,hz.2.trans hbt.le⟩ ω
    have hdiff : |‖Path.x D t ω-Path.x D z ω‖^2-‖Path.x D t ω-Path.x D q ω‖^2| ≤ 4*B ω :=
      abs_le.mpr ⟨by linarith only [hdq,sq_nonneg ‖Path.x D t ω-Path.x D z ω‖],
        by linarith only [hdz,sq_nonneg ‖Path.x D t ω-Path.x D q ω‖]⟩
    change |scoreStar D q ω-scoreStar D z ω| ≤ _
    rw [scoreStar_increment D q z t ω,add_sub_assoc]
    have hh := abs_add_le (2*⟪Path.x D q ω-Path.x D z ω,Path.residual D t ω⟫_ℝ)
      (‖Path.x D t ω-Path.x D z ω‖^2-‖Path.x D t ω-Path.x D q ω‖^2)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    linarith only [hh,hproj,hdiff]
  have hBp : MemLp B (k:ENNReal) P := by
    apply MemLp.of_bound (Path.dispMeas hN ht hat).aestronglyMeasurable 4
    exact .of_forall fun ω => by
      have hn := (sq_nonneg _).trans (Path.leDisp D ω (⟨a,le_rfl,hat⟩ : Icc a t))
      rw [Real.norm_of_nonneg hn]
      have h (q : Icc a t) : ‖Path.x D q.val ω - Path.x D a ω‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith only [Path.meanNorm D q.val ω,Path.meanNorm D a ω])
      let _ : Nonempty (Icc a t) := ⟨⟨a,le_rfl,hat⟩⟩
      exact ciSup_le fun q => (pow_le_pow_left₀ (norm_nonneg _) (h q) 2).trans_eq (by norm_num)
  have hUp' : MemLp U (k:ENNReal) P := MemLp.of_bound hUm.aestronglyMeasurable 8
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hU0 ω).1]; exact (hU0 ω).2)
  have hC : 0 ≤ 4320*(k:ℝ)/(elapsedClock D b t*W) :=
    div_nonneg (by positivity) (mul_nonneg (Path.positive ht hbt).le hw.1.le)
  have hu := normFromPower hUm (fun ω => (hU0 ω).1) hC (by omega) (hUp k hk)
  have hkp : (1:ENNReal) ≤ (k:ENNReal) := by exact_mod_cast (show 1 ≤ k by omega)
  let C : Path.Point D → ℝ := fun _ => 8*W
  have hCp : MemLp C (k:ENNReal) P := memLp_const _
  have hB' := hBp.const_mul (6:ℝ)
  have hU' := hUp'.const_mul (2:ℝ)
  have hmono := lpNorm_mono_real (f := scoreOscillation D a b)
    ((hCp.add hB').add hU') hosc
  refine hmono.trans ((lpNorm_add_le (hCp.add hB') hkp).trans ?_)
  have h₁ := lpNorm_add_le (g := (6:ℝ) • B) hCp hkp
  change lpNorm (C+(6:ℝ) • B) (k:ENNReal) P + lpNorm ((2:ℝ) • U) (k:ENNReal) P ≤ _
  rw [lpNorm_const_smul] at h₁ ⊢
  have h₂ : lpNorm C (k:ENNReal) P = 8*W := by
    unfold C
    rw [lpNorm_const' (ne_of_gt (zero_lt_one.trans_le hkp)) (by finiteness)]
    simp [P,Real.norm_of_nonneg (show 0 ≤ 8*W from mul_nonneg (by norm_num) hw.1.le)]
  rw [h₂] at h₁
  simp only [coe_nnnorm,Real.norm_ofNat] at h₁ ⊢
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left hu (by norm_num))

end
end SKSharp.Energy
