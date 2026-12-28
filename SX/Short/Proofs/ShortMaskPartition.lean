module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

variable {s : SKSharp.ShortScope} {n : ℕ}

private theorem ae_of_le' {μ ν : Measure SKUpper.Level} (h : μ ≤ ν)
    {p : SKUpper.Level → Prop} (hp : ∀ᵐ q ∂ν, p q) : ∀ᵐ q ∂μ, p q :=
  ae_mono h hp

private theorem hardStart_eq (x : SKSharp.ShortCase s n) :
    SKUpper.hardStart x.D.N = x.r ^ 2 := rfl

private theorem r_pos (x : SKSharp.ShortCase s n) : 0 < x.r :=
  SKSharp.radius_pos x.D.positiveSize

private theorem hardStart_pos (x : SKSharp.ShortCase s n) : 0 < SKUpper.hardStart x.D.N := by
  rw [hardStart_eq]
  exact pow_pos (r_pos x) 2

private theorem A_ge (x : SKSharp.ShortCase s n) : 16 ≤ x.A := x.geometry.1

private theorem hardStart_le_rho (x : SKSharp.ShortCase s n) :
    SKUpper.hardStart x.D.N ≤ x.D.ρ := by
  have h := (le_div_iff₀ (hardStart_pos x)).mp (A_ge x)
  linarith [hardStart_pos x]

private theorem rho_pos (x : SKSharp.ShortCase s n) : 0 < x.D.ρ :=
  lt_of_lt_of_le (hardStart_pos x) (hardStart_le_rho x)

private theorem r_sq_le_rho (x : SKSharp.ShortCase s n) : x.r ^ 2 ≤ x.D.ρ := by
  rw [← hardStart_eq]
  exact hardStart_le_rho x

private theorem ell_def (x : SKSharp.ShortCase s n) :
    SKSharp.BudgetScale.ell x.D.N = 1 - Real.log x.r := rfl

private theorem ceiling_nonneg (x : SKSharp.ShortCase s n) (j : ℕ) : 0 ≤ x.ceiling j := by
  have hA : 0 ≤ x.A := by linarith [A_ge x]
  show 0 ≤ (9/4 : ℝ) * x.r * x.A ^ (49/50 : ℝ) * (2:ℝ) ^ j
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (r_pos x).le)
    (Real.rpow_nonneg hA _)) (pow_nonneg (by norm_num) _)

private theorem ceiling_double (x : SKSharp.ShortCase s n) {j m : ℕ} (h : j < m) :
    x.ceiling j ≤ x.ceiling m / 2 := by
  have hA : 0 ≤ x.A := by linarith [A_ge x]
  have hK : 0 ≤ x.r * x.A ^ (49/50 : ℝ) := mul_nonneg (r_pos x).le (Real.rpow_nonneg hA _)
  have h2 : (2:ℝ) ^ j * 2 ≤ (2:ℝ) ^ m := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  show (9/4 : ℝ) * x.r * x.A ^ (49/50 : ℝ) * (2:ℝ) ^ j ≤
    (9/4 : ℝ) * x.r * x.A ^ (49/50 : ℝ) * (2:ℝ) ^ m / 2
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

private theorem shell_index {ρ r dev L : ℝ} {j : ℕ} (hρ : 0 < ρ) (hr : 0 < r)
    (hρr : r ^ 2 ≤ ρ) (hL : L = 1 - Real.log r) (hdev1 : dev ≤ 1)
    (hdev : ρ * ((2:ℝ) ^ j) ^ 2 < dev) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ ⌊2 * L⌋₊ ∧ (2:ℝ) ^ m ≤ 2 / r ∧ j < m ∧
      ρ * ((2:ℝ) ^ m) ^ 2 / 4 < dev ∧ dev ≤ ρ * ((2:ℝ) ^ m) ^ 2 := by
  have hex : ∃ m : ℕ, dev ≤ ρ * ((2:ℝ) ^ m) ^ 2 := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (dev / ρ) (by norm_num : (1:ℝ) < 4)
    refine ⟨m, ?_⟩
    have h4 : ((2:ℝ) ^ m) ^ 2 = (4:ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    have := (div_lt_iff₀ hρ).mp hm
    linarith
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, dev ≤ ρ * ((2:ℝ) ^ m) ^ 2 ∧
      ∀ k < m, ¬ dev ≤ ρ * ((2:ℝ) ^ k) ^ 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hj : j < m := by
    by_contra hcon
    have hcon' : m ≤ j := not_lt.mp hcon
    have h1 : (2:ℝ) ^ m ≤ (2:ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hcon'
    have h2 : ((2:ℝ) ^ m) ^ 2 ≤ ((2:ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ρ * ((2:ℝ) ^ m) ^ 2 ≤ ρ * ((2:ℝ) ^ j) ^ 2 := mul_le_mul_of_nonneg_left h2 hρ.le
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hlow : ρ * ((2:ℝ) ^ k) ^ 2 < dev := not_le.mp (hmin k (Nat.lt_succ_self k))
  have hlow' : ρ * ((2:ℝ) ^ (k + 1)) ^ 2 / 4 < dev := by
    have e : ρ * ((2:ℝ) ^ (k + 1)) ^ 2 / 4 = ρ * ((2:ℝ) ^ k) ^ 2 := by ring
    rw [e]
    exact hlow
  have hsq : r ^ 2 * ((2:ℝ) ^ k) ^ 2 ≤ ρ * ((2:ℝ) ^ k) ^ 2 :=
    mul_le_mul_of_nonneg_right hρr (sq_nonneg _)
  have hrk : (r * (2:ℝ) ^ k) ^ 2 < 1 := by
    have e : (r * (2:ℝ) ^ k) ^ 2 = r ^ 2 * ((2:ℝ) ^ k) ^ 2 := by ring
    rw [e]
    linarith [hlow.trans_le hdev1]
  have hrk' : r * (2:ℝ) ^ k < 1 := by
    have hnn : 0 ≤ r * (2:ℝ) ^ k := by positivity
    nlinarith
  have hshell : (2:ℝ) ^ (k + 1) ≤ 2 / r := by
    rw [le_div_iff₀ hr, pow_succ]
    nlinarith
  have hfl : k + 1 ≤ ⌊2 * L⌋₊ := by
    have hpos : 0 < (2:ℝ) ^ (k + 1) * r := by positivity
    have hle : (2:ℝ) ^ (k + 1) * r ≤ 2 := (le_div_iff₀ hr).mp hshell
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) hr.ne', Real.log_pow] at hlog
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_two_lt_d9
    have hc : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    apply Nat.le_floor
    push_cast at hlog hc ⊢
    rw [hL]
    nlinarith [mul_nonneg hc (le_of_lt (lt_of_le_of_lt (by norm_num) h2))]
  exact ⟨k + 1, by omega, hfl, hshell, hj, hlow', hm⟩

private theorem mem_good_iff (x : SKSharp.ShortCase s n) (m : ℕ) (q : SKUpper.Level) :
    q ∈ x.good m ↔
      |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1| ≤
        x.D.ρ * ((2:ℝ) ^ m) ^ 2 :=
  Iff.rfl

private theorem mem_levelSet_iff (x : SKSharp.ShortCase s n) (m : ℕ) (q : SKUpper.Level) :
    q ∈ x.levelSet m ↔
      varianceMap x.D q ∈ scalarNearBand x.D x.i s.K.far ∧
      x.D.ρ * ((2:ℝ) ^ m) ^ 2 / 4 <
        |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1| ∧
      q ∈ x.good m ∧ |rightCurvature x.D (varianceMap x.D q)| ≤ x.ceiling m / 2 :=
  Iff.rfl

private theorem mem_shells_iff (x : SKSharp.ShortCase s n) (m : ℕ) :
    m ∈ x.shells ↔
      (1 ≤ m ∧ m ≤ ⌊2 * SKSharp.BudgetScale.ell x.D.N⌋₊) ∧ (2:ℝ) ^ m ≤ 2 / x.r := by
  unfold SKSharp.ShortCase.shells
  rw [Finset.mem_filter, Finset.mem_Icc]

private theorem rangeJ_of_floor (x : SKSharp.ShortCase s n) {m : ℕ}
    (hm : m ≤ ⌊2 * SKSharp.BudgetScale.ell x.D.N⌋₊) : x.rangeJ m := by
  have hL : 1 ≤ SKSharp.BudgetScale.ell x.D.N := SKSharp.BudgetScale.ell_ge_one x.D.positiveSize
  have h0 : (0:ℝ) ≤ 2 * SKSharp.BudgetScale.ell x.D.N := by linarith
  have h1 : (m:ℝ) ≤ 2 * SKSharp.BudgetScale.ell x.D.N :=
    le_trans (Nat.cast_le.mpr hm) (Nat.floor_le h0)
  show (m:ℝ) ≤ (2 * (s.Cv + 1)) * SKSharp.BudgetScale.ell x.D.N
  nlinarith [mul_nonneg s.cv.le (show (0:ℝ) ≤ SKSharp.BudgetScale.ell x.D.N by linarith)]

private theorem vm_cont (x : SKSharp.ShortCase s n) : Continuous (varianceMap x.D) :=
  x.near.2.2.1

private theorem vm_strictMono (x : SKSharp.ShortCase s n) : StrictMono (varianceMap x.D) :=
  x.near.2.1

private theorem scalarNear_meas (x : SKSharp.ShortCase s n) :
    MeasurableSet (scalarNearBand x.D x.i s.K.far) :=
  x.near.1.2.2.1

private theorem curv_contOn (x : SKSharp.ShortCase s n) :
    ContinuousOn (rightCurvature x.D) (closure (scalarNearBand x.D x.i s.K.far)) :=
  x.near.1.2.2.2.1

private theorem K_cont (x : SKSharp.ShortCase s n) :
    Continuous (fun q : SKUpper.Level => imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ)) := by
  have hd : 0 < scalarSpeed x.D := x.geometry.2.1.2.2.1
  have hpos : 0 < Real.sqrt (scalarSpeed x.D) := Real.sqrt_pos.2 hd
  have hK : ContinuousOn (imageMultiplier x.D) (Set.Icc (0:ℝ) 1) :=
    (FRSB.continuousOn_GammaPrime (Real.sqrt (scalarSpeed x.D)) hpos.ne' (imageProfile x.D)).congr
      (fun q _ => HexagonPaper.scalarVarianceK_eq_GammaPrime (scalarSpeed x.D) hd (imageProfile x.D) q)
  have hval : Continuous (fun q : SKUpper.Level => ((varianceMap x.D q : SKUpper.Level) : ℝ)) :=
    continuous_subtype_val.comp (vm_cont x)
  exact hK.comp_continuous hval (fun q => (varianceMap x.D q).property)

private theorem good_meas (x : SKSharp.ShortCase s n) (m : ℕ) : MeasurableSet (x.good m) := by
  have hF : Continuous (fun q : SKUpper.Level =>
      |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1|) :=
    ((K_cont x).sub continuous_const).abs
  exact measurableSet_le hF.measurable measurable_const

private theorem lower_meas (x : SKSharp.ShortCase s n) (m : ℕ) :
    MeasurableSet {q : SKUpper.Level | x.D.ρ * ((2:ℝ) ^ m) ^ 2 / 4 <
      |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1|} :=
  measurableSet_lt measurable_const (((K_cont x).sub continuous_const).abs.measurable)

private theorem curv_closed (x : SKSharp.ShortCase s n) (c : ℝ) :
    IsClosed (varianceMap x.D ⁻¹' closure (scalarNearBand x.D x.i s.K.far) ∩
      (fun q : SKUpper.Level => rightCurvature x.D (varianceMap x.D q)) ⁻¹' {y : ℝ | |y| ≤ c}) := by
  have hf : ContinuousOn (fun q : SKUpper.Level => rightCurvature x.D (varianceMap x.D q))
      (varianceMap x.D ⁻¹' closure (scalarNearBand x.D x.i s.K.far)) :=
    (curv_contOn x).comp (vm_cont x).continuousOn (fun q hq => hq)
  exact hf.preimage_isClosed_of_isClosed (isClosed_closure.preimage (vm_cont x))
    (isClosed_le continuous_abs continuous_const)

private theorem levelSet_meas (x : SKSharp.ShortCase s n) (m : ℕ) :
    MeasurableSet (x.levelSet m) := by
  have hI : MeasurableSet (varianceMap x.D ⁻¹' scalarNearBand x.D x.i s.K.far) :=
    (vm_cont x).measurable (scalarNear_meas x)
  have hEq : x.levelSet m =
      ((varianceMap x.D ⁻¹' scalarNearBand x.D x.i s.K.far ∩
        (varianceMap x.D ⁻¹' closure (scalarNearBand x.D x.i s.K.far) ∩
          (fun q : SKUpper.Level => rightCurvature x.D (varianceMap x.D q)) ⁻¹'
            {y : ℝ | |y| ≤ x.ceiling m / 2})) ∩
        {q : SKUpper.Level | x.D.ρ * ((2:ℝ) ^ m) ^ 2 / 4 <
          |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1|}) ∩
        x.good m := by
    ext q
    constructor
    · intro hq
      obtain ⟨h1, h2, h3, h4⟩ := (mem_levelSet_iff x m q).mp hq
      exact ⟨⟨⟨h1, ⟨subset_closure h1, h4⟩⟩, h2⟩, h3⟩
    · rintro ⟨⟨⟨h1, ⟨_, h4⟩⟩, h2⟩, h3⟩
      exact (mem_levelSet_iff x m q).mpr ⟨h1, h2, h3, h4⟩
  rw [hEq]
  exact (((hI.inter (curv_closed x (x.ceiling m / 2)).measurableSet).inter
    (lower_meas x m)).inter (good_meas x m))

private theorem levelSet_disj (x : SKSharp.ShortCase s n) {a b : ℕ} (h : a < b) :
    Disjoint (x.levelSet a) (x.levelSet b) := by
  rw [Set.disjoint_left]
  intro q ha hb
  have ha' := (mem_levelSet_iff x a q).mp ha
  have hb' := (mem_levelSet_iff x b q).mp hb
  have hga := (mem_good_iff x a q).mp ha'.2.2.1
  have hlb := hb'.2.1
  have hpow : (2:ℝ) ^ (a + 1) ≤ (2:ℝ) ^ b := pow_le_pow_right₀ (by norm_num) h
  have hsq : ((2:ℝ) ^ (a + 1)) ^ 2 ≤ ((2:ℝ) ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) hpow 2
  have hρ : 0 ≤ x.D.ρ := (rho_pos x).le
  have hmul : x.D.ρ * ((2:ℝ) ^ (a + 1)) ^ 2 ≤ x.D.ρ * ((2:ℝ) ^ b) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hρ
  have e : x.D.ρ * ((2:ℝ) ^ (a + 1)) ^ 2 = 4 * (x.D.ρ * ((2:ℝ) ^ a) ^ 2) := by ring
  linarith

private theorem hardNear_eq_pre (x : SKSharp.ShortCase s n) :
    hardNear x.D x.i s.K.far = varianceMap x.D ⁻¹' scalarNearBand x.D x.i s.K.far := by
  ext q
  constructor
  · intro hq
    exact ⟨q, hq, rfl⟩
  · intro hq
    obtain ⟨p, hp, hpq⟩ := hq
    rw [show p = q from (vm_strictMono x).injective hpq] at hp
    exact hp

private theorem hardNear_meas (x : SKSharp.ShortCase s n) :
    MeasurableSet (hardNear x.D x.i s.K.far) := by
  rw [hardNear_eq_pre x]
  exact (vm_cont x).measurable (scalarNear_meas x)

private theorem phys_meas : MeasurableSet physicalInterior := by
  unfold physicalInterior
  exact (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
    (measurableSet_lt continuous_subtype_val.measurable measurable_const)

private theorem cover_point (x : SKSharp.ShortCase s n) (j : ℕ) (b : ℝ)
    (hb : b ≤ x.ceiling j) (q : SKUpper.Level)
    (h1 : |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1| ≤ 1)
    (h2 : |rightCurvature x.D (varianceMap x.D q)| ≤ b)
    (h3 : q ∈ hardNear x.D x.i s.K.far) (hnot : q ∉ x.good j) : q ∈ x.removed := by
  have hnot' : ¬ (|imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1| ≤
      x.D.ρ * ((2:ℝ) ^ j) ^ 2) := fun h => hnot ((mem_good_iff x j q).mpr h)
  obtain ⟨m, hm1, hmfl, hshell, hjm, hlow, hup⟩ :=
    shell_index (ρ := x.D.ρ) (r := x.r) (L := SKSharp.BudgetScale.ell x.D.N)
      (rho_pos x) (r_pos x) (r_sq_le_rho x) (ell_def x) h1 (not_le.mp hnot')
  have hmS : m ∈ x.shells := (mem_shells_iff x m).mpr ⟨⟨hm1, hmfl⟩, hshell⟩
  have hL : q ∈ x.levelSet m := (mem_levelSet_iff x m q).mpr
    ⟨Set.mem_image_of_mem _ h3, hlow, (mem_good_iff x m q).mpr hup,
      h2.trans (hb.trans (ceiling_double x hjm))⟩
  exact Set.mem_iUnion₂.mpr ⟨m, hmS, hL⟩

private theorem cover_ae (x : SKSharp.ShortCase s n) {j : ℕ} {E : Set SKUpper.Level} {b : ℝ}
    (hcap : ∀ᵐ q ∂x.η₀, |imageMultiplier x.D ((varianceMap x.D q : SKUpper.Level) : ℝ) - 1| ≤ 1)
    (hT : x.Tests j E b) :
    ∀ᵐ q ∂(x.η₀.restrict E), q ∉ x.good j → q ∈ x.removed := by
  obtain ⟨_, _, _, _, hbc, hae⟩ := hT
  have hS : MeasurableSet (hardNear x.D x.i s.K.far ∩ physicalInterior) :=
    (hardNear_meas x).inter phys_meas
  have hη : ∀ᵐ q ∂x.η₀, q ∈ hardNear x.D x.i s.K.far :=
    (ae_of_le' x.geometry.2.2.2.2.2.1
      (ae_restrict_mem (μ := freeMeasure x.D) hS)).mono fun q hq => hq.1
  have hall := (ae_of_le' (Measure.restrict_le_self (μ := x.η₀) (s := E))
    (hcap.and hη)).and hae
  exact hall.mono fun q hq hnot => cover_point x j b hbc q hq.1.1 hq.2 hq.1.2 hnot

private theorem caps_slice (x : SKSharp.ShortCase s n) (m : ℕ) (hm : m ∈ x.shells) :
    x.Caps (x.slice m) m (x.ceiling m / 2) := by
  obtain ⟨⟨_, hfl⟩, _⟩ := (mem_shells_iff x m).mp hm
  refine ⟨rangeJ_of_floor x hfl, Measure.restrict_le_self, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (ceiling_nonneg x m) (by norm_num)
  · have := ceiling_nonneg x m
    linarith
  · exact (ae_restrict_mem (μ := x.η₀) (levelSet_meas x m)).mono
      fun q hq => ((mem_levelSet_iff x m q).mp hq).2.2.2
  · exact (ae_restrict_mem (μ := x.η₀) (levelSet_meas x m)).mono
      fun q hq => ((mem_levelSet_iff x m q).mp hq).2.2.1

private theorem caps_take (x : SKSharp.ShortCase s n) {j : ℕ} {E : Set SKUpper.Level} {b : ℝ}
    (hT : x.Tests j E b) : x.Caps (x.take E j) j b := by
  obtain ⟨htest, _, hne, hb0, hbc, hae⟩ := hT
  refine ⟨?_, ?_, hb0, hbc, ?_, ?_⟩
  · exact SKSharp.UpperFlank.short_mean_test_index x.D s.cv x.near (hardStart_le_rho x) x.band
      htest hne
  · exact Measure.restrict_le_self.trans Measure.restrict_le_self
  · exact ae_of_le' Measure.restrict_le_self hae
  · exact ae_restrict_mem (μ := x.η₀.restrict E) (good_meas x j)

public theorem ShortMaskPartition : SKSharp.ShortMaskPartitionStatement := by
  unfold SKSharp.ShortMaskPartitionStatement
  intro s n x hcap
  refine
    { meas := fun m => ⟨levelSet_meas x m, good_meas x m⟩
      disj := ?_
      caps := fun m hm => caps_slice x m hm
      cover := fun j E b hT => ⟨caps_take x hT, cover_ae x hcap hT⟩ }
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact levelSet_disj x h
  · exact (levelSet_disj x h).symm

end SKSharp.Short.Proofs
