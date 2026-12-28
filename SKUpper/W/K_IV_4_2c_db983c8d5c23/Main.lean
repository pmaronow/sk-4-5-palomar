module
public import SKUpper.Statements.IV.CompleteShellPriceParts

public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

lemma balance_absorb_two_ninth {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : s ≤ a + b * s ^ (2/9 : ℝ)) : s ≤ 2*a + (2*b)^(9/7 : ℝ) := by
  by_cases hsmall : s ≤ 2*a
  · have hp : 0 ≤ s^(2/9 : ℝ) := Real.rpow_nonneg hs _
    have hpow : 0 ≤ (2*b)^(9/7 : ℝ) := Real.rpow_nonneg (by positivity) _
    linarith
  · have hlarge : 2*a < s := lt_of_not_ge hsmall
    have hspos : 0 < s := lt_of_le_of_lt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) hlarge
    have htp : 0 < s^(2/9 : ℝ) := Real.rpow_pos_of_pos hspos _
    have hmul : s ≤ (2*b)*s^(2/9 : ℝ) := by nlinarith [h]
    have heq : s^(7/9 : ℝ) * s^(2/9 : ℝ) = s := by
      rw [← Real.rpow_add hspos]
      norm_num
    have hbase' : s / s^(2/9 : ℝ) ≤ 2*b := by
      apply (div_le_iff₀ htp).2
      nlinarith [hmul]
    have hdiv : s / s^(2/9 : ℝ) = s^(7/9 : ℝ) := by
      field_simp [ne_of_gt htp]
      nlinarith [heq]
    have hbase : s^(7/9 : ℝ) ≤ 2*b := hdiv.symm ▸ hbase'
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ s^(7/9 : ℝ)) hbase
      (by norm_num : 0 ≤ (9/7 : ℝ))
    have hpowEq : (s^(7/9 : ℝ))^(9/7 : ℝ) = s := by
      rw [show (9/7 : ℝ) = (7/9 : ℝ)⁻¹ by norm_num]
      exact Real.rpow_rpow_inv (le_of_lt hspos) (by norm_num : (7/9 : ℝ) ≠ 0)
    rw [hpowEq] at hpow
    exact le_trans hpow (by linarith)

lemma logSize_ge_one_aux (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have := Real.log_nonneg (show (1:ℝ) ≤ 2 + (N:ℝ) by linarith)
  linarith

lemma shell_sub_cdf {D : Trial} {i m : ℕ} {far : ℝ} :
    farShell D i m far ⊆ cdfBand D i := by
  intro q hq
  simp only [farShell, Set.mem_inter_iff] at hq
  exact hq.1

lemma shell_coord {D : Trial} {i m : ℕ} {far : ℝ} {q : Level} (hq : q ∈ farShell D i m far) :
    farRadius m ≤ (varianceMap D q : ℝ) ∧ (varianceMap D q : ℝ) ≤ 2 * farRadius m := by
  simp only [farShell, farRadius, Set.mem_inter_iff, Set.mem_setOf_eq] at hq ⊢
  obtain ⟨_, _, _, _, _, h5, h6⟩ := hq
  exact ⟨h5, h6.le⟩

lemma hull_interval_bounds (D : Trial) (i m : ℕ) (far η w : ℝ) (hw0 : 0 ≤ w)
    (hw : ∀ x ∈ farBalanceHull D i m far η, ∀ y ∈ farBalanceHull D i m far η,
      |(x : ℝ) - y| ≤ w) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ hi - lo ≤ w ∧
      ∀ q ∈ farShell D i m far ∩ (varianceMap D ⁻¹' farBalanceHull D i m far η),
        lo ≤ (varianceMap D q : ℝ) ∧ (varianceMap D q : ℝ) ≤ hi := by
  by_cases hA : (varianceMap D '' farShell D i m far ∩
      {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) = ∅
  · have hB : farBalanceHull D i m far η = ∅ := by
      unfold farBalanceHull
      dsimp only
      rw [if_pos hA]
    refine ⟨0, 0, le_rfl, by simpa using hw0, ?_⟩
    intro q hq
    have hq2 := hq.2
    rw [Set.mem_preimage, hB] at hq2
    exact absurd hq2 (Set.notMem_empty _)
  · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hA
    have hB : farBalanceHull D i m far η =
        Icc (sInf (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}))
          (sSup (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m})) := by
      unfold farBalanceHull
      dsimp only
      rw [if_neg hA]
    have hle : sInf (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) ≤
        sSup (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) :=
      (sInf_le hp).trans (le_sSup hp)
    refine ⟨((sInf (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) : Level) : ℝ),
        ((sSup (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) : Level) : ℝ),
        Subtype.coe_le_coe.2 hle, ?_, ?_⟩
    · have hmem1 : sInf (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) ∈
            farBalanceHull D i m far η := by
        rw [hB]; exact ⟨le_rfl, hle⟩
      have hmem2 : sSup (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) ∈
            farBalanceHull D i m far η := by
        rw [hB]; exact ⟨hle, le_rfl⟩
      have h := hw _ hmem1 _ hmem2
      have h3 : ((sSup (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) : Level) : ℝ) -
          ((sInf (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) : Level) : ℝ) ≤
          |((sInf (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) : Level) : ℝ) -
          ((sSup (varianceMap D '' farShell D i m far ∩
          {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}) : Level) : ℝ)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · intro q hq
      have hqB : varianceMap D q ∈ farBalanceHull D i m far η := hq.2
      rw [hB] at hqB
      exact ⟨Subtype.coe_le_coe.2 hqB.1, Subtype.coe_le_coe.2 hqB.2⟩

lemma price_one {D : Trial} {i : ℕ} {C k : ℝ} (hP : IntervalFamilyPriceOn D i C k)
    (hC : 0 ≤ C) (P : Set Level) (lo hi : ℝ) (hlh : lo ≤ hi) (hPsub : P ⊆ cdfBand D i)
    (hPc : ∀ q ∈ P, lo ≤ (varianceMap D q : ℝ) ∧ (varianceMap D q : ℝ) ≤ hi)
    (hmeas : MeasurableSet ((fun q : Level => (varianceMap D q : ℝ)) ⁻¹' Icc lo hi))
    (hMv : 0 < clockMass D.N D.β D.ρ * bandValue D.s i) :
    integratedVariance D ((freeMeasure D).restrict P) ≤
      C * logSize D.N ^ k * (1 / (clockMass D.N D.β D.ρ * bandValue D.s i)
        + (clockMass D.N D.β D.ρ * bandValue D.s i) ^ (-(2/3 : ℝ)) * (hi - lo) ^ (2/3 : ℝ)
          * ((freeMeasure D).restrict P).real univ ^ (1/3 : ℝ)) := by
  have hsub : P ⊆ (fun q : Level => (varianceMap D q : ℝ)) ⁻¹' Icc lo hi :=
    fun q hq => hPc q hq
  have hres : ((freeMeasure D).restrict P).restrict
      ((fun q : Level => (varianceMap D q : ℝ)) ⁻¹' Icc lo hi) = (freeMeasure D).restrict P := by
    rw [Measure.restrict_restrict hmeas, Set.inter_eq_right.2 hsub]
  have hcond : ∀ _j : Fin 1, lo ≤ hi ∧
      (freeMeasure D).restrict P ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      ((freeMeasure D).restrict P).restrict
        (BandIntervalAxis.scalar.coordinate D ⁻¹' Icc lo hi) = (freeMeasure D).restrict P := by
    intro _
    exact ⟨hlh, Measure.restrict_mono hPsub le_rfl, hres⟩
  have key := (hP BandIntervalAxis.scalar 1 (fun _ => (freeMeasure D).restrict P)
    (fun _ => lo) (fun _ => hi) hcond).2
  dsimp only at key
  simp only [Fin.sum_univ_one] at key
  have hlog : 0 ≤ logSize D.N := by linarith [logSize_ge_one_aux D.N]
  have hCL : 0 ≤ C * logSize D.N ^ k := mul_nonneg hC (Real.rpow_nonneg hlog _)
  refine le_trans key (mul_le_mul_of_nonneg_left ?_ hCL)
  refine add_le_add ?_ le_rfl
  refine div_le_div_of_nonneg_right ?_ hMv.le
  have hF : ∀ F : Finset (Fin 1), ((F.card : ℕ) : ℝ) ≤ 1 := fun F => by
    have : F.card ≤ 1 := (Finset.card_le_univ F).trans (by simp)
    exact_mod_cast this
  exact hF _

lemma flank_power {m e j y v : ℝ} (hm0 : 0 ≤ m) (hj : 0 < j) (hy : 0 < y) (hv : 0 < v)
    (hme : m ≤ e / (j ^ 2 * y)) (he : e ≤ y ^ 3 * v) :
    m ^ (1/3 : ℝ) * j ^ (2/3 : ℝ) ≤ y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ) := by
  have hu : m ≤ y ^ 2 * v / j ^ 2 := by
    calc m ≤ e / (j ^ 2 * y) := hme
      _ ≤ y ^ 3 * v / (j ^ 2 * y) := div_le_div_of_nonneg_right he (by positivity)
      _ = y ^ 2 * v / j ^ 2 := by rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have hm0' : 0 ≤ m := hm0
  have h13 : m ^ (1/3 : ℝ) ≤ (y ^ 2 * v / j ^ 2) ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow hm0' hu (by norm_num)
  have hy23 : (y ^ 2) ^ (1/3 : ℝ) = y ^ (2/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have hj23 : (j ^ 2) ^ (1/3 : ℝ) = j ^ (2/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; norm_num
  have hexp : (y ^ 2 * v / j ^ 2) ^ (1/3 : ℝ) * j ^ (2/3 : ℝ) = y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hv.le,
      hy23, hj23]
    exact div_mul_cancel₀ _ (by positivity)
  calc m ^ (1/3 : ℝ) * j ^ (2/3 : ℝ) ≤ (y ^ 2 * v / j ^ 2) ^ (1/3 : ℝ) * j ^ (2/3 : ℝ) :=
        mul_le_mul_of_nonneg_right h13 (by positivity)
    _ = y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ) := hexp

lemma core_identity {c y v : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    (2 * y / c) ^ (2/3 : ℝ) * (2 * v) ^ (1/3 : ℝ) =
      ((2 / c) ^ (2/3 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ)) * (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ)) := by
  rw [show 2 * y / c = (2 / c) * y by ring, Real.mul_rpow (by positivity) hy,
    Real.mul_rpow (by norm_num) hv]
  ring

lemma cube_identity {X v : ℝ} (hX : 0 < X) (hv : 0 < v) :
    ((X / v) ^ (1/3 : ℝ)) ^ (2/3 : ℝ) * v ^ (1/3 : ℝ) = X ^ (2/9 : ℝ) * v ^ (1/9 : ℝ) := by
  rw [← Real.rpow_mul (div_pos hX hv).le, show (1/3 : ℝ) * (2/3) = 2/9 by norm_num,
    Real.div_rpow hX.le hv.le]
  have h1 : v ^ (1/3 : ℝ) = v ^ (1/9 : ℝ) * v ^ (2/9 : ℝ) := by
    rw [← Real.rpow_add hv]; norm_num
  have hv2 : v ^ (2/9 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
  rw [h1, div_mul_eq_mul_div, div_eq_iff hv2]
  ring

lemma Mv_identity {M v : ℝ} (hM : 0 < M) (hv : 0 < v) :
    (M * v) ^ (-(2/3 : ℝ)) * v ^ (1/9 : ℝ) = M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) := by
  rw [Real.mul_rpow hM.le hv.le, mul_assoc, ← Real.rpow_add hv]
  norm_num

lemma tau_identity {M v : ℝ} (hM : 0 < M) (hv : 0 < v) :
    (M ^ (-(3/2 : ℝ)) * v ^ (-(2 : ℝ))) ^ (2/9 : ℝ) * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ))) =
      (M * v)⁻¹ := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hv.le, show (-(3/2 : ℝ)) * (2/9) = -(1/3) by norm_num,
    show (-(2 : ℝ)) * (2/9) = -(4/9) by norm_num]
  have hM1 : M ^ (-(1/3 : ℝ)) * M ^ (-(2/3 : ℝ)) = M⁻¹ := by
    rw [← Real.rpow_add hM, show -(1/3 : ℝ) + -(2/3) = -1 by norm_num, Real.rpow_neg_one]
  have hv1 : v ^ (-(4/9 : ℝ)) * v ^ (-(5/9 : ℝ)) = v⁻¹ := by
    rw [← Real.rpow_add hv, show -(4/9 : ℝ) + -(5/9) = -1 by norm_num, Real.rpow_neg_one]
  calc M ^ (-(1/3 : ℝ)) * v ^ (-(4/9 : ℝ)) * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)))
      = (M ^ (-(1/3 : ℝ)) * M ^ (-(2/3 : ℝ))) * (v ^ (-(4/9 : ℝ)) * v ^ (-(5/9 : ℝ))) := by ring
    _ = M⁻¹ * v⁻¹ := by rw [hM1, hv1]
    _ = (M * v)⁻¹ := (mul_inv M v).symm

lemma R_nine_sevenths {M v : ℝ} (hM : 0 < M) (hv : 0 < v) :
    (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ))) ^ (9/7 : ℝ) =
      M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ)) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hv.le]
  norm_num

lemma nine_sevenths_split {κ P R J : ℝ} (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hJ : 0 ≤ J) :
    (κ * (P * (R * J ^ (2/9 : ℝ)))) ^ (9/7 : ℝ) =
      κ ^ (9/7 : ℝ) * P ^ (9/7 : ℝ) * R ^ (9/7 : ℝ) * J ^ (2/7 : ℝ) := by
  rw [Real.mul_rpow hκ (by positivity), Real.mul_rpow hP (by positivity),
    Real.mul_rpow hR (by positivity), ← Real.rpow_mul hJ]
  norm_num
  ring

lemma real_mass_nonneg (μ : Measure Level) (s : Set Level) : 0 ≤ μ.real s := by
  unfold Measure.real
  exact ENNReal.toReal_nonneg

end SKUpper

open SKUpper

public theorem SKUpper.W.K_IV_4_2c_db983c8d5c23.main :
    SKUpper.CompleteShellPriceFarSublevelStatement → SKUpper.CompleteShellPriceFarBalanceStatement := by
  intro hSub
  unfold CompleteShellPriceFarBalanceStatement
  intro c C₀ k₀ C₁ k₁ hc hC₀ hk₀ hC₁ hk₁
  obtain ⟨K2, hK2⟩ : ∃ x : ℝ, x = (2 / c) ^ (2/3 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ) + 2 := ⟨_, rfl⟩
  have hK2p : 0 < K2 := by rw [hK2]; positivity
  obtain ⟨κ₂, hκ₂⟩ : ∃ x : ℝ, x = 2 * K2 * C₀ * C₁ ^ (2/9 : ℝ) := ⟨_, rfl⟩
  have hκ₂p : 0 < κ₂ := by rw [hκ₂]; positivity
  obtain ⟨κ₁, hκ₁⟩ : ∃ x : ℝ, x = 2 * (3 + K2) * C₀ := ⟨_, rfl⟩
  have hκ₁p : 0 < κ₁ := by rw [hκ₁]; positivity
  obtain ⟨κ₃, hκ₃⟩ : ∃ x : ℝ, x = κ₂ ^ (9/7 : ℝ) := ⟨_, rfl⟩
  have hκ₃p : 0 < κ₃ := by rw [hκ₃]; positivity
  refine ⟨κ₁ + κ₂ + κ₃, by positivity, 9/7 * (k₀ + k₁), by positivity, ?_⟩
  intro D i m far Δ r Cg hm hρ hΔ hpad hP hSt hGeo hcont
  dsimp only

  have hNpos : (0:ℝ) < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hsD : 0 < D.s := D.floorRange.1
  have hβD : 0 < D.β := D.positiveBeta
  have hv0 : 0 < bandValue D.s i := by
    unfold bandValue; exact mul_pos (by positivity) hsD
  have hM0 : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed; exact mul_pos hNpos (mul_pos (by positivity) hρ)
  have hj0 : 0 < farRadius m := by unfold farRadius; positivity
  have hℓ1 : 1 ≤ logSize D.N := logSize_ge_one_aux D.N
  have hℓ0 : 0 < logSize D.N := by linarith
  have hMv0 : 0 < clockMass D.N D.β D.ρ * bandValue D.s i := mul_pos hM0 hv0
  have hE0 : 0 ≤ farShellError D i m far Δ := by
    unfold farShellError
    dsimp only
    exact add_nonneg (add_nonneg (mul_nonneg hv0.le hpad)
      (div_nonneg (add_nonneg zero_le_one (div_nonneg hΔ hv0.le)) hM0.le))
      (mul_nonneg hρ.le (integral_nonneg fun _ => abs_nonneg _))
  have hS0 : 0 ≤ integratedVariance D ((freeMeasure D).restrict (farShell D i m far)) := by
    unfold integratedVariance
    exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _

  obtain ⟨e, he⟩ : ∃ x : ℝ, x = C₁ * logSize D.N ^ k₁ * (farShellError D i m far Δ +
      farRadius m * integratedVariance D ((freeMeasure D).restrict (farShell D i m far))) :=
    ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hℓ0.le _))
      (add_nonneg hE0 (mul_nonneg hj0.le hS0))
  have hDisE : farShellDisplacement D i m far ≤ e := by rw [he]; exact hSt i m hm
  obtain ⟨τ, hτ⟩ : ∃ x : ℝ, x = clockMass D.N D.β D.ρ ^ (-(3/2 : ℝ)) *
      bandValue D.s i ^ (-(2 : ℝ)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = e + τ := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; linarith
  obtain ⟨y, hy⟩ : ∃ x : ℝ, x = (X / bandValue D.s i) ^ (1/3 : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hcube : ((X / bandValue D.s i) ^ (1/3 : ℝ)) ^ (3:ℕ) = X / bandValue D.s i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hX0 hv0).le]; norm_num
  have hy3 : X = y ^ 3 * bandValue D.s i := by
    rw [hy, hcube, div_mul_cancel₀ _ hv0.ne']
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = farRadius m ^ 2 * y := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨hw, hcore, L', R', hU, hLRdisj, hLm, hRm, hLp, hRp, hmass⟩ :=
    hSub D i m far Δ r c Cg e η hm hc hη0 he0 hGeo hcont hDisE

  have hzero : (freeMeasure D).restrict (farShell D i m far) = 0 →
      integratedVariance D ((freeMeasure D).restrict (farShell D i m far)) = 0 ∧
        farShellDisplacement D i m far = 0 := by
    intro h0
    constructor
    · unfold integratedVariance; rw [h0]; simp
    · unfold farShellDisplacement; rw [h0]; simp
  refine ⟨hzero, ?_⟩

  set M := clockMass D.N D.β D.ρ with hMdef
  set v := bandValue D.s i with hvdef
  set j := farRadius m with hjdef
  set ℓ := logSize D.N with hℓdef
  set E₀ := farShellError D i m far Δ with hE₀def
  set A := farShell D i m far with hAdef
  set S := integratedVariance D ((freeMeasure D).restrict A) with hSdef
  set P0 := A ∩ (varianceMap D ⁻¹' farBalanceHull D i m far η) with hP0def
  set K : ℝ := 9/7 * (k₀ + k₁) with hKdef
  obtain ⟨G, hG⟩ : ∃ x : ℝ, x = C₀ * ℓ ^ k₀ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (C₁ * ℓ ^ k₁) ^ (2/9 : ℝ) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hτR : τ ^ (2/9 : ℝ) * R = (M * v)⁻¹ := by
    rw [hR, hτ]; exact tau_identity hM0 hv0
  have hMvid : (M * v) ^ (-(2/3 : ℝ)) * v ^ (1/9 : ℝ) = R := by
    rw [hR]; exact Mv_identity hM0 hv0
  have hZX : y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ) = X ^ (2/9 : ℝ) * v ^ (1/9 : ℝ) := by
    rw [hy]; exact cube_identity hX0 hv0

  have hφm : Measurable (varianceMap D) := hcont.measurable
  have hφm' : Measurable (fun q : Level => (varianceMap D q : ℝ)) :=
    measurable_subtype_coe.comp hφm
  have hWm : MeasurableSet (L' ∪ R') := hLm.union hRm
  have hLA : L' ⊆ A := fun q hq => by
    have hqU : q ∈ L' ∪ R' := Or.inl hq
    rw [hU] at hqU
    exact hqU.1
  have hRA : R' ⊆ A := fun q hq => by
    have hqU : q ∈ L' ∪ R' := Or.inr hq
    rw [hU] at hqU
    exact hqU.1
  have hP0A : P0 ⊆ A := fun q hq => hq.1
  have hWA : L' ∪ R' ⊆ A := Set.union_subset hLA hRA
  have hdisj : Disjoint P0 (L' ∪ R') := by
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have hqU := hq2
    rw [hU] at hqU
    exact hqU.2 hq1.2
  have hsplit : P0 ∪ (L' ∪ R') = A := by
    rw [hU]
    exact Set.inter_union_diff _ _
  have hmeas_split : (freeMeasure D).restrict A =
      (freeMeasure D).restrict P0 + (freeMeasure D).restrict (L' ∪ R') := by
    rw [← Measure.restrict_union hdisj hWm, hsplit]
  by_cases hint : Integrable (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D)
      ((freeMeasure D).restrict A)
  ·
    have hSsplit : S = integratedVariance D ((freeMeasure D).restrict P0) +
        integratedVariance D ((freeMeasure D).restrict L') +
        integratedVariance D ((freeMeasure D).restrict R') := by
      have hintP0 := hint.mono_measure (Measure.restrict_mono hP0A le_rfl)
      have hintW := hint.mono_measure (Measure.restrict_mono hWA le_rfl)
      have hintL := hint.mono_measure (Measure.restrict_mono hLA le_rfl)
      have hintR := hint.mono_measure (Measure.restrict_mono hRA le_rfl)
      rw [hSdef]
      unfold integratedVariance
      rw [hmeas_split, integral_add_measure hintP0 hintW, Measure.restrict_union hLRdisj hRm,
        integral_add_measure hintL hintR]
      ring

    obtain ⟨lo0, hi0, hlh0, hwid0, hPc0⟩ :=
      hull_interval_bounds D i m far η (2 * η / (c * j ^ 2)) (by positivity) hw
    have hPsub0 : P0 ⊆ cdfBand D i := fun q hq => shell_sub_cdf hq.1
    have hmeas0 : MeasurableSet ((fun q : Level => (varianceMap D q : ℝ)) ⁻¹' Icc lo0 hi0) :=
      hφm' measurableSet_Icc
    have hIV0 : integratedVariance D ((freeMeasure D).restrict P0) ≤ C₀ * ℓ ^ k₀ *
        (1 / (M * v) + (M * v) ^ (-(2/3 : ℝ)) * (hi0 - lo0) ^ (2/3 : ℝ) *
          ((freeMeasure D).restrict P0).real univ ^ (1/3 : ℝ)) :=
      price_one hP hC₀.le P0 lo0 hi0 hlh0 hPsub0 hPc0 hmeas0 hMv0
    have hwy : 2 * η / (c * j ^ 2) = 2 * y / c := by
      rw [div_eq_div_iff (by positivity) (by positivity), hη]; ring
    have hwidth0 : hi0 - lo0 ≤ 2 * y / c := by rw [← hwy]; exact hwid0
    have hA0 : (hi0 - lo0) ^ (2/3 : ℝ) * ((freeMeasure D).restrict P0).real univ ^ (1/3 : ℝ) ≤
        ((2 / c) ^ (2/3 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ)) * (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ)) := by
      rw [← core_identity hc hy0.le hv0.le]
      exact mul_le_mul (Real.rpow_le_rpow (sub_nonneg.2 hlh0) hwidth0 (by norm_num))
        (Real.rpow_le_rpow (real_mass_nonneg _ _) hcore (by norm_num))
        (Real.rpow_nonneg (real_mass_nonneg _ _) _) (Real.rpow_nonneg (by positivity) _)
    have hIV0' : integratedVariance D ((freeMeasure D).restrict P0) ≤ G * (1 / (M * v)
        + (M * v) ^ (-(2/3 : ℝ)) * (((2 / c) ^ (2/3 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ)) *
          (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ)))) := by
      rw [hG]
      refine le_trans hIV0 (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hA0 (Real.rpow_nonneg hMv0.le _)

    have hmLe : ((freeMeasure D).restrict L').real univ ≤ e / (j ^ 2 * y) := by
      have h1 := real_mass_nonneg ((freeMeasure D).restrict R') univ
      rw [← hη]
      linarith
    have hmRe : ((freeMeasure D).restrict R').real univ ≤ e / (j ^ 2 * y) := by
      have h1 := real_mass_nonneg ((freeMeasure D).restrict L') univ
      rw [← hη]
      linarith
    have he3 : e ≤ y ^ 3 * v := by linarith
    have hIVL : integratedVariance D ((freeMeasure D).restrict L') ≤ G * (1 / (M * v)
        + (M * v) ^ (-(2/3 : ℝ)) * (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ))) := by
      have hp := price_one hP hC₀.le L' j (2 * j) (by linarith)
        (fun q hq => shell_sub_cdf (hLA hq)) (fun q hq => shell_coord (hLA hq))
        (hφm' measurableSet_Icc) hMv0
      rw [show 2 * j - j = j by ring] at hp
      rw [hG]
      refine le_trans hp (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
      have hfl := flank_power (real_mass_nonneg ((freeMeasure D).restrict L') univ)
        hj0 hy0 hv0 hmLe he3
      calc (M * v) ^ (-(2/3 : ℝ)) * j ^ (2/3 : ℝ) * ((freeMeasure D).restrict L').real univ ^ (1/3 : ℝ)
          = (M * v) ^ (-(2/3 : ℝ)) * (((freeMeasure D).restrict L').real univ ^ (1/3 : ℝ) *
              j ^ (2/3 : ℝ)) := by ring
        _ ≤ (M * v) ^ (-(2/3 : ℝ)) * (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (Real.rpow_nonneg hMv0.le _)
    have hIVR : integratedVariance D ((freeMeasure D).restrict R') ≤ G * (1 / (M * v)
        + (M * v) ^ (-(2/3 : ℝ)) * (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ))) := by
      have hp := price_one hP hC₀.le R' j (2 * j) (by linarith)
        (fun q hq => shell_sub_cdf (hRA hq)) (fun q hq => shell_coord (hRA hq))
        (hφm' measurableSet_Icc) hMv0
      rw [show 2 * j - j = j by ring] at hp
      rw [hG]
      refine le_trans hp (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
      have hfl := flank_power (real_mass_nonneg ((freeMeasure D).restrict R') univ)
        hj0 hy0 hv0 hmRe he3
      calc (M * v) ^ (-(2/3 : ℝ)) * j ^ (2/3 : ℝ) * ((freeMeasure D).restrict R').real univ ^ (1/3 : ℝ)
          = (M * v) ^ (-(2/3 : ℝ)) * (((freeMeasure D).restrict R').real univ ^ (1/3 : ℝ) *
              j ^ (2/3 : ℝ)) := by ring
        _ ≤ (M * v) ^ (-(2/3 : ℝ)) * (y ^ (2/3 : ℝ) * v ^ (1/3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfl (Real.rpow_nonneg hMv0.le _)

    have hS_R : S ≤ 3 * G * (1 / (M * v)) + G * K2 * R * X ^ (2/9 : ℝ) := by
      rw [hSsplit]
      refine le_trans (add_le_add (add_le_add hIV0' hIVL) hIVR) (le_of_eq ?_)
      rw [hK2, ← hMvid, hZX]
      ring

    have hXb : X ^ (2/9 : ℝ) ≤ Q * (E₀ ^ (2/9 : ℝ) + j ^ (2/9 : ℝ) * S ^ (2/9 : ℝ)) +
        τ ^ (2/9 : ℝ) := by
      have h1 : X ^ (2/9 : ℝ) ≤ e ^ (2/9 : ℝ) + τ ^ (2/9 : ℝ) := by
        rw [hX]; exact Real.rpow_add_le_add_rpow he0 hτ0.le (by norm_num) (by norm_num)
      have h3 : (E₀ + j * S) ^ (2/9 : ℝ) ≤ E₀ ^ (2/9 : ℝ) + j ^ (2/9 : ℝ) * S ^ (2/9 : ℝ) := by
        have := Real.rpow_add_le_add_rpow hE0 (mul_nonneg hj0.le hS0)
          (by norm_num : (0:ℝ) ≤ 2/9) (by norm_num : (2/9:ℝ) ≤ 1)
        rwa [Real.mul_rpow hj0.le hS0] at this
      have h2 : e ^ (2/9 : ℝ) ≤ Q * (E₀ ^ (2/9 : ℝ) + j ^ (2/9 : ℝ) * S ^ (2/9 : ℝ)) := by
        calc e ^ (2/9 : ℝ) = (C₁ * ℓ ^ k₁) ^ (2/9 : ℝ) * (E₀ + j * S) ^ (2/9 : ℝ) := by
              rw [he]; exact Real.mul_rpow (by positivity) (by positivity)
          _ ≤ Q * (E₀ ^ (2/9 : ℝ) + j ^ (2/9 : ℝ) * S ^ (2/9 : ℝ)) := by
              rw [hQ]; exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity) _)
      linarith
    have hSab : S ≤ (G * (3 + K2) * (M * v)⁻¹ + G * K2 * Q * R * E₀ ^ (2/9 : ℝ)) +
        (G * K2 * Q * R * j ^ (2/9 : ℝ)) * S ^ (2/9 : ℝ) := by
      calc S ≤ 3 * G * (1 / (M * v)) + G * K2 * R * X ^ (2/9 : ℝ) := hS_R
        _ ≤ 3 * G * (1 / (M * v)) + G * K2 * R *
            (Q * (E₀ ^ (2/9 : ℝ) + j ^ (2/9 : ℝ) * S ^ (2/9 : ℝ)) + τ ^ (2/9 : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hXb (by positivity))
        _ = (G * (3 + K2) * (M * v)⁻¹ + G * K2 * Q * R * E₀ ^ (2/9 : ℝ)) +
            (G * K2 * Q * R * j ^ (2/9 : ℝ)) * S ^ (2/9 : ℝ) := by
            linear_combination (G * K2) * hτR
    have ha : 0 ≤ G * (3 + K2) * (M * v)⁻¹ + G * K2 * Q * R * E₀ ^ (2/9 : ℝ) := by positivity
    have hb : 0 ≤ G * K2 * Q * R * j ^ (2/9 : ℝ) := by positivity
    have hfin := balance_absorb_two_ninth hS0 ha hb hSab

    have hk0K : k₀ ≤ K := by rw [hKdef]; linarith
    have hpK : k₀ + k₁ * (2/9) ≤ K := by rw [hKdef]; linarith
    have hℓK0 : ℓ ^ k₀ ≤ ℓ ^ K := Real.rpow_le_rpow_of_exponent_le hℓ1 hk0K
    have hℓpK : ℓ ^ (k₀ + k₁ * (2/9)) ≤ ℓ ^ K := Real.rpow_le_rpow_of_exponent_le hℓ1 hpK
    have hℓ9 : (ℓ ^ (k₀ + k₁ * (2/9))) ^ (9/7 : ℝ) ≤ ℓ ^ K := by
      rw [← Real.rpow_mul hℓ0.le]
      apply Real.rpow_le_rpow_of_exponent_le hℓ1
      rw [hKdef]; linarith
    have hGQ : G * Q = C₀ * C₁ ^ (2/9 : ℝ) * ℓ ^ (k₀ + k₁ * (2/9)) := by
      rw [hG, hQ, Real.mul_rpow hC₁.le (Real.rpow_nonneg hℓ0.le _), ← Real.rpow_mul hℓ0.le,
        Real.rpow_add hℓ0]
      ring
    have hκ1G : 2 * G * (3 + K2) = κ₁ * ℓ ^ k₀ := by rw [hG, hκ₁]; ring
    have hκ2GQ : 2 * G * K2 * Q = κ₂ * ℓ ^ (k₀ + k₁ * (2/9)) := by
      rw [hκ₂]; linear_combination (2 * K2) * hGQ
    have h2a : 2 * (G * (3 + K2) * (M * v)⁻¹ + G * K2 * Q * R * E₀ ^ (2/9 : ℝ)) =
        κ₁ * ℓ ^ k₀ * (M * v)⁻¹ + κ₂ * ℓ ^ (k₀ + k₁ * (2/9)) * (R * E₀ ^ (2/9 : ℝ)) := by
      linear_combination ((M * v)⁻¹) * hκ1G + (R * E₀ ^ (2/9 : ℝ)) * hκ2GQ
    have h2b : 2 * (G * K2 * Q * R * j ^ (2/9 : ℝ)) =
        κ₂ * (ℓ ^ (k₀ + k₁ * (2/9)) * (R * j ^ (2/9 : ℝ))) := by
      linear_combination (R * j ^ (2/9 : ℝ)) * hκ2GQ
    have hb9 : (2 * (G * K2 * Q * R * j ^ (2/9 : ℝ))) ^ (9/7 : ℝ) =
        κ₂ ^ (9/7 : ℝ) * (ℓ ^ (k₀ + k₁ * (2/9))) ^ (9/7 : ℝ) *
          (M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ))) * j ^ (2/7 : ℝ) := by
      rw [h2b, nine_sevenths_split hκ₂p.le
        (Real.rpow_nonneg hℓ0.le (k₀ + k₁ * (2/9))) hR0 hj0.le, hR, R_nine_sevenths hM0 hv0]
    have hfb : (2 * (G * K2 * Q * R * j ^ (2/9 : ℝ))) ^ (9/7 : ℝ) ≤
        κ₃ * ℓ ^ K * (M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ))) * j ^ (2/7 : ℝ) := by
      rw [hb9, hκ₃]
      gcongr
    have hA1 : κ₁ * ℓ ^ k₀ * (M * v)⁻¹ ≤ κ₁ * ℓ ^ K * (M * v)⁻¹ := by gcongr
    have hA2 : κ₂ * ℓ ^ (k₀ + k₁ * (2/9)) * (R * E₀ ^ (2/9 : ℝ)) ≤
        κ₂ * ℓ ^ K * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) * E₀ ^ (2/9 : ℝ)) := by
      rw [hR]; gcongr
    have hfin' : S ≤ κ₁ * ℓ ^ K * (M * v)⁻¹ +
        κ₂ * ℓ ^ K * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) * E₀ ^ (2/9 : ℝ)) +
        κ₃ * ℓ ^ K * (M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ))) * j ^ (2/7 : ℝ) := by
      refine le_trans hfin ?_
      rw [h2a]
      linarith [hA1, hA2, hfb]
    have hpos : 0 ≤ ℓ ^ K * ((κ₂ + κ₃) * (M * v)⁻¹ +
        (κ₁ + κ₃) * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) * E₀ ^ (2/9 : ℝ)) +
        (κ₁ + κ₂) * (M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ)) * j ^ (2/7 : ℝ))) := by
      positivity
    have hid : (κ₁ + κ₂ + κ₃) * ℓ ^ K * ((M * v)⁻¹ +
        M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) * E₀ ^ (2/9 : ℝ) +
        M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ)) * j ^ (2/7 : ℝ)) =
        (κ₁ * ℓ ^ K * (M * v)⁻¹ +
          κ₂ * ℓ ^ K * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) * E₀ ^ (2/9 : ℝ)) +
          κ₃ * ℓ ^ K * (M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ))) * j ^ (2/7 : ℝ)) +
        ℓ ^ K * ((κ₂ + κ₃) * (M * v)⁻¹ +
          (κ₁ + κ₃) * (M ^ (-(2/3 : ℝ)) * v ^ (-(5/9 : ℝ)) * E₀ ^ (2/9 : ℝ)) +
          (κ₁ + κ₂) * (M ^ (-(6/7 : ℝ)) * v ^ (-(5/7 : ℝ)) * j ^ (2/7 : ℝ))) := by
      ring
    rw [hid]
    linarith [hfin', hpos]
  ·
    have hS_eq : S = 0 := by
      rw [hSdef]
      unfold integratedVariance
      exact integral_undef hint
    rw [hS_eq]
    positivity
