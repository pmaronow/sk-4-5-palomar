module
public import UFarGeometry
public import SKUpper.W.K_IV_4_2b_eac6d5fc0e16.Main
public import SKUpper.W.K_IV_4_2c_db983c8d5c23.Main

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped BigOperators ENNReal Classical

namespace SKSharp
noncomputable section

theorem farShellBalance_of_error :
    ∀ (c C₀ k₀ C₁ k₁ : ℝ), 0 < c → 0 < C₀ → 0 ≤ k₀ → 0 < C₁ → 0 ≤ k₁ →
    ∃ C > 0, ∃ k ≥ (0 : ℝ),
      ∀ (D : Trial) (i m : ℕ) (far Δ r Cg E : ℝ),
        1 ≤ m → 0 < D.ρ → 0 ≤ E →
        IntervalFamilyPriceOn D i C₀ k₀ →
        farShellDisplacement D i m far ≤ C₁ * logSize D.N ^ k₁ *
          (E + farRadius m * integratedVariance D ((freeMeasure D).restrict (farShell D i m far))) →
        CompleteFarShellGeometryOn D i m far Δ r c Cg → Continuous (varianceMap D) →
        let v := bandValue D.s i
        let M := clockMass D.N D.β D.ρ
        let j := farRadius m
        let A := farShell D i m far
        let μ := (freeMeasure D).restrict A
        let S := integratedVariance D μ
        (μ = 0 → S = 0 ∧ farShellDisplacement D i m far = 0) ∧
        S ≤ C * logSize D.N ^ k *
          ((M*v)⁻¹ + M^(-(2/3 : ℝ)) * v^(-(5/9 : ℝ)) * E^(2/9 : ℝ) +
            M^(-(6/7 : ℝ)) * v^(-(5/7 : ℝ)) * j^(2/7 : ℝ)) := by
  let hSub := SKUpper.W.K_IV_4_2b_eac6d5fc0e16.main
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
  intro D i m far Δ r Cg E hm hρ hE0 hP hSt hGeo hcont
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
  have hS0 : 0 ≤ integratedVariance D ((freeMeasure D).restrict (farShell D i m far)) := by
    unfold integratedVariance
    exact integral_nonneg fun q => integral_nonneg fun z => sq_nonneg _

  obtain ⟨e, he⟩ : ∃ x : ℝ, x = C₁ * logSize D.N ^ k₁ * (E +
      farRadius m * integratedVariance D ((freeMeasure D).restrict (farShell D i m far))) :=
    ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hℓ0.le _))
      (add_nonneg hE0 (mul_nonneg hj0.le hS0))
  have hDisE : farShellDisplacement D i m far ≤ e := by rw [he]; exact hSt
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
  set E₀ := E with hE₀def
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
    exact Set.inter_union_sdiff _ _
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

end
end SKSharp
