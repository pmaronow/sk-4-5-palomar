module
public import SKUpper.Statements.VI.HardDefectReportV2
public import SKPortable.Ledger

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace SKUpper

private theorem hardV2_logSize_one_le (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + N by linarith [Nat.cast_nonneg (α := ℝ) N])]

theorem hardDefectReportApplyBottomCapV2_of_deps (sweep : HardSweepBottomCapV2Statement)
    (powers : SKPortable.HardOverflowPowersStatement) :
    HardDefectReportApplyBottomCapV2Statement := by
  intro β K Cgeom Csite Cuncapped precision W hβ hCgeom hCsite hCuncapped _
  obtain ⟨Ccap, hCcap, tail⟩ := sweep β K hβ
  refine ⟨Ccap, hCcap, ?_⟩
  intro k₀ hk₀
  obtain ⟨Ctail, hCtail, N₀, cap⟩ := tail k₀ (zero_lt_one.trans hk₀)
  let R := Cgeom * (Ccap + Ctail * β)
  let e := Cuncapped + Ccap + 1
  let C := max e (Cuncapped * (1 + R) + Csite + Cuncapped + R)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans hCgeom)
    (add_nonneg hCcap.le (mul_nonneg hCtail.le hβ0.le))
  have he : 0 < e := by dsimp [e]; linarith
  have hC : 0 < C := he.trans_le (le_max_left _ _)
  refine ⟨Ctail, C, hCtail, hC, max 2 N₀, le_max_left _ _, ?_⟩
  intro N hN j hj D htemp hnode μ I B before
  have hDN : D.N = N := hnode.1
  have hN₀ : N₀ ≤ D.N := by rw [hDN]; exact (le_max_right _ _).trans hN
  obtain ⟨physical, _, signed, marginal⟩ := before
  obtain ⟨hthreshold, htail⟩ := cap D htemp hN₀ μ I B Cgeom physical
  let T := endpointWidth D.N
  let M := clockMass D.N D.β D.ρ
  let H := bottomWidth D.N D.ρ
  let u := bandScale D.N D.ρ
  let L := logSize D.N
  let S := signedBudget D.N D.β D.ρ
  let threshold := Ccap * L^Ccap * H
  let a : HardRadiusChoiceV2 D I B precision := fun _ => ⟨threshold,hthreshold⟩
  let decay := (D.N : ℝ)^(-k₀)
  have hT : 0 < T := Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _
  have hβD : 0 < D.β := D.positiveBeta
  have hρ : 0 < D.ρ := physical.timePositive
  have hM : 0 < M :=
    mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (pow_pos hβD 2) hρ)
  have hu : 0 < u := Geometry.bandScale_pos D hρ
  have hu1 : u ≤ 1 := by
    change hardStart D.N / (4 * D.ρ) ≤ 1
    rw [div_le_one₀ (by positivity : 0 < 4 * D.ρ)]
    have h := physical.standing.2.2.2.1.1
    linarith
  have hH : 0 < H := div_pos hT hu
  have hS : 0 < S := div_pos hH hM
  have hL : 1 ≤ L := hardV2_logSize_one_le D.N
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hdecay : 0 ≤ decay := Real.rpow_nonneg (Nat.cast_nonneg D.N) _
  have hN1 : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hdecaySq : decay^2 = (D.N : ℝ)^(-2*k₀) := by
    unfold decay
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg D.N)]
    congr 1
    push_cast
    ring
  have hpriceHead : threshold / M = Ccap * L^Ccap * S := by
    unfold threshold S signedBudget
    rw [mul_div_assoc]
  have hcapBand (i : ℕ) (hi : i ∈ I) :
      let X := (B i).test precision
      let π := orderedTest X
      let v := bandValue D.s i
      let J := orderedOverflow D π threshold
      (∀ p ∈ (B i).rawInput.carrier,
        Real.sqrt (hardLaterTailSq D p threshold) ≤ Ctail * decay) ∧
      J ≤ 4 * Ctail^2 * v * (D.N : ℝ)^(-2*k₀) ∧
      T * Real.sqrt (v * J / M) / S ≤ 2 * Ctail * u * v * Real.sqrt M * decay ∧
      T * Real.sqrt (v * J / M) ≤ (Ctail * β) * S := by
    dsimp only
    let X := (B i).test precision
    let π := orderedTest X
    let v := bandValue D.s i
    let J := orderedOverflow D π threshold
    have hv : 0 < v := Geometry.bandValue_pos D i
    have hv1 : v ≤ 1 := (physical.bands i).mp hi
    have hdet := htail i hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcarried, _⟩ := (signed.1 i hi).1
    have hJ := marginal i hi threshold Ctail k₀ (B i).rawInput.carrier hthreshold hCtail.le
      (zero_lt_one.trans hk₀) (B i).rawInput.carrierBorel hcarried hdet
    obtain ⟨hpower, hscale⟩ := powers D.N D.β D.ρ v k₀ physical.size hβD hρ hv.le hk₀
    have hradicand : v * J / M ≤ (2 * Ctail)^2 * (v * (v * decay^2) / M) := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ hv.le) hM.le
      rw [← hdecaySq] at h
      convert h using 1 <;> ring
    have htrans := Real.sqrt_le_sqrt hradicand
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * Ctail)] at htrans
    have hfit : T * Real.sqrt (v * J / M) / S ≤
        2 * Ctail * u * v * Real.sqrt M * decay := by
      calc
        _ ≤ T * (2 * Ctail * Real.sqrt (v * (v * decay^2) / M)) / S :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htrans hT.le) hS.le
        _ = (2 * Ctail) * (T * Real.sqrt (v * (v * decay^2) / M) / S) := by ring
        _ = _ := by rw [show T * Real.sqrt (v * (v * decay^2) / M) / S =
          u * v * Real.sqrt M * decay from hpower]; ring
    have hpowLe : (D.N : ℝ)^(3/10 - k₀ : ℝ) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hN1 (show 3/10 - k₀ ≤ 0 by linarith)
    have hfit' : T * Real.sqrt (v * J / M) / S ≤ Ctail * β := by
      calc
        _ ≤ _ := hfit
        _ = Ctail * β * (u^(1/2 : ℝ)) * v * (D.N : ℝ)^(3/10 - k₀ : ℝ) := by
          rw [show 2 * Ctail * u * v * Real.sqrt M * decay =
            (2 * Ctail) * (u * v * Real.sqrt M * decay) by ring,
            show u * v * Real.sqrt M * decay =
              (D.β / 2) * u^(1/2 : ℝ) * v * (D.N : ℝ)^(3/10 - k₀ : ℝ) from hscale, htemp]
          ring
        _ ≤ Ctail * β * 1 * 1 * 1 := by
          have huHalf : u^(1/2 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
          gcongr
        _ = _ := by ring
    exact ⟨hdet, hJ, hfit, (div_le_iff₀ hS).mp hfit'⟩
  have hLcap : 1 ≤ L^Ccap := Real.one_le_rpow hL hCcap.le
  have hsum : hardRadiusSumV2 D I B precision a ≤ R * L^(Ccap + 1) * S := by
    calc
      _ ≤ ∑ i ∈ I, (Ccap + Ctail * β) * L^Ccap * S := by
        unfold hardRadiusSumV2
        apply Finset.sum_le_sum
        intro i hi
        by_cases hp : i ∈ I ∧ orderedTest ((B i).test precision) ≠ 0
        · rw [dite_eq_left hp]
          have h := (hcapBand i hi).2.2.2
          change threshold / M + T * Real.sqrt
            (bandValue D.s i * orderedOverflow D (orderedTest ((B i).test precision)) threshold / M) ≤ _
          rw [hpriceHead]
          calc
            _ ≤ Ccap * L^Ccap * S + (Ctail * β) * S := add_le_add le_rfl h
            _ ≤ Ccap * L^Ccap * S + ((Ctail * β) * L^Ccap) * S :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (by simpa using mul_le_mul_of_nonneg_left hLcap (mul_nonneg hCtail.le hβ0.le)) hS.le)
            _ = _ := by ring
        · rw [dite_eq_right hp]
          positivity
      _ = (I.card : ℝ) * ((Ccap + Ctail * β) * L^Ccap * S) := by simp [nsmul_eq_mul]
      _ ≤ (Cgeom * L) * ((Ccap + Ctail * β) * L^Ccap * S) :=
        mul_le_mul_of_nonneg_right physical.bandCount (by positivity)
      _ = _ := by rw [Real.rpow_add hL0, Real.rpow_one]; unfold R; ring
  have heC : e ≤ C := le_max_left _ _
  have hLC : 1 ≤ L^C := Real.one_le_rpow hL hC.le
  have hLsum : 1 ≤ L^(Ccap+1) := Real.one_le_rpow hL (by linarith)
  have hsumPrice : hardRadiusSumV2 D I B precision a ≤ C * L^C * S := by
    apply hsum.trans
    have hRC : R ≤ C := by
      apply le_trans _ (le_max_right _ _)
      have hnon : 0 ≤ Cuncapped * (1 + R) := mul_nonneg hCuncapped.le (by linarith)
      linarith
    have heR : Ccap + 1 ≤ C := (by dsimp [e]; linarith : Ccap + 1 ≤ e).trans heC
    exact mul_le_mul_of_nonneg_right (mul_le_mul hRC
      (Real.rpow_le_rpow_of_exponent_le hL heR) (by positivity) hC.le) hS.le
  refine ⟨hthreshold, a, ?_, hsumPrice, ?_⟩
  · intro i
    obtain ⟨hdet,hJ,hf,_⟩ := hcapBand i i.property.1
    exact ⟨rfl,hdet,hJ,hpriceHead,hf⟩
  let P := hardPrice D
  have hsite : (D.N : ℝ)⁻¹ ≤ P := by
    unfold P hardPrice
    have hQ : 0 ≤ varianceBudget D.N D.β D.ρ := by unfold varianceBudget baseDefect; positivity
    have hs := D.floorRange.1
    have hnon : 0 ≤ D.ρ / (M * D.s) := by positivity
    have hmesh : 0 ≤ D.ρ / (M * T) := by positivity
    have hmismatch : 0 ≤ D.ρ * hardRadius D.N D.ρ ^ 2 := by positivity
    change (D.N : ℝ)⁻¹ ≤ D.ρ * varianceBudget D.N D.β D.ρ + D.ρ / (M*T) +
      D.ρ / (M*D.s) + (D.N:ℝ)⁻¹ + S + D.ρ * hardRadius D.N D.ρ ^ 2
    linarith [mul_nonneg hρ.le hQ]
  have hP : 0 ≤ P := (inv_nonneg.2 (Nat.cast_nonneg D.N)).trans hsite
  have hhead : hardBeforeCapPrice D ≤ P := by
    have hn : 0 ≤ (D.N : ℝ)⁻¹ := by positivity
    unfold P hardPrice hardBeforeCapPrice signedBudget
    dsimp only
    linarith
  have hSprice : S ≤ P := by
    have hQ : 0 ≤ varianceBudget D.N D.β D.ρ := by unfold varianceBudget baseDefect; positivity
    have hs := D.floorRange.1
    have hnon : 0 ≤ D.ρ / (M * D.s) := by positivity
    have hmesh : 0 ≤ D.ρ / (M * T) := by positivity
    have hmis : 0 ≤ D.ρ * hardRadius D.N D.ρ ^ 2 := by positivity
    have hn : 0 ≤ (D.N : ℝ)⁻¹ := by positivity
    change S ≤ D.ρ * varianceBudget D.N D.β D.ρ + D.ρ / (M*T) +
      D.ρ / (M*D.s) + (D.N:ℝ)⁻¹ + S + D.ρ * hardRadius D.N D.ρ ^ 2
    linarith [mul_nonneg hρ.le hQ]
  have herr : (D.N : ℝ)^(-(3 : ℝ)) ≤ P := by
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : -(3:ℝ) ≤ -1)).trans
      (by simpa only [Real.rpow_neg_one] using hsite)
  have hb : hardBeforeCapPrice D + hardRadiusSumV2 D I B precision a ≤
      (1 + R) * L^(Ccap+1) * P := by
    calc
      _ ≤ P + R * L^(Ccap+1) * P :=
        add_le_add hhead (hsum.trans (mul_le_mul_of_nonneg_left hSprice (by positivity)))
      _ ≤ L^(Ccap+1) * P + R * L^(Ccap+1) * P := by
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hLsum hP) le_rfl
      _ = _ := by ring
  have hRaise : L^e ≤ L^C := Real.rpow_le_rpow_of_exponent_le hL heC
  have hCombine : Cuncapped * (1 + R) + Csite + Cuncapped ≤ C := by
    apply le_trans _ (le_max_right _ _)
    linarith
  calc
    D.ρ * defect D ≤ Cuncapped * L^Cuncapped *
        (hardBeforeCapPrice D + hardRadiusSumV2 D I B precision a) +
        Csite * (D.N:ℝ)⁻¹ + Cuncapped * (D.N:ℝ)^(-(3:ℝ)) := signed.2.2.2.2 a
    _ ≤ Cuncapped * L^Cuncapped * ((1+R) * L^(Ccap+1) * P) +
        Csite * P + Cuncapped * P :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
        (mul_le_mul_of_nonneg_left hsite hCsite.le)) (mul_le_mul_of_nonneg_left herr hCuncapped.le)
    _ = (Cuncapped * (1 + R)) * L^e * P + Csite * P + Cuncapped * P := by
      have h : L^e = L^Cuncapped * L^(Ccap+1) := by
        rw [show e = Cuncapped + (Ccap+1) by unfold e; ring, Real.rpow_add hL0]
      rw [h]
      ring
    _ ≤ (Cuncapped * (1+R)) * L^C * P + Csite * L^C * P + Cuncapped * L^C * P := by
      have hP' : P ≤ L^C * P := by simpa using mul_le_mul_of_nonneg_right hLC hP
      have hfirst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRaise
        (mul_nonneg hCuncapped.le (by linarith : 0 ≤ 1 + R))) hP
      have hsecond := mul_le_mul_of_nonneg_left hP' hCsite.le
      have hthird := mul_le_mul_of_nonneg_left hP' hCuncapped.le
      simpa only [mul_assoc] using add_le_add (add_le_add hfirst hsecond) hthird
    _ = (Cuncapped * (1+R) + Csite + Cuncapped) * L^C * P := by ring
    _ ≤ C * L^C * P := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCombine (by positivity)) hP

end SKUpper
