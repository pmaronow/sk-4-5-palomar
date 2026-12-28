module
public import UNativeMiddleBudget
public import UNativeMiddle
import all UNativeMiddleBudget
import all UNativeFarGeometry
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section

open private sizePenalty_le_base from UNativeMiddleBudget
open private nativeRampBounds from UNativeFarGeometry
open private radius_rpow farScaleA from UFarActual

theorem nativeHardAttainment {β : ℝ} (hβ : 1 < β) (K : Constants β) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ Icc (hardStart n) (middleStart n K.cutoff),
      ∃ O : Trial, ∃ hNode : AtTimeSumNode n β ρ O, Ordinary O ∧
      ∃ μ : Profile O.s,
        let D := atProfile O μ
        Penalized D (hardCenter O) ∧
        SectionFive D (hNode.2.1.symm ▸ K : Constants D.β) .hard ∧
        rankDistanceSq O.s (canonicalFreeRank O) (hardCenter O) ≤ hardRadius n ρ ^ 2 := by
  obtain ⟨N,hSize⟩ := standingSize_of_portable
    SKPortable.W.K_S_StandingSizeStatement_6eb867ff26b8.main β K hβ
  filter_upwards [eventually_ge_atTop N] with n hn
  let hS := hSize n hn
  intro ρ hρ
  have ht₀ : 0 < ρ := (hS.2.1.trans hS.2.2.1).trans_le hρ.1
  have ht₁ : ρ ≤ 1/2 := hρ.2.trans (hS.2.2.2.2.1.le.trans hS.2.2.2.2.2.1)
  have hs : scheduledFloor n β ∈ Ioc (0:ℝ) (1/2) :=
    ⟨hS.2.2.2.2.2.2.2.1,hS.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨O,hN,hB,hT,hF,hOrd⟩ := native.attainment n β ρ (scheduledFloor n β)
    hS.1 hβ ⟨ht₀.le,ht₁.trans (by norm_num)⟩ hs
  let K' : Constants O.β := hB.symm ▸ K
  have hK₀ : K'.cutoff = K.cutoff := by unfold K'; cases hB; rfl
  have hStanding : Standing K' O.N := by rw [hN]; unfold K'; cases hB; exact hS
  have hWindow : HardWindow O K' := by
    refine ⟨hStanding,by rwa [hN,hB],?_⟩
    rwa [hN,hT,hK₀]
  have hGeo := nativeFarInputs.hardConstruction.1 O K' (hB.symm ▸ hβ) hWindow hOrd
  obtain ⟨μ,hPen⟩ := native.contact.1 O (hardCenter O) (hT.symm ▸ ht₀) hGeo.1
  let D := atProfile O μ
  refine ⟨O,⟨hN,hB,hT,hF⟩,hOrd,μ,hPen,?_,?_⟩
  · have hOrd' : atProfile D O.profile = O := by cases O; rfl
    exact ⟨hB.symm ▸ hβ,hN.symm ▸ hS.1,hWindow.1,hWindow.2.2,
      ⟨O.profile,hWindow.2.1,hOrd'.symm ▸ hOrd,hOrd'.symm ▸ hPen⟩⟩
  · exact (centerRadius_rankDistanceSq O _ hGeo.1 hGeo.2.1).trans_eq (by rw [hN,hT])

theorem nativeHardRadius_bound (D : Trial) (hρ : hardStart D.N ≤ D.ρ) :
    let A := D.ρ/hardStart D.N
    0 ≤ hardRadius D.N D.ρ ∧ hardRadius D.N D.ρ ≤ 2*radius D.N/A := by
  intro A
  let r := radius D.N
  have hr := radius_pos D.positiveSize
  have hs : 0 < hardStart D.N := sq_pos_of_pos hr
  have ht := hs.trans_le hρ
  have hA : 1 ≤ A := (one_le_div hs).2 hρ
  have he : hardRadius D.N D.ρ = r/A+rampWeight D.N := by
    unfold hardRadius bandScale A
    change 4*r*(hardStart D.N/(4*D.ρ))+_ = r/(D.ρ/hardStart D.N)+_
    rw [div_div_eq_mul_div]
    ring
  rw [he]
  have hA₀ := zero_lt_one.trans_le hA
  have hRamp := (nativeRampBounds D hρ).1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : -(253/250:ℝ) ≤ -1)) hr.le)
  rw [Real.rpow_neg_one,← div_eq_mul_inv] at hRamp
  change rampWeight D.N ≤ r/A at hRamp
  exact ⟨add_nonneg (div_nonneg hr.le hA₀.le) (Real.rpow_nonneg (Nat.cast_nonneg _) _),by
    change r/A+rampWeight D.N ≤ 2*r/A
    calc
      _ ≤ r/A+r/A := add_le_add_right hRamp _
      _ = _ := by ring⟩

theorem nativeHardCenterPaid (D : Trial) (hρ : hardStart D.N ≤ D.ρ) :
    D.ρ*hardRadius D.N D.ρ^2 ≤ 4*pressureBudget D.N*(D.ρ/hardStart D.N)⁻¹ := by
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  have hr := radius_pos D.positiveSize
  have hs : 0 < hardStart D.N := sq_pos_of_pos hr
  have hρ₀ := hs.trans_le hρ
  have hA : 0 < A := div_pos hρ₀ hs
  obtain ⟨hR,h⟩ := nativeHardRadius_bound D hρ
  have hRel : r^2*A = D.ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  calc
    _ ≤ D.ρ*(2*r/A)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR h _) hρ₀.le
    _ = _ := by
      change D.ρ*(2*r/A)^2 = 4*r^4*A⁻¹
      rw [← hRel]
      field_simp
      ring

theorem nativeHardRelative_bound {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, ρ ≤ middleStart n c →
      ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) := by
  have tend : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/300:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/300)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,tend.eventually_lt_const (inv_pos.mpr hc)] with n hn hC
  intro ρ hρ
  have hN : 0 < n := by omega
  have hN₀ : 0 < (n:ℝ) := Nat.cast_pos.2 hN
  have hr := radius_pos hN
  have hPow : (radius n)^(-(7/20:ℝ))*hardStart n = (n:ℝ)^(-(33/100:ℝ)) := by
    change (radius n)^(-(7/20:ℝ))*(radius n)^2 = _
    rw [← Real.rpow_natCast _ 2,← Real.rpow_add hr,radius_rpow hN]
    norm_num
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  refine hρ.trans ?_
  change middleStart n c ≤ (radius n)^(-(7/20:ℝ))*hardStart n
  rw [hPow,middleStart]
  have he : (n:ℝ)^(-(1/3:ℝ))=(n:ℝ)^(-(33/100:ℝ))*(n:ℝ)^(-(1/300:ℝ)) := by
    rw [← Real.rpow_add hN₀]
    norm_num
  have hp : c*(n:ℝ)^(-(1/300:ℝ)) ≤ 1 := by
    simpa only [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hC.le hc.le
  rw [he,mul_comm c,mul_assoc]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hN₀.le _) (by simpa only [mul_comm] using hp)

theorem nativeHardBudget {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Constants β) (D : Trial) (hDB : D.β = β),
      SectionFive D (hDB.symm ▸ K) .hard →
      let M := clockMass D.N D.β D.ρ
      paddedDefect D ≤ C*M^(-(2/3:ℝ)) ∧
      comparisonWidth D .hard 1 1 ≤ C*logSize D.N*M^(-(2/15:ℝ)) ∧
      Integrable (fun q => (expectedSelfOverlap D q-(q:ℝ))^2) (freeMeasure D) ∧
      (∫ q, (expectedSelfOverlap D q-(q:ℝ))^2 ∂freeMeasure D) ≤ hardRadius D.N D.ρ^2 := by
  let rel := nativeFarInputs
  obtain ⟨Cd,hCd,getDef⟩ := rel.hardBudget β hβ
  let C := 2+Cd+β^(4/3:ℝ)+2*β^(4/15:ℝ)
  have hβ₀ := zero_lt_one.trans hβ
  have h4 := Real.rpow_nonneg hβ₀.le (4/3:ℝ)
  have h15 := Real.rpow_nonneg hβ₀.le (4/15:ℝ)
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hCd,h4,h15]
  refine ⟨C,hC,?_⟩
  intro K D hDB hD
  let K' : Constants D.β := hDB.symm ▸ K
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  have hSt : Standing K' D.N := hD.2.2.1
  have hWin := hD.2.2.2.1
  obtain ⟨μ,hTrial⟩ := hD.2.2.2.2
  have hWindow : HardWindow D K' := ⟨hSt,hTrial.1,hWin⟩
  have hρ := hTrial.2.2.1
  have hN := Nat.cast_pos (α:=ℝ).mpr D.positiveSize
  have hN₁ : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hM : 0 < M := mul_pos hN (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  obtain ⟨_,hR,hBudget⟩ := getDef D K' μ hDB hWindow hTrial
  have hEx : 0 ≤ scalarExcess β D.profile.val := by
    rw [scalarExcess,← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal _ _ _)
  have hDef : defect D ≤ Cd*M^(-(2/3:ℝ)) := by
    unfold baseDefect at hBudget
    change defect D ≤ Cd*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))
    rw [hDB]
    linarith only [hBudget,hEx]
  have hPad := sizePenalty_le_base D hρ
  rw [hDB] at hPad
  have hPad' : (D.N:ℝ)⁻¹^2 ≤ β^(4/3:ℝ)*M^(-(2/3:ℝ)) := by
    dsimp only [M]
    rw [hDB]
    exact hPad
  have hPadded : paddedDefect D ≤ C*M^(-(2/3:ℝ)) := by
    change defect D+(D.N:ℝ)⁻¹^2 ≤ _
    refine (add_le_add hDef hPad').trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [h15]) (Real.rpow_nonneg hM.le _)
  have hM₁ : M ≤ (D.N:ℝ)*β^2 := by
    change (D.N:ℝ)*(D.β^2*D.ρ) ≤ _
    rw [hDB]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) D.timeRange.2) hN.le
  have hMref : (D.N:ℝ)^(-(2/15:ℝ)) ≤ β^(4/15:ℝ)*M^(-(2/15:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hM hM₁ (by norm_num : -(2/15:ℝ) ≤ 0)
    rw [Real.mul_rpow hN.le (sq_nonneg _),← Real.rpow_natCast β 2,← Real.rpow_mul hβ₀.le] at h
    norm_num at h
    have he : β^(4/15:ℝ)*β^(-(4/15:ℝ)) = 1 := by rw [← Real.rpow_add hβ₀]; norm_num
    exact (mul_le_mul_of_nonneg_left h h15).trans_eq' (by linear_combination (D.N:ℝ)^(-(2/15:ℝ))*he)
  have hFloor : D.s ≤ β^(4/15:ℝ)*M^(-(2/15:ℝ)) := by
    refine le_trans ?_ hMref
    rw [hTrial.1,hDB,scheduledFloor,scheduledTilt]
    exact (div_le_self (Real.rpow_nonneg hN.le _) hβ.le).trans
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num))
  have hNinv : (D.N:ℝ)⁻¹ ≤ β^(4/15:ℝ)*M^(-(2/15:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)).trans hMref
  have hMw : (baseDefect D.N D.β D.ρ)^(1/5:ℝ) = M^(-(2/15:ℝ)) := by
    unfold baseDefect
    rw [← Real.rpow_mul hM.le]
    norm_num
  have hL : 0 ≤ L := by
    unfold L logSize
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hN]))
  have hInt : Integrable (fun q => (expectedSelfOverlap D q-(q:ℝ))^2) (freeMeasure D) := by
    let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
    have hm : Measurable (expectedSelfOverlap D) :=
      (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)).measurable
    refine (integrable_const (1:ℝ)).mono' ((hm.sub measurable_subtype_coe).pow_const 2).aestronglyMeasurable
      (.of_forall (fun q => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    change 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 at h
    have hAbs : |expectedSelfOverlap D q-(q:ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith only [h.1,q.property.2],by linarith only [h.2,q.property.1]⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  refine ⟨hPadded,?_,hInt,hR⟩
  simp only [comparisonWidth,one_mul,Real.rpow_one]
  rw [hMw]
  have hSum := add_le_add (add_le_add hFloor (le_refl (M^(-(2/15:ℝ))))) hNinv
  have hGe : 2*β^(4/15:ℝ)+1 ≤ C := by dsimp [C]; linarith only [hCd,h4]
  calc
    _ ≤ L*((2*β^(4/15:ℝ)+1)*M^(-(2/15:ℝ))) := mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) hL
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGe (Real.rpow_nonneg hM.le _)) hL).trans_eq
      (by ring)

end
end SKSharp
