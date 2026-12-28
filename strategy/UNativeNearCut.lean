module
public import UNativeNearData
public import UNearHeightMask
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical Topology

namespace SKSharp
noncomputable section

open private radius_rpow farScaleA from UFarActual

def nativeNearHeight (D : Trial) : ℝ := radius D.N*(D.ρ/hardStart D.N)^(49/50:ℝ)

def nativeNearDeleted (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  let I := scalarNearBand D i far
  let H := nativeNearHeight D
  (varianceMap D ⁻¹' (curvatureSelection D I H ∪ signedHeightTest D I H D.ρ)) ∩ physicalInterior

def nativeNearRetained (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  (hardNear D i far ∩ physicalInterior) \ nativeNearDeleted D i far

private theorem nearGeometry_mono {D : Trial} {i : ℕ} {far C C' : ℝ} (hC : C ≤ C')
    (hNear : ScalarNearBandOn D i far C)
    (hGeo : HeightBandGeometryOn D (scalarNearBand D i far) (bandValue D.s i) C) :
    ScalarNearBandOn D i far C' ∧
      HeightBandGeometryOn D (scalarNearBand D i far) (bandValue D.s i) C' := by
  have hmul := mul_le_mul_of_nonneg_right hC (Geometry.bandValue_pos D i).le
  refine ⟨⟨?_,hNear.2.1,hNear.2.2.1,hNear.2.2.2.1,hNear.2.2.2.2.1,?_⟩,?_⟩
  · rcases hNear.1 with ⟨hCDF,hInt,hMeas,hCurve,hFin,hTotal,hFTC⟩
    exact ⟨hCDF,hInt,hMeas,hCurve,hFin,fun p hp => (hTotal p hp).trans hmul,hFTC⟩
  · intro p hp q hq
    exact (hNear.2.2.2.2.2 p hp q hq).trans hmul
  · rcases hGeo with ⟨hInt,hCont,hWidth,hFin,hVar,hFTC⟩
    exact ⟨hInt,hCont,hWidth.trans hmul,hFin,hVar.trans hmul,hFTC⟩

private theorem nativeNearSmallness {F₀ k : ℝ} (hF₀ : 1 ≤ F₀) (hk : 0 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, (radius n)^(-(1/4:ℝ)) ≤ A →
      let F := F₀*logSize n^k
      5*(3*F)^2*A^(-(3/2000:ℝ)) ≤ 1 ∧
      7*(2*F)^2*A^(-(3/2000:ℝ)) ≤ 1 := by
  have hDecay : Tendsto (fun n : ℕ => (n:ℝ)^(-(13/200000:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<13/200000)).comp tendsto_natCast_atTop_atTop
  have hc : 0 < 1/(45*F₀^2) := by positivity
  filter_upwards [eventually_ge_atTop 1,hDecay.eventually_lt_const hc,
    eventual_logSize_le_relative_rpow (show 0 < (1/4:ℝ) by norm_num)
      (show 0 < (1/10000:ℝ) by norm_num) hk] with n hn hD hL
  intro A hA F
  have hn₀ : 0 < n := by omega
  have hA₀ : 0 < A := (Real.rpow_pos_of_pos (radius_pos hn₀) _).trans_le hA
  have hPow : A^(-(13/10000:ℝ)) ≤ 1/(45*F₀^2) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (radius_pos hn₀) _) hA (by norm_num)).trans ?_
    rw [← Real.rpow_mul (radius_pos hn₀).le,radius_rpow hn₀,
      show (-(1/5:ℝ))*(-(1/4)* -(13/10000)) = -(13/200000) by norm_num]
    exact hD.le
  have hF : F ≤ F₀*A^(1/10000:ℝ) := mul_le_mul_of_nonneg_left (hL A hA) (zero_le_one.trans hF₀)
  have hF' : 0 ≤ F := mul_nonneg (zero_le_one.trans hF₀)
    (Real.rpow_nonneg (zero_le_one.trans (upperLogSize_ge_one n)) _)
  have hTop : 45*F^2*A^(-(3/2000:ℝ)) ≤ 1 := by
    calc
      _ ≤ 45*(F₀*A^(1/10000:ℝ))^2*A^(-(3/2000:ℝ)) := by gcongr
      _ = 45*F₀^2*A^(-(13/10000:ℝ)) := by
        rw [mul_pow,← Real.rpow_natCast (A^(1/10000:ℝ)) 2,← Real.rpow_mul hA₀.le]
        rw [← mul_assoc (45:ℝ) (F₀^2),mul_assoc (45*F₀^2),← Real.rpow_add hA₀]
        norm_num
      _ ≤ 45*F₀^2*(1/(45*F₀^2)) := by gcongr
      _ = _ := by field_simp
  have hNonneg : 0 ≤ F^2*A^(-(3/2000:ℝ)) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hA₀.le _)
  constructor <;> nlinarith only [hTop,hNonneg]

set_option maxHeartbeats 1600000 in

theorem nativeMiddleNearCut {β : ℝ} (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : Constants β, B ≤ K.defectFactor →
      ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (D : Trial) (_hN : D.N = n) (hDB : D.β = β),
        SectionFive D (hDB.symm ▸ K) .middle → ∀ i : ℕ,
        (D.ρ/hardStart n)^(-(501/500:ℝ)) ≤ bandValue D.s i →
        MeasurableSet (nativeNearDeleted D i K.far) ∧
        (∀ q ∈ nativeNearRetained D i K.far,
          |rightCurvature D (varianceMap D q)| ≤ 2*nativeNearHeight D ∧
          |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) ∧
        D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeNearDeleted D i K.far)) ≤
          C*pressureBudget n*(D.ρ/hardStart n)^(-(1/1000:ℝ)) := by
  obtain ⟨B,hB,middle⟩ := nativeMiddleNearData hβ
  refine ⟨B,hB,?_⟩
  intro K hK
  obtain ⟨Cv,C₀,k₀,Cs,ks,hCv,hC₀,hk₀,hCs,hks,N₀,getData⟩ := middle K hK
  let G := Cv+β
  have hG : 0 < G := add_pos hCv (zero_lt_one.trans hβ)
  have hGG : Cv ≤ G := le_add_of_nonneg_right (zero_le_one.trans hβ.le)
  obtain ⟨Cc,kc,hCc,hkc,getCurv⟩ := nearCurvature_mask_price hC₀ hk₀ hG
  obtain ⟨Ch,hCh,getHeight⟩ := nearHeight_mask_price hC₀ hk₀ hG
  let F₀ := Cs+Cc+Ch
  let k := max ks (max kc k₀)
  have hF₀ : 1 ≤ F₀ := by dsimp [F₀]; linarith only [hCs,hCc,hCh]
  have hk : 0 ≤ k := hks.trans (le_max_left _ _)
  let ζ := 1-(2:ℝ)^(-(1/9:ℝ))
  have hζ : 0 < ζ := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let C := 4*F₀*β + (270/ζ+168)*F₀^2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 N₀),nativeMiddleRelative_large K.positive.2.1,
    nativeNearSmallness hF₀ hk,
    eventual_logSize_le_relative_rpow (show 0 < (1/4:ℝ) by norm_num)
      (show 0 < (1/10000:ℝ) by norm_num) hk] with n hn hLarge hSmall hClip
  intro D hN hDB hFive i hv
  subst n
  let A := D.ρ/hardStart D.N
  let r := radius D.N
  let H := nativeNearHeight D
  let I := scalarNearBand D i K.far
  let P₀ := pressureBudget D.N
  let v := bandValue D.s i
  let F := F₀*logSize D.N^k
  let K' : Constants D.β := hDB.symm ▸ K
  let Jc := curvatureSelection D I H
  let Jh := signedHeightTest D I H D.ρ
  have hKcut : K'.cutoff = K.cutoff := by unfold K'; cases hDB; rfl
  have hr := radius_pos D.positiveSize
  have hP₀ : 0 < P₀ := pow_pos hr 4
  have hβD := hFive.1
  have hSt := hFive.2.2.1
  have hMiddle : middleStart D.N K.cutoff ≤ D.ρ := by rw [← hKcut]; exact hFive.2.2.2.1.1
  have hρ := hSt.2.2.2.1.le.trans hFive.2.2.2.1.1
  have hR := (sq_pos_of_pos hr).trans_le hρ
  have hL := upperLogSize_ge_one D.N
  have hNreal : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hs := hFive.2.2.2.2.1
  have hρT : D.ρ ≤ scheduledTilt D.N := hFive.2.2.2.1.2.trans
    (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num))
  have hAheavy := hLarge D.ρ hMiddle
  obtain ⟨hA,hAmax⟩ := farScaleA D.positiveSize hρ hρT
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hv₀ := Geometry.bandValue_pos D i
  have hvs : D.s ≤ v := le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num))
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le hF₀ (Real.one_le_rpow hL hk)
  have hCsF : Cs*logSize D.N^ks ≤ F := mul_le_mul (by dsimp [F₀]; linarith only [hCc,hCh])
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)) (Real.rpow_nonneg (zero_le_one.trans hL) _)
      (zero_le_one.trans hF₀)
  have hCcF : Cc*logSize D.N^kc ≤ F := mul_le_mul (by dsimp [F₀]; linarith only [hCs,hCh])
    (Real.rpow_le_rpow_of_exponent_le hL ((le_max_left _ _).trans (le_max_right _ _)))
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hF₀)
  have hChF : Ch*logSize D.N^k₀ ≤ F := mul_le_mul (by dsimp [F₀]; linarith only [hCs,hCc])
    (Real.rpow_le_rpow_of_exponent_le hL ((le_max_right _ _).trans (le_max_right _ _)))
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hF₀)
  obtain ⟨hNear,hGeo,hInterval,P,hData⟩ := getData D hDB (by omega) hFive i hv
  obtain ⟨hNear,hGeo⟩ := nearGeometry_mono hGG hNear hGeo
  have hData' : NearStationarityData D i K.far F P := by
    refine ⟨hData.measurable,hData.bounded,hData.variation,hData.primitive.trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right hCsF (Real.rpow_nonneg (by unfold clockMass fieldSpeed; positivity) _)
    · intro J b hJ hb hSub hPoint
      obtain ⟨hInt,hE⟩ := hData.error J b hJ hb hSub hPoint
      have hS : 0 ≤ integratedVariance D (scalarTestMeasure D J) :=
        integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
      exact ⟨hInt,hE.trans (mul_le_mul_of_nonneg_right hCsF
        (add_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg hA₀.le _)) (mul_nonneg hb hS)))⟩
  have hρv : D.ρ ≤ (25+40*G)*v := by
    have hβv : scheduledTilt D.N ≤ β*v := by
      rw [hs,hDB] at hvs
      exact (div_le_iff₀ (zero_lt_one.trans hβ)).1 hvs |>.trans_eq (by ring)
    refine (hρT.trans hβv).trans (mul_le_mul_of_nonneg_right ?_ hv₀.le)
    dsimp only [G]
    linarith only [hCv,hβ]
  have hCurvP := getCurv hβD hρ hF hCcF (hSmall A hAheavy).1 hInterval hNear hData'
  obtain ⟨hJh,hGap,hHeightP⟩ := getHeight hβD hρ hρv hv hF hChF (hSmall A hAheavy).2
    hInterval hNear hGeo hData'
  obtain ⟨hJc,hKappa⟩ := curvatureSelection_receipt hG hH hNear
  have hJcSub : Jc ⊆ I := by rintro p ⟨_,hp,_⟩; exact hp.1
  have hJhSub : Jh ⊆ I := fun _ hp => hp.1.1
  have hJD := (physicalTest_receipt hNear (hJc.union hJh) (union_subset hJcSub hJhSub)).1
  refine ⟨hJD,?_,?_⟩
  · intro q hq
    have hCord : varianceMap D q ∈ I \ (Jc∪Jh) :=
      ⟨⟨q,hq.1.1,rfl⟩,fun h => hq.2 ⟨h,hq.1.2⟩⟩
    exact ⟨hKappa _ ⟨hCord.1,fun h => hCord.2 (Or.inl h)⟩,hGap _ hCord⟩
  have hSum : (freeMeasure D).restrict (nativeNearDeleted D i K.far) ≤
      scalarTestMeasure D Jc + scalarTestMeasure D Jh := by
    change (freeMeasure D).restrict (varianceMap D ⁻¹' (Jc∪Jh) ∩ physicalInterior) ≤
      (freeMeasure D).restrict (varianceMap D ⁻¹' Jc ∩ physicalInterior) +
        (freeMeasure D).restrict (varianceMap D ⁻¹' Jh ∩ physicalInterior)
    rw [preimage_union, union_inter_distrib_right]
    exact Measure.restrict_union_le _ _
  have hInt := (physicalTraceDecompositionV3 D hR).varianceIntegrable
  have hI₁ : Integrable (varianceIntegrand D) (scalarTestMeasure D Jc) := hInt.restrict
  have hI₂ : Integrable (varianceIntegrand D) (scalarTestMeasure D Jh) := hInt.restrict
  have hIntSum := integral_mono_measure hSum
    (.of_forall (fun _ => integral_nonneg fun _ => sq_nonneg _))
    (hI₁.add_measure hI₂)
  change integratedVariance D _ ≤ ∫ q, varianceIntegrand D q ∂(scalarTestMeasure D Jc + scalarTestMeasure D Jh) at hIntSum
  rw [integral_add_measure hI₁ hI₂] at hIntSum
  have hVar := mul_le_mul_of_nonneg_left hIntSum hR.le
  have hBandFloor : r/v ≤ β*A^(-(1/6:ℝ)) := by
    have hS' : D.s = r^(4/5:ℝ)/β := by
      rw [hs,hDB,scheduledFloor,scheduledTilt,radius_rpow D.positiveSize]
      norm_num
    have hS₀ : 0 < D.s := D.floorRange.1
    have hA₁ := Real.rpow_le_rpow_of_nonpos hA₀ hAmax (by norm_num : -(1/6:ℝ) ≤ 0)
    rw [← Real.rpow_mul hr.le,show (-(6/5:ℝ))*(-(1/6))=(1/5:ℝ) by norm_num] at hA₁
    calc
      _ ≤ r/D.s := div_le_div_of_nonneg_left hr.le hS₀ hvs
      _ = β*r^(1/5:ℝ) := by
        rw [hS',div_div_eq_mul_div]
        calc
          r*β/r^(4/5:ℝ) = β*(r^(1:ℝ)*r^(-(4/5:ℝ))) := by
            rw [Real.rpow_one,Real.rpow_neg hr.le]
            ring
          _ = _ := by rw [← Real.rpow_add hr,show (1:ℝ)+ -(4/5) = 1/5 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left hA₁ (zero_le_one.trans hβ.le)
  have hFClip : F ≤ F₀*A^(1/10000:ℝ) := mul_le_mul_of_nonneg_left (hClip A hAheavy) (zero_le_one.trans hF₀)
  have hCount : 4*F*r^5/v ≤ (4*F₀*β)*P₀*A^(-(1/1000:ℝ)) := by
    calc
      _ = 4*F*(r/v)*P₀ := by unfold P₀ pressureBudget; change 4*F*r^5/v = 4*F*(r/v)*r^4; ring
      _ ≤ 4*(F₀*A^(1/10000:ℝ))*(β*A^(-(1/6:ℝ)))*P₀ := by
        gcongr
      _ = 4*F₀*β*P₀*A^(1/10000-1/6:ℝ) := by
        rw [Real.rpow_sub hA₀,Real.rpow_neg hA₀.le,div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)
  have hShape : F^2*A^(-(3/2000:ℝ)) ≤ F₀^2*A^(-(1/1000:ℝ)) := by
    calc
      _ ≤ (F₀*A^(1/10000:ℝ))^2*A^(-(3/2000:ℝ)) := by gcongr
      _ = F₀^2*A^(-(13/10000:ℝ)) := by
        rw [mul_pow,← Real.rpow_natCast (A^(1/10000:ℝ)) 2,← Real.rpow_mul hA₀.le,mul_assoc,
          ← Real.rpow_add hA₀,show (1/10000:ℝ)*(2:ℕ)+ -(3/2000) = -(13/10000) by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (sq_nonneg _)
  have hMask := add_le_add hCurvP hHeightP
  change D.ρ*integratedVariance D _ ≤ C*P₀*A^(-(1/1000:ℝ))
  calc
    _ ≤ 4*F*r^5/v+(270/ζ+168)*P₀*(F^2*A^(-(3/2000:ℝ))) := by
      rw [mul_add] at hVar
      refine hVar.trans (hMask.trans_eq ?_)
      dsimp only [ζ,P₀,A,r] at *
      ring
    _ ≤ _ := (add_le_add hCount (mul_le_mul_of_nonneg_left hShape (by positivity))).trans_eq (by dsimp [C]; ring)

end
end SKSharp
