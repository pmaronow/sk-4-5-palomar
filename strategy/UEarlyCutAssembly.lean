module
public import UEarlyCutPhysical
public import UEarlyCutFromRetained
public import UNativeLongKeep
import all UVarianceAssembly
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private interior_ae_of_clock from UVarianceAssembly

def earlyNearKeep (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  nativeNearRetained D i far ∩ freeSupport D

theorem nearInterior_measure_dom {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {i : ℕ} {far : ℝ} {η : Measure Level}
    (hη : η ≤ (freeMeasure D).restrict (hardNear D i far)) :
    η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior) := by
  refine hη.trans ?_
  apply Measure.restrict_mono_ae
  filter_upwards [interior_ae_of_clock clock mass] with q hq h
  exact ⟨h,hq⟩

private theorem early_mask_subadditive {η : Measure Level} {f : Level → ℝ} {S E₀ : Set Level}
    {E : ℕ → Set Level} (hf : Integrable f η) (hf₀ : ∀ q, 0 ≤ f q) (J : Finset ℕ)
    (hS : S ≤ᵐ[η] (E₀ ∪ ⋃ j ∈ J, E j)) :
    (∫ q, f q ∂η.restrict S) ≤ (∫ q, f q ∂η.restrict E₀)+∑ j ∈ J, ∫ q, f q ∂η.restrict (E j) := by
  let K := ⋃ j ∈ J,E j
  have hDom := (Measure.restrict_mono_ae hS).trans (Measure.restrict_union_le E₀ K)
  have hSum := integral_mono_measure hDom (.of_forall hf₀) (hf.restrict.add_measure hf.restrict)
  rw [integral_add_measure hf.restrict hf.restrict] at hSum
  have hDomK := Measure.restrict_biUnion_le (μ := η)
    (show (J:Set ℕ).Countable from J.finite_toSet.countable)
    (s := E)
  rw [Measure.sum_fintype] at hDomK
  have hIntSum : Integrable f (∑ j : J, η.restrict (E j)) :=
    integrable_finsetSum_measure.2 fun j _ => hf.restrict
  have hS' := integral_mono_measure hDomK (.of_forall hf₀) hIntSum
  rw [integral_finsetSum_measure (fun j _ => hf.restrict)] at hS'
  exact hSum.trans (add_le_add (le_refl _) (by rw [← Finset.sum_attach J]; exact hS'))

set_option maxHeartbeats 4300000 in
theorem early_near_mask_assembly {β far Cv C k : ℝ}
    (hβ : 1 ≤ β) (hfar : 0 ≤ far) (hCv : 0 < Cv) (hC : 1 ≤ C) (hk : 0 ≤ k) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Trial), D.N = n → D.β = β → MomentTrial D → VarianceClockGeometry D →
      ∀ i : ℕ, ScalarNearBandOn D i far Cv →
      HeightBandGeometryOn D (scalarNearBand D i far) (bandValue D.s i) Cv →
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      let v := bandValue D.s i
      let Q := pressureBudget D.N
      1 ≤ A → A ≤ r^(-(7/20:ℝ)) → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ (η : Measure Level) (short : Bool) (P : Level → ℝ),
      EarlyNearMeanInput D η i far short C k P →
      (short = false → logSize D.N^k ≤ A^(1/2000:ℝ)) →
      (∀ θ : Measure Level, θ ≤ freeMeasure D →
        Integrable (nearClockMismatch D) θ ∧
          (∫ q, |nearClockMismatch D q| ∂θ) ≤ 64*r^3*A^(-(3/250:ℝ))) →
      let S := earlyNearKeep D i far
      MeasurableSet S ∧
        (∀ q ∈ S, |rightCurvature D (varianceMap D q)| ≤ 2*nativeNearHeight D ∧
          |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) ∧
      D.ρ*integratedVariance D (η.restrict Sᶜ) ≤
        6*(D.ρ*(∫ q, clipTailAt D H q ∂η))+G*Q*A^(-(1/2000:ℝ)) := by
  obtain ⟨Bc,hBc,getCurv⟩ := early_curvature_shell_prices hβ hfar hCv
  obtain ⟨Bh,hBh,getHeight⟩ := early_height_shell_prices hβ hfar hCv
  obtain ⟨Rc,hRc,mc,rateCurv⟩ := early_cut_stage_decay hBc hC hk
  obtain ⟨Rh,hRh,mh,rateHeight⟩ := early_cut_stage_decay hBh hC hk
  let J := ∑' j, earlyCutSeries mc j
  let G := Rc*J+Rh
  have hJ : 0 ≤ J := tsum_nonneg (earlyCutSeries_nonneg mc)
  have hG : 0 < G := add_pos_of_nonneg_of_pos (mul_nonneg hRc.le hJ) hRh
  refine ⟨G,hG,?_⟩
  filter_upwards [getCurv,getHeight] with n curv height
  intro D hn hB hD clock i hNear hGeo r A H v Q hA hSpan hvA hv₁ η short P hInput hLong hClock S
  let b := nativeNearHeight D
  let I := scalarNearBand D i far
  let E₀ := varianceMap D ⁻¹' earlyHeightTest D i far
  let E (j : ℕ) := varianceMap D ⁻¹' earlyCurvatureTest D i far j
  let a := A^(-(1/2000:ℝ))
  let f := clipTailAt D H
  let M₀ := (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)
  have hr : 0 < r := radius_pos D.positiveSize
  have hρ := hD.2.2.1
  have hv := Geometry.bandValue_pos D i
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hb : 0 < b := by unfold b nativeNearHeight; positivity
  have hQ : 0 ≤ Q := pow_nonneg hr.le 4
  have ha : 0 ≤ a := Real.rpow_nonneg hAp.le _
  have hηF : η ≤ freeMeasure D := hInput.dominated.trans Measure.restrict_le_self
  have hηB : η ≤ (freeMeasure D).restrict (cdfBand D i) :=
    hInput.dominated.trans (Measure.restrict_mono (fun _ h => h.1.1) le_rfl)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hηF
  have hφ := clock.2.2.2.2.1.monotone.measurable
  have hIset : MeasurableSet (physicalInterior : Set Level) := measurable_subtype_coe measurableSet_Ioo
  have hMset := (hardNear_measurable clock i far).inter hIset
  obtain ⟨hCurvSet,hCurvBound⟩ := curvatureSelection_receipt hCv hb hNear
  obtain ⟨parts,hUnion,hParts,_,_,_,hGap⟩ := actualHeightGeometry hb hρ hv hCv hNear.1 hGeo
  have hHeightSet : MeasurableSet (earlyHeightTest D i far) := by
    unfold earlyHeightTest
    rw [← hUnion]
    exact MeasurableSet.biUnion (List.finite_toSet _).countable fun V hV => (hParts V hV).1
  have hNativeSet : MeasurableSet (nativeNearDeleted D i far) :=
    (hφ (hCurvSet.union hHeightSet)).inter hIset
  have hS : MeasurableSet S := (hMset.diff hNativeSet).inter Measure.isClosed_support.measurableSet
  have hSurvive : ∀ q ∈ S, |rightCurvature D (varianceMap D q)| ≤ 2*b ∧
      |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4 := by
    intro q hq
    have hCord : varianceMap D q ∈ I \ (curvatureSelection D I b ∪ earlyHeightTest D i far) :=
      ⟨⟨q,hq.1.1.1,rfl⟩,fun h => hq.1.2 ⟨h,hq.1.1.2⟩⟩
    exact ⟨hCurvBound _ ⟨hCord.1,fun h => hCord.2 (Or.inl h)⟩,hGap _ hCord⟩
  refine ⟨hS,hSurvive,?_⟩
  obtain ⟨d,hCover⟩ := finite_dyadic_test_cover hCv hb hNear
  have hOmit : Sᶜ ≤ᵐ[η] E₀∪⋃ j ∈ Finset.range d,E j := by
    filter_upwards [ae_mono hInput.dominated (ae_restrict_mem (μ := freeMeasure D) hMset),
      ae_mono hηF (Measure.support_mem_ae (μ := freeMeasure D))] with q hq hs hq'
    have h : q ∈ nativeNearDeleted D i far := by
      by_contra hd
      exact hq' ⟨⟨hq,hd⟩,hs⟩
    rcases h.1 with hJc | hJh
    · right
      obtain ⟨j,hj,hqJ⟩ := mem_iUnion₂.mp (hCover hJc)
      exact mem_iUnion₂.mpr ⟨j,hj,hqJ⟩
    · exact Or.inl hJh
  have hExactCurv (j : ℕ) :
      D.ρ*integratedVariance D (η.restrict (E j)) ≤
        2*(D.ρ*(∫ q, f q ∂η.restrict (E j)))+Q*(Rc*a*earlyCutSeries mc j) := by
    let bj := b*(2:ℝ)^j
    let F := earlyCutStationarityFactor D short j C k
    have hbj : 0 < bj := by unfold bj; positivity
    obtain ⟨hSet,_,hBound⟩ := curvatureTest_receipt hCv hbj hNear
    have hMj : MeasurableSet (E j) := hφ hSet
    have hCj : ∀ᵐ q ∂η.restrict (E j), |rightCurvature D (varianceMap D q)| ≤ 9*bj/4 :=
      (ae_restrict_mem hMj).mono fun p hp => hBound _ hp
    have hLim : 9*bj/4 ≤ (9/4)*r*A^(49/50:ℝ)*(2:ℝ)^j := by
      change 9*(r*A^(49/50:ℝ)*(2:ℝ)^j)/4 ≤ _
      ring_nf
      exact le_rfl
    have h := early_cut_test_recovery D hD hC hk hA hInput j (E j) hMj (by positivity) hLim hCj hClock
      (K := earlyCutCoefficient (Bc*F)*earlyCutDecay A ((2:ℝ)^j)) (fun θ hθ hErr hStat => by
        have hθB := hθ.trans (Measure.restrict_le_self.trans hηB)
        have hθE := ae_mono hθ (ae_restrict_mem hMj)
        have hV := early_cut_test_primitive (j := j) D hD hC hk hInput
        have hPj := curv D hn hB hD clock i hNear hA hSpan hvA hv₁ j θ P F hθB hθE
          hInput.primitive_variation (earlyCutStationarityFactor_ge_one D short j hC hk) hErr hV hStat
        exact hPj.trans_eq (by ring))
    refine h.trans ?_
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (rateCurv D short j hA hLong) hQ)
  have hExactHeight :
      D.ρ*integratedVariance D (η.restrict E₀) ≤
        2*(D.ρ*(∫ q, f q ∂η.restrict E₀))+Q*(Rh*a) := by
    let F := earlyCutStationarityFactor D short 0 C k
    have hM₀ : MeasurableSet E₀ := hφ hHeightSet
    have hC₀ : ∀ᵐ q ∂η.restrict E₀, |rightCurvature D (varianceMap D q)| ≤ 2*b :=
      (ae_restrict_mem hM₀).mono fun _ hp => hCurvBound _ hp.1
    have hLim : 2*b ≤ (9/4)*r*A^(49/50:ℝ)*(2:ℝ)^0 := by
      rw [pow_zero,mul_one]
      have heq : (9/4)*r*A^(49/50:ℝ) = (9/4)*b := by
        change (9/4)*r*A^(49/50:ℝ) = (9/4)*(r*A^(49/50:ℝ)); ring
      rw [heq]
      nlinarith only [hb]
    have h := early_cut_test_recovery D hD hC hk hA hInput 0 E₀ hM₀ (by positivity) hLim hC₀ hClock
      (K := earlyCutCoefficient (Bh*F)*earlyCutDecay A 1) (fun θ hθ hErr hStat => by
        have hθB := hθ.trans (Measure.restrict_le_self.trans hηB)
        have hθE := ae_mono hθ (ae_restrict_mem hM₀)
        have hV := early_cut_test_primitive (j := 0) D hD hC hk hInput
        have hPj := height D hn hB hD clock i hNear hGeo hA hSpan hvA hv₁ θ P F hθB hθE
          hInput.primitive_variation (earlyCutStationarityFactor_ge_one D short 0 hC hk) hErr hV
          (by simpa only [pow_zero,mul_one,one_pow] using hStat)
        exact hPj.trans_eq (by ring))
    have hRate := rateHeight D short 0 hA hLong
    simp only [earlyCutSeries,Nat.cast_zero,add_zero,one_pow,pow_zero,Real.one_rpow,mul_one] at hRate
    simp only [pow_zero,Real.one_rpow,mul_one] at h
    exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hRate hQ))
  have hInter := (physicalTraceDecompositionV3 D hρ).varianceIntegrable.mono_measure hηF
  have hSplit := early_mask_subadditive hInter
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (Finset.range d) hOmit
  have hVTotal := mul_le_mul_of_nonneg_left hSplit hρ.le
  rw [mul_add,Finset.mul_sum] at hVTotal
  have hTailI := clipTailAt_integrable D H η
  have hTailFull := dyadic_test_tail_sum hCv hb hNear hTailI (clipTailAt_nonneg D H) (Finset.range d)
  have hT := (integral_mono_measure Measure.restrict_le_self (.of_forall (clipTailAt_nonneg D H)) hTailI :
    (∫ q, f q ∂η.restrict E₀) ≤ ∫ q, f q ∂η)
  have hSerial := (earlyCutSeries_summable mc).sum_le_tsum (Finset.range d)
    (fun j _ => earlyCutSeries_nonneg mc j)
  have hCsum := Finset.sum_le_sum (fun j (_hj : j ∈ Finset.range d) => hExactCurv j)
  rw [Finset.sum_add_distrib] at hCsum
  have hCTail : (∑ j ∈ Finset.range d, 2*(D.ρ*(∫ q, f q ∂η.restrict (E j)))) ≤
      4*(D.ρ*(∫ q, f q ∂η)) := by
    simp_rw [← mul_assoc (2:ℝ) D.ρ]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hTailFull (by positivity : 0 ≤ 2*D.ρ)).trans_eq (by ring)
  have hCsum' : (∑ j ∈ Finset.range d, D.ρ*integratedVariance D (η.restrict (E j))) ≤
      4*(D.ρ*(∫ q, f q ∂η))+Q*(Rc*a*J) := by
    have hNum : (∑ j ∈ Finset.range d, Q*(Rc*a*earlyCutSeries mc j)) ≤ Q*(Rc*a*J) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSerial (mul_nonneg hRc.le ha)) hQ
    exact hCsum.trans (add_le_add hCTail hNum)
  have hHeight' := hExactHeight.trans
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT hρ.le) (by norm_num)) le_rfl)
  change D.ρ*integratedVariance D (η.restrict Sᶜ) ≤
    D.ρ*integratedVariance D (η.restrict E₀)+
      ∑ j ∈ Finset.range d, D.ρ*integratedVariance D (η.restrict (E j)) at hVTotal
  refine (hVTotal.trans (add_le_add hHeight' hCsum')).trans_eq ?_
  unfold G f
  change _ = 6*(D.ρ*(∫ q, clipTailAt D H q ∂η))+(Rc*J+Rh)*Q*a
  ring

end
end SKSharp.UpperFlank
