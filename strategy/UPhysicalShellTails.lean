module
public import UClippedPhysical
import all SKUpper.W.K_5_4a_dfbadf24f21f.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativeFollowup
  QuantitativePaper SKUpper
open scoped ENNReal

set_option maxHeartbeats 1800000

namespace SKSharp
noncomputable section

open private rvFiniteOf rvRankSlice_eq rvQuantile_measurable rvWindowMean_bounds rvEssRange
  from SKUpper.W.K_5_4a_dfbadf24f21f.Main

private def signedSquareShell (u x : ℝ) : ℝ :=
  if u < x ∧ x ≤ 2*u then x^2 else 0

private theorem measurable_centered (D : Trial) (q : Level) :
    Measurable (centeredSelf D q) := by
  exact (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub
    measurable_const

private theorem measurable_signedSquareShell (u : ℝ) : Measurable (signedSquareShell u) :=
  (measurable_id.pow_const 2).ite
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const

private theorem signedSquareShell_bounds (u : ℝ) (hu : 0 ≤ u) (x : ℝ) :
    0 ≤ signedSquareShell u x ∧ signedSquareShell u x ≤ 4*u^2 := by
  unfold signedSquareShell
  split_ifs with h
  · refine ⟨sq_nonneg _,?_⟩
    have hx : 0 ≤ x := hu.trans h.1.le
    have hp := pow_le_pow_left₀ hx h.2 2
    nlinarith only [hp]
  · exact ⟨le_rfl,by positivity⟩

private theorem signedShell_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {x : Ω → ℝ} (hx : Measurable x) (u : ℝ) (hu : 0 ≤ u) :
    Integrable (fun z => signedSquareShell u (x z)) P := by
  have hm : Measurable (fun z => signedSquareShell u (x z)) :=
    (measurable_signedSquareShell u).comp hx
  refine Integrable.of_bound hm.aestronglyMeasurable (4*u^2) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (signedSquareShell_bounds u hu (x z)).1]
  exact (signedSquareShell_bounds u hu (x z)).2

private theorem signed_square_window {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {x y : Ω → ℝ} {u δ E : ℝ} (hu : 0 < u) (hd : δ ≤ u/2)
    (hx : Measurable x) (hi : Integrable (fun z => y z^2) P)
    (hE : (∫ z, y z^2 ∂P) ≤ E) (hXY : ∀ᵐ z ∂P, x z ≤ δ+y z) :
    (∫ z, signedSquareShell u (x z) ∂P) ≤ min (4*u^2) (4*E) := by
  have hInt := signedShell_integrable P hx u hu.le
  apply le_min
  · exact (integral_mono hInt (integrable_const _) fun z =>
      (signedSquareShell_bounds u hu.le (x z)).2).trans_eq (by simp)
  · have hP : ∀ᵐ z ∂P, signedSquareShell u (x z) ≤ 4*y z^2 := by
      filter_upwards [hXY] with z hz
      unfold signedSquareShell
      split_ifs with h
      · have hs : x z ≤ 2*y z := by linarith only [h.1,hd,hz]
        have hx₀ : 0 ≤ x z := hu.le.trans h.1.le
        have hy₀ := hx₀.trans hs
        have hp := mul_nonneg (sub_nonneg.mpr hs) (add_nonneg hy₀ hx₀)
        nlinarith only [hp]
      · positivity
    calc
      _ ≤ ∫ z, 4*y z^2 ∂P := integral_mono_ae hInt (hi.const_mul 4) hP
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE (by norm_num)

def physicalSquareShellAt (D : Trial) (u : ℝ) (q : Level) : ℝ :=
  ∫ z, (if u < |centeredSelf D q z| ∧ |centeredSelf D q z| ≤ 2*u then
    centeredSelf D q z^2 else 0) ∂physicalLaw D

private theorem physicalSquareShellAt_eq (D : Trial) (u : ℝ) (hu : 0 ≤ u) (q : Level) :
    physicalSquareShellAt D u q =
      (∫ z, signedSquareShell u (centeredSelf D q z) ∂physicalLaw D) +
      (∫ z, signedSquareShell u (-centeredSelf D q z) ∂physicalLaw D) := by
  have hMeas : Measurable (centeredSelf D q) :=
    measurable_centered D _
  have hI₁ := signedShell_integrable (physicalLaw D) hMeas u hu
  have hI₂ := signedShell_integrable (physicalLaw D) hMeas.neg u hu
  simp only [Pi.neg_apply] at hI₂
  rw [← integral_add hI₁ hI₂]
  unfold physicalSquareShellAt
  apply integral_congr_ae
  exact .of_forall fun z => by
    by_cases h : 0 ≤ centeredSelf D q z
    · have h' : ¬u < -(centeredSelf D q z) := by linarith
      simp [signedSquareShell,abs_of_nonneg h,h']
    · have h' : ¬u < centeredSelf D q z := by linarith
      simp [signedSquareShell,abs_of_neg (lt_of_not_ge h),h']

theorem physicalSquareShellAt_measurable (D : Trial) (u : ℝ) :
    Measurable (physicalSquareShellAt D u) := by
  let f (p : Level × Sample D) := centeredSelf D p.1 p.2
  have hf : Measurable f := actualCenteredSelf_joint D
  have hm : Measurable (fun p : Level × Sample D =>
      if u < |f p| ∧ |f p| ≤ 2*u then f p^2 else 0) :=
    (hf.pow_const 2).ite ((measurableSet_lt measurable_const hf.abs).inter
      (measurableSet_le hf.abs measurable_const)) measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right (ν := physicalLaw D)).measurable

theorem physicalSquareShellAt_bounds (D : Trial) (u : ℝ) (hu : 0 ≤ u) (q : Level) :
    0 ≤ physicalSquareShellAt D u q ∧ physicalSquareShellAt D u q ≤ 8*u^2 := by
  have hSigned (x : Sample D → ℝ) (hx : Measurable x) :
      (∫ z, signedSquareShell u (x z) ∂physicalLaw D) ∈ Icc (0:ℝ) (4*u^2) := by
    have hi := signedShell_integrable (physicalLaw D) hx u hu
    exact ⟨integral_nonneg fun z => (signedSquareShell_bounds u hu (x z)).1,
      (integral_mono hi (integrable_const _) fun z =>
        (signedSquareShell_bounds u hu (x z)).2).trans_eq (by simp)⟩
  rw [physicalSquareShellAt_eq D u hu]
  have hx := measurable_centered D q
  have hp := hSigned _ hx
  have hn := hSigned _ hx.neg
  simp only [Pi.neg_apply] at hn
  exact ⟨add_nonneg hp.1 hn.1,by linarith only [hp.2,hn.2]⟩

private theorem integrated_shell_reciprocals {cap c m : ℝ} (hcap : 0 < cap)
    (hc : 0 < c) (hm : 0 < m) :
    (∫ w in Ioo (0:ℝ) m, (min cap (c/w)+min cap (c/(m-w)))) ≤
      4*c*Real.log (1+cap*m/c) := by
  have hA := integrableOn_truncated_reciprocal cap c m hcap.le hc.le
  have hB : IntegrableOn (fun w : ℝ => min cap (c/(m-w))) (Ioo 0 m) := by
    have hMeas : Measurable (fun w : ℝ => min cap (c/(m-w))) :=
      measurable_const.min (measurable_const.div (measurable_const.sub measurable_id))
    apply Integrable.of_bound hMeas.aestronglyMeasurable cap
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hd : 0 ≤ c/(m-w) := div_nonneg hc.le (sub_nonneg.mpr hw.2.le)
    rw [Real.norm_of_nonneg (le_min hcap.le hd)]
    exact min_le_left ..
  have hReflect : (∫ w in Ioo (0:ℝ) m, min cap (c/(m-w))) =
      ∫ w in Ioo (0:ℝ) m, min cap (c/w) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hm.le,
      intervalIntegral.integral_comp_sub_left (fun t => min cap (c/t)),sub_self,sub_zero,
      intervalIntegral.integral_of_le hm.le,integral_Ioc_eq_integral_Ioo]
  rw [integral_add hA hB,hReflect]
  linarith only [integral_min_reciprocal_log hcap hc hm.le]

theorem physicalSquareShell_price (D : Trial) (hTrial : MomentTrial D) (j : ℕ)
    (η : Measure Level) (hη : η ≤ (freeMeasure D).restrict (cdfBand D j))
    {u : ℝ} (hu : 0 < u) (hL : restrictedMeanDiameter D η ≤ u/2) :
    let M := clockMass D.N D.β D.ρ * bandValue D.s j
    let m := η.real univ
    (∫ q, physicalSquareShellAt D u q ∂η) ≤
      (256/M)*Real.log (1+m*u^2*M/16) := by
  let M := clockMass D.N D.β D.ρ * bandValue D.s j
  let m := η.real univ
  let L := essInf (expectedSelfOverlap D) η
  let R := essSup (expectedSelfOverlap D) η
  let : IsFiniteMeasure η := ⟨lt_of_le_of_lt (rvFiniteOf D j η hη) ENNReal.ofReal_lt_top⟩
  have hClock : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    have hs := D.positiveSize
    have hb := D.positiveBeta
    have ht := hTrial.2.2.1
    positivity
  have hM : 0 < M := mul_pos hClock (Geometry.bandValue_pos D j)
  by_cases hm : 0 < m
  swap
  · have he : η = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact (measureReal_eq_zero_iff (measure_ne_top η _)).mp
        (le_antisymm (not_lt.mp hm) measureReal_nonneg)
    simp [he]
  obtain ⟨_,hMon,_,g,hg,hEq,_⟩ := spinMomentsBracketsMeanEvolution_of_base D hTrial.1 hTrial.2.2.1
  have hMeas : Measurable (expectedSelfOverlap D) := by
    rw [show expectedSelfOverlap D = fun x : Level => g (x:ℝ) from funext fun x => (hEq x).symm]
    exact hg.continuous.measurable.comp measurable_subtype_coe
  let P := volume.restrict (Ioo (0:ℝ) m)
  let Q := restrictedQuantile η
  let f := physicalSquareShellAt D u ∘ Q
  have hQ : Measurable Q := rvQuantile_measurable η
  have hPush : P.map Q = η := rvRankSlice_eq η
  have hf : Measurable f := (physicalSquareShellAt_measurable D u).comp hQ
  have hInt : Integrable f P := by
    refine Integrable.of_bound (μ := P) hf.aestronglyMeasurable (8*u^2) (.of_forall fun w => ?_)
    change ‖physicalSquareShellAt D u (Q w)‖ ≤ 8*u^2
    rw [Real.norm_of_nonneg (physicalSquareShellAt_bounds D u hu.le (Q w)).1]
    exact (physicalSquareShellAt_bounds D u hu.le (Q w)).2
  let cap := 4*u^2
  let c := 64/M
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hPoint (w : ℝ) (hw : w ∈ Ioo (0:ℝ) m) :
      f w ≤ min cap (c/w)+min cap (c/(m-w)) := by
    have hLeft := actualRestrictedWindows D j η hTrial hη 0 w le_rfl hw.1 hw.2.le
    have hRight := actualRestrictedWindows D j η hTrial hη w m hw.1.le hw.2 le_rfl
    rcases hLeft with ⟨hProbL,_,a,_,_,_,hLeft⟩
    rcases hRight with ⟨hProbR,_,b,_,_,_,hRight⟩
    let πL := windowLaw η 0 w
    let πR := windowLaw η w m
    let x := centeredSelf D (Q w)
    let yL := projectedWindowScore D (Q w) πL
    let yR := projectedWindowScore D (Q w) πR
    have hRange (v : ℝ) (hv : v ∈ Ioo (0:ℝ) m) :
        expectedSelfOverlap D (Q v) ∈ Icc L R := rvEssRange D hMon hMeas η v hv
    have hLMean := rvWindowMean_bounds D η hMeas 0 w L R hw.1
      (fun v hv => hRange v ⟨hv.1,hv.2.trans hw.2⟩) hProbL
    have hRMean := rvWindowMean_bounds D η hMeas w m L R hw.2
      (fun v hv => hRange v ⟨hw.1.trans hv.1,hv.2⟩) hProbR
    rcases hLeft w hw.1 hw.2 with ⟨hLpL,hEL,_,hLess⟩
    rcases hRight w hw.1 hw.2 with ⟨hLpR,hER,hMore,_⟩
    have hLt : ∀ᵐ z ∂physicalLaw D, -x z ≤ (R-L)+(-yL z) := by
      filter_upwards [hLess le_rfl] with z hz
      change windowMean D πL - expectedSelfOverlap D (Q w) + yL z ≤ x z at hz
      linarith only [hz,hLMean.1,(hRange w hw).2]
    have hGt : ∀ᵐ z ∂physicalLaw D, x z ≤ (R-L)+yR z := by
      filter_upwards [hMore le_rfl] with z hz
      change x z ≤ windowMean D πR - expectedSelfOverlap D (Q w) + yR z at hz
      linarith only [hz,hRMean.2,(hRange w hw).1]
    have hx : Measurable x :=
      measurable_centered D _
    have hL' : Integrable (fun z => (-yL z)^2) (physicalLaw D) := by
      simpa only [neg_sq] using hLpL.integrable_sq
    have hEL' : (∫ z, (-yL z)^2 ∂physicalLaw D) ≤ 16/(M*w) := by
      simpa only [neg_sq,sub_zero] using hEL
    have up := signed_square_window (physicalLaw D) hu hL hx hLpR.integrable_sq hER hGt
    have dn := signed_square_window (physicalLaw D) hu hL hx.neg hL' hEL' hLt
    simp only [Pi.neg_apply] at dn
    change physicalSquareShellAt D u (Q w) ≤ _
    rw [physicalSquareShellAt_eq D u hu.le]
    have hUpper : (∫ z, signedSquareShell u (x z) ∂physicalLaw D) ≤ min cap (c/(m-w)) :=
      up.trans_eq (by
        change min (4*u^2) (4*(16/(M*(m-w)))) = min (4*u^2) ((64/M)/(m-w))
        rw [div_div,← mul_div_assoc]
        norm_num)
    have hLower : (∫ z, signedSquareShell u (-x z) ∂physicalLaw D) ≤ min cap (c/w) :=
      dn.trans_eq (by dsimp [cap,c]; congr 1; ring)
    linarith only [hUpper,hLower]
  have hRecip (g : ℝ → ℝ) (hg : Measurable g) (hNon : ∀ w ∈ Ioo (0:ℝ) m, 0 ≤ g w) :
      Integrable (fun w => min cap (c/g w)) P := by
    apply Integrable.of_bound (measurable_const.min (measurable_const.div hg)).aestronglyMeasurable cap
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    change ‖min cap (c/g w)‖ ≤ cap
    rw [Real.norm_of_nonneg (le_min hcap.le (div_nonneg hc.le (hNon w hw)))]
    exact min_le_left ..
  have hPay := setIntegral_mono_on hInt
    ((hRecip id measurable_id (fun _ h => h.1.le)).add
      (hRecip (m-·) (measurable_const.sub measurable_id) (fun _ h => sub_nonneg.mpr h.2.le)))
    measurableSet_Ioo hPoint
  have hEqInt : (∫ q, physicalSquareShellAt D u q ∂η) = (∫ w, f w ∂P) := by
    conv_lhs => rw [← hPush]
    exact integral_map hQ.aemeasurable (physicalSquareShellAt_measurable D u).aestronglyMeasurable
  dsimp only
  calc
    _ = _ := hEqInt
    _ ≤ _ := hPay.trans (integrated_shell_reciprocals hcap hc hm)
    _ = _ := by
      dsimp [cap,c,m,M]
      congr 1
      · ring
      · congr 1
        have hMne : clockMass D.N D.β D.ρ * bandValue D.s j ≠ 0 := hM.ne'
        field_simp [hMne]; ring

end
end SKSharp
