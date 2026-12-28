module
public import UShortColumnLedger
public import UShortCenteredSquares

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 2100000 in
theorem physical_centered_triangle_price {T : Type} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    {F : T → Sample D → ℝ}
    (hF : Measurable (Function.uncurry F)) {U : ℝ} (hU : 0 ≤ U)
    (hF' : ∀ z sample, |F z sample| ≤ U)
    {w : Level → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ q, |w q| ≤ B)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ R)
    (J : ℕ) {A₀ C₀ D₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hRow : ∀ z, (∫ u,(centeredListTest (physicalLaw D) F z u)^2 ∂physicalLaw D) ≤ C₀^2)
    (hCol : (∫ q,∫ ω,(w q*rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ D₀)
    (hList : ∀ {I : Type} [Fintype I], ∀ ν : I → Measure T,
      (∀ i, IsFiniteMeasure (ν i)) → (∑ i,ν i) ≤ χ →
      ∀ c : I → T → ℝ, (∀ i, Measurable (c i)) → (∀ i z, |c i z| ≤ 1) →
        (∑ i,variance (fun p => ∫ z,c i z*F z p ∂ν i) (physicalLaw D)) ≤ A₀) :
    (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel (physicalLaw D)
        (centeredListTest (physicalLaw D) F) (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ) ≤
      2*((J:ℝ)*(Real.sqrt A₀*Real.sqrt (64*B^2/clockMass D.N D.β D.ρ))+
        C₀*Real.sqrt (cutMesh (2*R) J*χ.real univ)*Real.sqrt ((2*K*R)*D₀)) := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  let F₀ := centeredListTest P F
  let G (q : Level) (p : Sample D) := w q*rawPlanted D q p
  let g (q : Level) := Real.sqrt (∫ p,(G q p)^2 ∂P)
  have hFm : Measurable (Function.uncurry F₀) := centeredListTest_joint P hF
  have hFb (z : T) (p : Sample D) : |F₀ z p| ≤ 2*U := centeredListTest_bound P hF' z p
  have hGm : Measurable (Function.uncurry G) := (hw.comp measurable_fst).mul (rawPlanted_joint D)
  have hGb (q : Level) (p : Sample D) : |G q p| ≤ 4*B := by
    change |w q*rawPlanted D q p| ≤ 4*B
    rw [abs_mul,mul_comm 4 B]
    exact mul_le_mul (hW q) (rawPlanted_bound D q p) (abs_nonneg _) hB
  have hG₂ (q : Level) : 0 ≤ (∫ p,(G q p)^2 ∂P) := integral_nonneg fun _ => sq_nonneg _
  have hg : Measurable g :=
    (hGm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt
  have hF₂ (z : T) : MemLp (F₀ z) 2 P :=
    MemLp.of_bound (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hFb z p)
  have hGₚ (q : Level) : MemLp (G q) 2 P :=
    MemLp.of_bound (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGb q p)
  have hgB (q : Level) : g q ≤ 4*B := by
    have h := integral_mono_of_nonneg (μ:=P) (.of_forall fun p => sq_nonneg (G q p))
      (integrable_const ((4*B)^2)) (.of_forall fun p => sq_le_sq.mpr (by
        simpa [abs_of_nonneg (show 0 ≤ 4*B by positivity)] using hGb q p))
    simpa [g,Real.sqrt_sq (show 0 ≤ 4*B by positivity)] using (Real.sqrt_le_sqrt h)
  have hD₀ : (∫ q,g q^2 ∂η) ≤ D₀ := by
    simpa only [g,Real.sq_sqrt (hG₂ _),G] using hCol
  apply physical_triangle_covariance_price D hzero hcont χ η P hη hFm hGm
    (mul_nonneg (by norm_num) hU) hFb hGb hR hK ht hx hχ hSpan J hC₀ hg
    (fun _ => Real.sqrt_nonneg _) hgB (cutCovKernel_second_moment P hF₂ hGₚ hRow hC₀) hD₀
  · dsimp only
    intro c hc hL u hu n
    have hUm : Measurable u := by rcases hu with rfl|rfl <;> assumption
    let Rct (a : Fin (cellIndex R 1+1)×Fin (2^n.val)) :=
      χ.restrict (cutListRect R (fullFreeRank D ∘ t) (fullFreeRank D ∘ u) n.val a.1 a.2)
    let _ : ∀ a, IsFiniteMeasure (Rct a) := fun _ => by dsimp only [Rct]; infer_instance
    have hRct : (∑ a,Rct a) ≤ χ :=
      cutListRect_restriction_sum χ ((fullFreeRank_measurable D).comp ht)
        ((fullFreeRank_measurable D).comp hUm) _ _
    have hVar (a : Fin (cellIndex R 1+1)×Fin (2^n.val)) :=
      centered_list_average_variance (Rct a) P hF hc hL hF'
    change (∑ a,∫ p,(∫ z,c z*centeredListTest P F z p ∂(Rct a))^2 ∂P) ≤ A₀
    simp_rw [hVar]
    exact hList Rct (fun _ => inferInstance) hRct (fun _ => c) (fun _ => hc) (fun _ => hL)
  · dsimp only
    exact fun n => physical_column_square_ledger D hD hR hv hB _ n.val η hη hCar hMass hw hW

set_option maxHeartbeats 2100000 in
theorem physical_ae_centered_triangle_price {T : Type} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    {F : T → Sample D → ℝ}
    (hF : Measurable (Function.uncurry F)) {U : ℝ} (hU : 0 ≤ U)
    (hF' : ∀ z sample, |F z sample| ≤ U)
    {w : Level → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ q, |w q| ≤ B)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ R)
    (J : ℕ) {A₀ C₀ D₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hRow : ∀ᵐ z ∂χ, (∫ u,(centeredListTest (physicalLaw D) F z u)^2 ∂physicalLaw D) ≤ C₀^2)
    (hCol : (∫ q,∫ ω,(w q*rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ D₀)
    (hList : ∀ {I : Type} [Fintype I], ∀ ν : I → Measure T,
      (∀ i, IsFiniteMeasure (ν i)) → (∑ i,ν i) ≤ χ →
      ∀ c : I → T → ℝ, (∀ i, Measurable (c i)) → (∀ i z, |c i z| ≤ 1) →
        (∑ i,variance (fun p => ∫ z,c i z*F z p ∂ν i) (physicalLaw D)) ≤ A₀) :
    (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel (physicalLaw D)
        (centeredListTest (physicalLaw D) F) (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ) ≤
      2*((J:ℝ)*(Real.sqrt A₀*Real.sqrt (64*B^2/clockMass D.N D.β D.ρ))+
        C₀*Real.sqrt (cutMesh (2*R) J*χ.real univ)*Real.sqrt ((2*K*R)*D₀)) := by
  classical
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  let V (z : T) := ∫ p,(centeredListTest P F z p)^2 ∂P
  let S := {z | V z ≤ C₀^2}
  let F' (z : T) (p : Sample D) := if z ∈ S then F z p else 0
  have hV : Measurable V :=
    ((centeredListTest_joint P hF).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hS : MeasurableSet S := measurableSet_le hV measurable_const
  have hFₘ : Measurable (Function.uncurry F') :=
    hF.ite (measurable_fst hS) measurable_const
  have hFᵦ (z : T) (p : Sample D) : |F' z p| ≤ U := by
    by_cases hz : z∈S
    · simpa only [F',ite_eq_left hz] using hF' z p
    · simpa only [F',ite_eq_right hz,abs_zero] using hU
  have hEq (z : T) (hz : z∈S) : F' z = F z := funext fun p => ite_eq_left hz
  have hEq₀ (z : T) (hz : z∉S) : F' z = 0 := funext fun p => ite_eq_right hz
  have hRow' (z : T) : (∫ p,(centeredListTest P F' z p)^2 ∂P) ≤ C₀^2 := by
    by_cases hz : z∈S
    · simpa only [V,centeredListTest,hEq z hz] using (show V z ≤ C₀^2 from hz)
    · simp [centeredListTest,hEq₀ z hz,sq_nonneg]
  have hSae : ∀ᵐ z ∂χ, z∈S := hRow
  have hLhs : (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel P
      (centeredListTest P F) (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ) =
      ∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel P
      (centeredListTest P F') (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ := by
    apply integral_congr_ae
    filter_upwards [hSae] with z hz
    simp only [cutCovKernel,centeredListTest,hEq z hz]
  rw [hLhs]
  apply physical_centered_triangle_price D hD hzero hcont χ η hη hv hCar hMass
    hFₘ hU hFᵦ hw hB hW hR hK ht hx hχ hSpan J hC₀ hRow' hCol
  intro I hI ν hνI hν c hc hc'
  have hνχ (i : I) : ν i ≤ χ := (Measure.le_sum ν i).trans (Measure.sum_fintype ν ▸ hν)
  have he (i : I) : (fun p => ∫ z,c i z*F' z p ∂(ν i)) = fun p => ∫ z,c i z*F z p ∂(ν i) := by
    funext p
    apply integral_congr_ae
    filter_upwards [hSae.filter_mono (ae_mono (hνχ i))] with z hz
    rw [hEq z hz]
  simp_rw [he]
  exact hList ν hνI hν c hc hc'

end
end SKSharp.UpperFlank
