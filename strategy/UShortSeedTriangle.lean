module
public import UShortTriangleReceiver
public import UShortSeedRows
public import UShortNormalizedSlots

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
theorem physical_unary_seed_triangle {T : Type} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    (hχMass : χ.real univ ≤ 2*v) {q : T → Level} (hq : Measurable q)
    (hqDom : χ.map q ≤ freeMeasure D) (hqCdf : ∀ᵐ z ∂χ, v ≤ cdf D (q z))
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0)
    {w : Level → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ q, |w q| ≤ B)
    {r A K : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (j m : ℕ) {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ upperTotalSpan r A j m)
    {C₀ D₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hRow : ∀ᵐ z ∂χ, (∫ ω,(centeredListTest (physicalLaw D)
      (fun z p => φ (rawPlanted D (q z) p)) z ω)^2 ∂physicalLaw D) ≤ C₀^2)
    (hCol : (∫ q,∫ ω,(w q*rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ D₀) :
    let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
    (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel (physicalLaw D)
        (centeredListTest (physicalLaw D) (fun z p => φ (rawPlanted D (q z) p)))
        (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ) ≤
      128*(J:ℝ)*B/clockMass D.N D.β D.ρ+
        2*C₀*upperTriangleTerminal r A j m*Real.sqrt (2*K*χ.real univ*D₀) := by
  let F (z : T) (p : Sample D) := φ (rawPlanted D (q z) p)
  let Q (p : T×Sample D) : Level×Sample D := (q p.1,p.2)
  have hQ : Measurable Q := (hq.comp measurable_fst).prodMk measurable_snd
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (φ ∘ (Function.uncurry (rawPlanted D) ∘ Q))
    exact hφ.continuous.measurable.comp ((rawPlanted_joint D).comp hQ)
  have hFb (z : T) (p : Sample D) : |F z p| ≤ 4 := by
    have h := hφ.dist_le_mul (rawPlanted D (q z) p) 0
    rw [Real.dist_eq,Real.dist_eq,hφ₀,sub_zero,sub_zero] at h
    exact (by simpa only [F,NNReal.coe_one,one_mul] using h :
      |F z p| ≤ |rawPlanted D (q z) p|).trans (rawPlanted_bound D _ _)
  let M := clockMass D.N D.β D.ρ
  have hList {I : Type} [Fintype I] (ν : I → Measure T) (hνI : ∀ i, IsFiniteMeasure (ν i))
      (hν : (∑ i,ν i) ≤ χ) (a : I → T → ℝ) (ha : ∀ i, Measurable (a i))
      (haB : ∀ i z, |a i z| ≤ 1) :
      (∑ i,variance (fun p => ∫ z,a i z*F z p ∂(ν i)) (physicalLaw D)) ≤ 64*(1:ℝ)^2/M := by
    let _ : ∀ i, IsFiniteMeasure (ν i) := hνI
    exact (unary_partition_seed D hD hv χ hχMass ν hν hq hqDom hqCdf hφ hφ₀ ha haB).trans_eq (by
      rw [one_pow,mul_one])
  have h := physical_triangle_scheduled D hD hzero hcont χ η hη hv hCar hMass (F:=F) hFm
    (by norm_num : (0:ℝ) ≤ 4) hFb hw hB hW hr hA hK j m ht hx hχ hSpan
    (by norm_num : (0:ℝ) ≤ 64) (by norm_num : (0:ℝ) ≤ 1) hC₀ hRow hCol hList
  dsimp only at h ⊢
  rw [show Real.sqrt 64 = 8 by rw [← Real.sqrt_sq (by norm_num : 0 ≤ (8:ℝ))]; norm_num,mul_one] at h
  exact h.trans_eq (by congr 1; ring)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
theorem physical_mixed_seed_triangle {T : Type} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    (hχMass : χ.real univ ≤ 2*v) {q t' : T → Level} (hq : Measurable q) (ht' : Measurable t')
    (hqDom : χ.map q ≤ freeMeasure D) (htDom : χ.map t' ≤ freeMeasure D)
    (htCar : ∀ᵐ z ∂χ, t' z ∈ pinCarrier D v)
    {W H L : ℝ} (hW' : 0 < W) (hH : 0 ≤ H) (hHW : H ≤ W) (hL : 0 ≤ L)
    {w : Level → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ q, |w q| ≤ B)
    {r A K : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hMixed : weightedMixedMoment D χ q t' W 2 ≤ L*A^(1/200:ℝ)/clockMass D.N D.β D.ρ)
    (j m : ℕ) {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ upperTotalSpan r A j m)
    {C₀ D₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hRow : ∀ᵐ z ∂χ, (∫ ω,(centeredListTest (physicalLaw D)
      (fun z p => SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t' z) p) z ω)^2
      ∂physicalLaw D) ≤ C₀^2)
    (hCol : (∫ q,∫ ω,(w q*rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ D₀) :
    let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
    (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel (physicalLaw D)
        (centeredListTest (physicalLaw D)
          (fun z p => SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t' z) p))
        (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ) ≤
      16*(J:ℝ)*B*Real.sqrt (8*(L+8))*(W*A^(1/400:ℝ))/clockMass D.N D.β D.ρ+
        2*C₀*upperTriangleTerminal r A j m*Real.sqrt (2*K*χ.real univ*D₀) := by
  let F (z : T) (p : Sample D) := SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t' z) p
  let Q (p : T×Sample D) : Level×Sample D := (q p.1,p.2)
  let T' (p : T×Sample D) : Level×Sample D := (t' p.1,p.2)
  have hQ : Measurable Q := (hq.comp measurable_fst).prodMk measurable_snd
  have hT : Measurable T' := (ht'.comp measurable_fst).prodMk measurable_snd
  have hClip : LipschitzWith 1 (SKUpper.clip H) := (LipschitzWith.id.const_min _).const_max _
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable ((SKUpper.clip H ∘ (Function.uncurry (rawPlanted D) ∘ Q))*
      (Function.uncurry (rawPlanted D) ∘ T'))
    exact (hClip.continuous.measurable.comp ((rawPlanted_joint D).comp hQ)).mul
      ((rawPlanted_joint D).comp hT)
  have hFb (z : T) (p : Sample D) : |F z p| ≤ 4*H := by
    have hb : |SKUpper.clip H (rawPlanted D (q z) p)| ≤ H := by
      rw [SKUpper.clip,abs_le]
      exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hH).trans hH) (min_le_left _ _)⟩
    change |SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t' z) p| ≤ 4*H
    rw [abs_mul,mul_comm 4 H]
    exact mul_le_mul hb (rawPlanted_bound D _ _) (abs_nonneg _) hH
  have hList {I : Type} [Fintype I] (ν : I → Measure T) (hνI : ∀ i, IsFiniteMeasure (ν i))
      (hν : (∑ i,ν i) ≤ χ) (a : I → T → ℝ) (ha : ∀ i, Measurable (a i)) (haB : ∀ i z, |a i z| ≤ 1) :
      (∑ i,variance (fun p => ∫ z,a i z*F z p ∂(ν i)) (physicalLaw D)) ≤
        (8*(L+8))*(W*A^(1/400:ℝ))^2/clockMass D.N D.β D.ρ := by
    let _ : ∀ i, IsFiniteMeasure (ν i) := hνI
    simpa only [F,mul_assoc] using
      mixed_partition_seed D hD hv χ hχMass ν hν hq ht' hqDom htDom htCar hW' hH hHW hA hMixed a ha haB
  exact physical_triangle_scheduled D hD hzero hcont χ η hη hv hCar hMass (F:=F) hFm
    (by positivity : 0 ≤ 4*H) hFb hw hB hW hr hA hK j m ht hx hχ hSpan
    (by positivity : 0 ≤ 8*(L+8)) (by positivity : 0 ≤ W*A^(1/400:ℝ)) hC₀ hRow hCol hList

end
end SKSharp.UpperFlank
