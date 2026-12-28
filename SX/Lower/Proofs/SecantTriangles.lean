module
public import SX.Lower.Statements.Secant
public import KWindowKernelArea
public import KTriangleJumpPrice
public import ShortThermalJetBV

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology
open SKSharp.Scalar SKSharp.Thermal

private noncomputable def lsConst (β H : ℝ) (R : ℕ → ℝ) : ℝ :=
  β^4*H + β^6/2*(kernelSampleCap β R gradientSquare*kernelSampleRate β R hessianSquare +
    kernelSampleCap β R gradientSquare*kernelSampleCap β R hessianSquare)

private noncomputable def leConst (β : ℝ) (R : ℕ → ℝ) : ℝ :=
  β^4*kernelSampleRate β R hessianSquare +
    β^6/2*(kernelSampleCap β R gradientSquare*kernelSampleRate β R hessianSquare)

private theorem lsConst_nonneg {β H : ℝ} {R : ℕ → ℝ} (hR₀ : ∀ j, 0 ≤ R j) (hH : 0 ≤ H) :
    0 ≤ lsConst β H R := by
  unfold lsConst
  have h4 : 0 ≤ β^4 := by positivity
  have h6 : 0 ≤ β^6/2 := by positivity
  have hc := kernelSampleCap_nonneg β hR₀ gradientSquare
  have hr := kernelSampleRate_nonneg β hR₀ hessianSquare
  have hc2 := kernelSampleCap_nonneg β hR₀ hessianSquare
  exact add_nonneg (mul_nonneg h4 hH)
    (mul_nonneg h6 (add_nonneg (mul_nonneg hc hr) (mul_nonneg hc hc2)))

private theorem leConst_nonneg {β : ℝ} {R : ℕ → ℝ} (hR₀ : ∀ j, 0 ≤ R j) :
    0 ≤ leConst β R := by
  unfold leConst
  have h4 : 0 ≤ β^4 := by positivity
  have h6 : 0 ≤ β^6/2 := by positivity
  have hc := kernelSampleCap_nonneg β hR₀ gradientSquare
  have hr := kernelSampleRate_nonneg β hR₀ hessianSquare
  exact add_nonneg (mul_nonneg h4 hr) (mul_nonneg h6 (mul_nonneg hc hr))

private theorem abs_combine {p q P Q X Y x0 y0 : ℝ} (hp : 0 ≤ p) (hpP : p ≤ P)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) (hX : |X| ≤ x0) (hY : |Y| ≤ y0) :
    |p*X + q*Y| ≤ P*x0 + Q*y0 :=
  (abs_add_le _ _).trans (add_le_add
    (by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_mul hpP hX (abs_nonneg _) (hp.trans hpP))
    (by
      rw [abs_mul, abs_of_nonneg hq]
      exact mul_le_mul hqQ hY (abs_nonneg _) (hq.trans hqQ)))

private theorem startSlope_eq (θ : ℝ) (μ : Paper.ParisiMeasure) {x c : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    covarianceKernelStartSlope θ μ (x,c) = θ^4*kernelHessianResponse θ μ x c +
      θ^6/2*kernelSlopeArea θ μ gradientSquare hessianSquare x c := by
  have hk : ((kernelLevel x : Paper.Overlap) : ℝ) = x :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hx)
  unfold covarianceKernelStartSlope kernelSlopeArea
  dsimp only
  rw [hk]

private theorem endSlope_eq (θ : ℝ) (μ : Paper.ParisiMeasure) {z c : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) :
    covarianceKernelEndSlope θ μ (z,c) = θ^4*kernelSampleMagnetization θ μ hessianSquare z c +
      θ^6/2*kernelSlopeArea θ μ hessianSquare gradientSquare z c := by
  have hk : ((kernelLevel z : Paper.Overlap) : ℝ) = z :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hI : (∫ l in (0:ℝ)..z, parisiCDF μ l * kernelSampleProduct θ μ gradientSquare hessianSquare l z c)
      = ∫ l in (0:ℝ)..z, parisiCDF μ l * kernelSampleProduct θ μ hessianSquare gradientSquare l c z := by
    apply intervalIntegral.integral_congr
    intro l _
    dsimp only
    rw [kernelSampleProduct_symm]
  unfold covarianceKernelEndSlope kernelSlopeArea
  dsimp only
  rw [hk, hI]

private theorem magnetization_lip {θ B : ℝ} {R : ℕ → ℝ} (hθ : θ ≠ 0) (hB : θ^2 ≤ B^2)
    (hR : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure) (z b c : ℝ) :
    ‖kernelSampleMagnetization θ μ hessianSquare z c - kernelSampleMagnetization θ μ hessianSquare z b‖ ≤
      kernelSampleRate B R hessianSquare * |c - b| := by
  have hK := kernelSampleRate_nonneg B hR₀ hessianSquare
  have hfa : ∀ ω : Paper.BrownianSample, ‖M θ μ (kernelLevel z) ω‖ ≤ 1 := by
    intro ω
    rw [M, jetProcess, parisiSpatialJet_one]
    exact norm_parisiGradient_le_one θ μ _
  have hf : Measurable (M θ μ (kernelLevel z)) :=
    measurable_jetProcess_succ θ hθ μ 0 (kernelLevel z).property
  have hi : ∀ t : ℝ, Integrable
      (fun ω => M θ μ (kernelLevel z) ω * kernelSample θ μ hessianSquare z t ω)
      canonicalBrownianMeasure := by
    intro t
    refine (integrable_const (kernelSampleCap B R hessianSquare)).mono'
      (hf.mul (measurable_kernelSample θ hθ μ hessianSquare z t)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hfa ω) (kernelSample_cap_common hB hR μ hessianSquare z t ω)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp : ∀ ω : Paper.BrownianSample,
      ‖M θ μ (kernelLevel z) ω * kernelSample θ μ hessianSquare z c ω -
        M θ μ (kernelLevel z) ω * kernelSample θ μ hessianSquare z b ω‖ ≤
        kernelSampleRate B R hessianSquare * |c - b| := by
    intro ω
    have h := (kernelSample_end_lip_common hθ hB hR hR₀ μ hessianSquare z ω).dist_le_mul c b
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hK] at h
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul (hfa ω) h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold kernelSampleMagnetization productExpectation
  rw [← integral_sub (hi c) (hi b)]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
      (C := kernelSampleRate B R hessianSquare * |c - b|) (.of_forall hp)

private theorem start_bound {θ β H : ℝ} {R : ℕ → ℝ} (hθ0 : 0 < θ) (hθB : θ^2 ≤ β^2)
    (hθβ : θ ≤ β) (hJ : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure)
    {x y w : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y)
    (hH : |kernelHessianResponse θ μ y w - kernelHessianResponse θ μ x w| ≤ H*(y-x)) :
    |covarianceKernelStartSlope θ μ (y,w) - covarianceKernelStartSlope θ μ (x,w)| ≤
      lsConst β H R * (y-x) := by
  have hθ : θ ≠ 0 := hθ0.ne'
  have hθ0' : 0 ≤ θ := hθ0.le
  have hsplit : covarianceKernelStartSlope θ μ (y,w) - covarianceKernelStartSlope θ μ (x,w) =
      θ^4*(kernelHessianResponse θ μ y w - kernelHessianResponse θ μ x w) +
      θ^6/2*(kernelSlopeArea θ μ gradientSquare hessianSquare y w -
        kernelSlopeArea θ μ gradientSquare hessianSquare x w) := by
    rw [startSlope_eq θ μ hy, startSlope_eq θ μ hx]
    ring
  have hA := kernelSlopeArea_start_common (c := w) hθ hθB hJ hR₀ μ gradientSquare hessianSquare
    hx.1 hxy hy.2
  rw [Real.norm_eq_abs] at hA
  rw [hsplit]
  have key := abs_combine (p := θ^4) (q := θ^6/2) (P := β^4) (Q := β^6/2)
    (by positivity) (by gcongr) (by positivity) (by gcongr) hH hA
  unfold lsConst
  refine key.trans_eq ?_
  ring

private theorem end_bound {θ β : ℝ} {R : ℕ → ℝ} (hθ0 : 0 < θ) (hθB : θ^2 ≤ β^2)
    (hθβ : θ ≤ β) (hJ : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (μ : Paper.ParisiMeasure)
    {w x y : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    |covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,x)| ≤
      leConst β R * |y-x| := by
  have hθ : θ ≠ 0 := hθ0.ne'
  have hsplit : covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,x) =
      θ^4*(kernelSampleMagnetization θ μ hessianSquare w y -
        kernelSampleMagnetization θ μ hessianSquare w x) +
      θ^6/2*(kernelSlopeArea θ μ hessianSquare gradientSquare w y -
        kernelSlopeArea θ μ hessianSquare gradientSquare w x) := by
    rw [endSlope_eq θ μ hw, endSlope_eq θ μ hw]
    ring
  have hM := magnetization_lip (B := β) hθ hθB hJ hR₀ μ w x y
  have hA := kernelSlopeArea_end_common (b := x) (c := y) hθ hθB hJ hR₀ μ hessianSquare
    gradientSquare hw
  rw [Real.norm_eq_abs] at hM hA
  rw [hsplit]
  have key := abs_combine (p := θ^4) (q := θ^6/2) (P := β^4) (Q := β^6/2)
    (by positivity) (by gcongr) (by positivity) (by gcongr) hM hA
  unfold leConst
  refine key.trans_eq ?_
  ring

private theorem rem_start (θ : ℝ) (μ : Paper.ParisiMeasure) {x y w : ℝ} (hxy : x ≤ y)
    (hyw : y ≤ w) :
    movingKernelRemainder θ μ x y w =
      covarianceKernelStartSlope θ μ (y,w) - covarianceKernelStartSlope θ μ (x,w) := by
  have hn : w ∉ Ico x y := fun h => (not_lt.mpr hyw) h.2
  have hyw' : y ≤ w := hyw
  unfold movingKernelRemainder movingKernelSlope
  simp only [hyw', (hxy.trans hyw), ↓reduceIte]
  rw [indicator_of_notMem hn, add_zero]

private theorem rem_end (θ : ℝ) (μ : Paper.ParisiMeasure) {x y w : ℝ} (hxy : x ≤ y)
    (hwx : w < x) :
    movingKernelRemainder θ μ x y w =
      covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,x) := by
  have hn : w ∉ Ico x y := fun h => (not_le.mpr hwx) h.1
  have hy : ¬ y ≤ w := not_le.mpr (hwx.trans_le hxy)
  have hx : ¬ x ≤ w := not_le.mpr hwx
  unfold movingKernelRemainder movingKernelSlope
  simp only [hy, hx, ↓reduceIte]
  rw [indicator_of_notMem hn, add_zero]

private theorem rem_mid (θ : ℝ) (μ : Paper.ParisiMeasure) {x y w : ℝ} (hxw : x ≤ w)
    (hwy : w < y) :
    movingKernelRemainder θ μ x y w =
      (covarianceKernelEndSlope θ μ (w,y) - covarianceKernelEndSlope θ μ (w,w)) +
        (covarianceKernelStartSlope θ μ (w,w) - covarianceKernelStartSlope θ μ (x,w)) := by
  have hy : ¬ y ≤ w := not_le.mpr hwy
  have hm : w ∈ Ico x y := ⟨hxw, hwy⟩
  unfold movingKernelRemainder movingKernelSlope
  simp only [hy, hxw, ↓reduceIte]
  rw [indicator_of_mem hm]
  unfold movingKernelStep
  ring

private theorem smooth_remainder {β H : ℝ} {R : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 < θ)
    (hθB : θ^2 ≤ β^2) (hθβ : θ ≤ β) (hJ : JetCaps θ R) (hR₀ : ∀ j, 0 ≤ R j) (hH : 0 ≤ H)
    (μ : Paper.ParisiMeasure)
    (hHs : ∀ p q r : Paper.Overlap, p ≤ q → q ≤ r →
      |kernelHessianResponse θ μ q r - kernelHessianResponse θ μ p r| ≤ H*((q:ℝ)-p))
    (a b z : Paper.Overlap) (hab : a ≤ b) :
    |movingKernelRemainder θ μ a b z| ≤ (lsConst β H R + leConst β R) * ((b:ℝ)-a) := by
  have hab' : (a:ℝ) ≤ b := hab
  have hba : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr hab'
  have hLs := lsConst_nonneg (β := β) hR₀ hH
  have hLe := leConst_nonneg (β := β) hR₀
  rcases le_or_gt (b:ℝ) (z:ℝ) with h1 | h1
  · rw [rem_start θ μ hab' h1]
    have h := start_bound hθ0 hθB hθβ hJ hR₀ μ a.property b.property hab' (hHs a b z hab h1)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hba)
  · rcases le_or_gt (a:ℝ) (z:ℝ) with h2 | h2
    · rw [rem_mid θ μ h2 h1]
      have e := end_bound hθ0 hθB hθβ hJ hR₀ μ z.property (x := (z:ℝ)) (y := (b:ℝ))
      have s := start_bound hθ0 hθB hθβ hJ hR₀ μ a.property z.property h2
        (hHs a z z h2 le_rfl)
      have hzb : |(b:ℝ) - z| = (b:ℝ) - z := abs_of_nonneg (sub_nonneg.mpr h1.le)
      rw [hzb] at e
      have hsum := (abs_add_le _ _).trans (add_le_add e s)
      refine hsum.trans ?_
      nlinarith [mul_nonneg hLs (sub_nonneg.mpr h1.le), mul_nonneg hLe (sub_nonneg.mpr h2)]
    · rw [rem_end θ μ hab' h2]
      have e := end_bound hθ0 hθB hθβ hJ hR₀ μ z.property (x := (a:ℝ)) (y := (b:ℝ))
      rw [abs_of_nonneg hba] at e
      exact e.trans (mul_le_mul_of_nonneg_right (by linarith) hba)

public theorem SecantTriangles : SKSharp.Low.SecantTrianglesStatement := by
  unfold SKSharp.Low.SecantTrianglesStatement
  intro β hβ H hH
  unfold SKSharp.Low.SecantHessian at hH
  obtain ⟨hH0, hHb⟩ := hH
  have hβ0 : 0 < β := by linarith
  obtain ⟨R, hR₀, hR⟩ := windowJetCaps β hβ0
  refine ⟨lsConst β H R + leConst β R, ?_⟩
  unfold SKSharp.Low.SecantSmooth
  refine ⟨add_nonneg (lsConst_nonneg hR₀ hH0) (leConst_nonneg hR₀), ?_⟩
  intro d hd μ a b z hab
  have hdpos : 0 < d := lt_of_lt_of_le (by have := pow_pos hβ0 2; linarith) hd.1
  have hd0 : 0 ≤ d := hdpos.le
  have hθ0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hθsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have hθB : Real.sqrt d ^ 2 ≤ β ^ 2 := by rw [hθsq]; exact hd.2
  have hθβ : Real.sqrt d ≤ β := by
    calc Real.sqrt d ≤ Real.sqrt (β^2) := Real.sqrt_le_sqrt hd.2
      _ = β := Real.sqrt_sq hβ0.le
  have hJ : JetCaps (Real.sqrt d) R := hR _ hθ0 (by rw [hθsq]; exact hd)
  have hHs : ∀ p q r : Paper.Overlap, p ≤ q → q ≤ r →
      |kernelHessianResponse (Real.sqrt d) μ q r - kernelHessianResponse (Real.sqrt d) μ p r| ≤
        H*((q:ℝ)-p) :=
    fun p q r hpq hqr => hHb d hd μ p q r hpq hqr
  exact smooth_remainder hθ0 hθB hθβ hJ hR₀ hH0 μ hHs a b z hab

end SKSharp.Lower.Proofs
