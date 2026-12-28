module
public import SX.Lower.Statements.Current
public import ULongConeMoments
public import EnergyThermalSignedMoments
public import PathAverage
public import EnergyPhysicalWeak
public import SidesStage
public import ShortMixedDoublePath
public import ShortThermalReassembly
public import SitesRestore
public import SitesCombPartition
public import PlacementComb

namespace SKSharp.Lower.Proofs

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.CompactShape
open scoped Classical ENNReal

private theorem along_mono_aux {P : SKSharp.Low.Parameters}
    {p q : SKSharp.Low.Sample P → Prop}
    (h : SKSharp.Low.Along P p) (f : ∀ X, p X → q X) : SKSharp.Low.Along P q := by
  unfold SKSharp.Low.Along at *
  filter_upwards [h] with b hb
  filter_upwards [hb] with n hn
  intro X hXb hXn
  exact f X (hn X hXb hXn)

private theorem along_and_aux {P : SKSharp.Low.Parameters}
    {p q : SKSharp.Low.Sample P → Prop}
    (h : SKSharp.Low.Along P p) (g : SKSharp.Low.Along P q) :
    SKSharp.Low.Along P (fun X => p X ∧ q X) := by
  unfold SKSharp.Low.Along at *
  filter_upwards [h, g] with b hb hb'
  filter_upwards [hb, hb'] with n hn hn'
  intro X hXb hXn
  exact ⟨hn X hXb hXn, hn' X hXb hXn⟩

private theorem jointDomain_le_of_lt {D : Trial} {j : ℕ} {x : SKSharp.JointTimes j}
    (h : x ∈ SKSharp.jointDomain D j (· < ·)) : x ∈ SKSharp.jointDomain D j (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.imp fun hab => hab.le, h2⟩

private theorem sideAverage_memLp_top (D : Trial) {j : ℕ} (x : SKSharp.JointTimes j)
    (G : SKSharp.JointTest j D.N) :
    MemLp (fun ω : SKSharp.Path.Point D => SKSharp.jointSideAverage D x G ω) ⊤
      (SKSharp.Path.law D) := by
  obtain ⟨C, _, hC⟩ := SKSharp.Heat.Sites.finite_bound G
  have hb : ∀ y, ‖G y‖ ≤ C := fun y => by
    rw [Real.norm_eq_abs]
    exact hC y
  exact SKSharp.Heat.Sites.rawPrefixRead_memLp_top D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1)) G hb

private theorem kernel_jensen {Y : Type} [MeasurableSpace Y] [Finite Y]
    [MeasurableSingletonClass Y] (μ : Measure Y) [IsProbabilityMeasure μ] (F : Y → ℝ) :
    (∫ y, F y ∂μ)^2 ≤ ∫ y, (F y)^2 ∂μ := by
  have hJ := SKSharp.MomentBound.jensen (p := 2) (χ := μ) (F := F)
    (le_of_eq probReal_univ) (Integrable.of_finite) (Integrable.of_finite) two_pos
  simpa only [sq_abs] using hJ

private theorem kernel_jensen_k {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] (κ : Kernel A Y) [IsMarkovKernel κ] (a : A)
    (F : Y → ℝ) : (∫ y, F y ∂(κ a))^2 ≤ ∫ y, (F y)^2 ∂(κ a) :=
  kernel_jensen (κ a) F

private theorem side_sq_le (D : Trial) {j : ℕ} (x : SKSharp.JointTimes j)
    (G : SKSharp.JointTest j D.N) (ω : SKSharp.Path.Point D) :
    (SKSharp.jointSideAverage D x G ω)^2 ≤
      SKSharp.jointSideAverage D x (fun w => (G w)^2) ω := by
  let S := SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1)
  have := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  exact kernel_jensen_k (S.trialSideKernel D) ω (fun y => G (fun o => readSideName D S y (.inl o)))

private theorem fourth_le (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    {r W : ℝ} (hr : 0 < r) (hW : 0 < W) :
    ∫ ω : SKSharp.Path.Point D, (centeredSelf D q ω)^4 ∂SKSharp.Path.law D ≤
      W^4 * SKSharp.Path.replicaMoment D q W 4 := by
  have hmeas : Measurable (fun z => centeredSelf D q z) :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub_const
      (expectedSelfOverlap D q)
  have hF : Measurable (fun z => |centeredSelf D q z / r|^4) :=
    ((hmeas.div_const r).abs).pow_const 4
  have h1 : ∫ ω : SKSharp.Path.Point D, (centeredSelf D q ω)^4 ∂SKSharp.Path.law D =
      r^4 * ∫ ω : SKSharp.Path.Point D, |centeredSelf D q ω / r|^4 ∂SKSharp.Path.law D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [Even.pow_abs ⟨2, rfl⟩, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 4 hr.ne')]
    ring
  have h2 : ∫ ω : SKSharp.Path.Point D, |centeredSelf D q ω / r|^4 ∂SKSharp.Path.law D =
      ∫ z, |centeredSelf D q z / r|^4 ∂(physicalLaw D) :=
    SKSharp.Energy.integral_measure_completion (physicalLaw D) _ hF
  have h3 := SKSharp.UpperFlank.centeredSelf_moment_le_replica D hρ q hr 4
  have h4 := SKSharp.Energy.replicaMoment_scale D q hr 4
  have h5 := SKSharp.Energy.replicaMoment_scale D q hW 4
  rw [h1, h2]
  calc r^4 * ∫ z, |centeredSelf D q z / r|^4 ∂(physicalLaw D)
      ≤ r^4 * SKSharp.Path.replicaMoment D q r 4 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = SKSharp.Path.replicaMoment D q 1 4 := h4.symm
    _ = W^4 * SKSharp.Path.replicaMoment D q W 4 := h5

private theorem budget_le (d C0 C1 : ℕ) :
    SKSharp.Sides.price d C0 ≤ SKSharp.Sides.price d (C0 + 4*C1 + 120) ∧
    (SKSharp.Sides.price d 16)^4 * (((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4) ≤
      SKSharp.Sides.price d (C0 + 4*C1 + 120) := by
  have hq : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  constructor
  · unfold SKSharp.Sides.price
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    apply Nat.mul_le_mul_right
    omega
  · unfold SKSharp.Sides.price
    have e1 : ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4 = (2:ℝ)^(4*C1+56) := by
      have h14 : ((4:ℕ):ℝ)^7 = (2:ℝ)^14 := by norm_num
      rw [h14, ← pow_add, ← pow_mul]
      congr 1
      ring
    rw [e1, ← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    generalize (d+1)^2 = Q at hq ⊢
    have h1 : C1 ≤ C1 * Q := Nat.le_mul_of_pos_right C1 (by omega)
    nlinarith [h1, hq]

private theorem abstract_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H H' c : Ω → ℝ) {r P : ℝ} (hr : 0 < r)
    (hH : MemLp H ⊤ μ) (hH' : MemLp H' ⊤ μ) (hc2 : MemLp (fun ω => c ω ^ 2) ⊤ μ)
    (hc4 : MemLp (fun ω => c ω ^ 4) ⊤ μ)
    (hpt : ∀ ω, H ω ^ 2 ≤ H' ω)
    (hY : ∫ ω, H' ω ∂μ ≤ P) (hc : ∫ ω, c ω ^ 4 ∂μ ≤ r^4 * P) :
    Integrable (fun ω => H ω * c ω ^ 2) μ ∧ |∫ ω, H ω * c ω ^ 2 ∂μ| ≤ P * r^2 := by
  have hint1 : Integrable (fun ω => H ω * c ω ^ 2) μ := (hH.fun_mul hc2).integrable le_top
  have hI' : Integrable H' μ := hH'.integrable le_top
  have hI4 : Integrable (fun ω => c ω ^ 4) μ := hc4.integrable le_top
  have hg : Integrable (fun ω => (r^4 * H' ω + c ω ^ 4) / (2*r^2)) μ :=
    ((hI'.const_mul (r^4)).add hI4).div_const (2*r^2)
  have hpw : ∀ ω, |H ω * c ω ^ 2| ≤ (r^4 * H' ω + c ω ^ 4) / (2*r^2) := by
    intro ω
    have hHa : |H ω| ^ 2 ≤ H' ω := by rw [sq_abs]; exact hpt ω
    rw [abs_mul, abs_of_nonneg (sq_nonneg (c ω))]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r^2 * |H ω| - c ω ^ 2),
      mul_le_mul_of_nonneg_left hHa (by positivity : (0:ℝ) ≤ r^4)]
  have hbound : |∫ ω, H ω * c ω ^ 2 ∂μ| ≤
      ∫ ω, (r^4 * H' ω + c ω ^ 4) / (2*r^2) ∂μ :=
    (abs_integral_le_integral_abs).trans (integral_mono hint1.abs hg hpw)
  have hval : ∫ ω, (r^4 * H' ω + c ω ^ 4) / (2*r^2) ∂μ =
      (r^4 * ∫ ω, H' ω ∂μ + ∫ ω, c ω ^ 4 ∂μ) / (2*r^2) := by
    rw [integral_div, integral_add (hI'.const_mul _) hI4, integral_const_mul]
  refine ⟨hint1, hbound.trans (le_of_eq hval) |>.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : r^4 * ∫ ω, H' ω ∂μ ≤ r^4 * P := mul_le_mul_of_nonneg_left hY (by positivity)
  nlinarith [h1, hc]

private theorem core {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) {C0 C1 : ℕ}
    (hSR : SKSharp.SpineReadoutStatement) (hM : X.Moments C0) (hG : X.Geo C1)
    (hC : X.Charts) (s : SKSharp.History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) :
    Integrable (X.prefixPay s e x) (SKSharp.Path.law X.D) ∧
      |X.prefixSq s e x| ≤ SKSharp.Sides.price (SKSharp.Low.depth s) (C0 + 4*C1 + 120) * X.r^2 := by
  have hd : SKSharp.Low.depth s ≤ X.d := (Nat.sub_le _ _).trans hs
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hdom : X.times s e x ∈ SKSharp.jointDomain X.D s.length (· ≤ ·) :=
    jointDomain_le_of_lt (hC.strict s hd e x hx)
  have h2N : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hS := hSR X.D X.ht h2N X.hc X.mass s.length (X.times s e x) hdom
    (fun w => (X.test s x w)^2)
    (fun z z' hz => by
      show (X.test s x z)^2 = (X.test s x z')^2
      rw [hC.ignore s x z z' hz])
  have hYbound : SKSharp.jointExpect X.D X.ht.1 (SKSharp.jointTree (X.times s e x))
      (fun w => (X.test s x w)^2) ≤ SKSharp.Sides.price (SKSharp.Low.depth s) C0 := by
    have h := hM.high s hd e x hx 2 (by norm_num) (by norm_num)
    simpa only [sq_abs] using h
  have hYle : ∫ ω, SKSharp.jointSideAverage X.D (X.times s e x) (fun w => (X.test s x w)^2) ω
      ∂(SKSharp.Path.law X.D) ≤
      SKSharp.Sides.price (SKSharp.Low.depth s) (C0 + 4*C1 + 120) := by
    rw [← hS.2.1]
    exact hYbound.trans (budget_le _ _ _).1

  have hstage := (hC.stages s hd).2 e
  have hFits : SKSharp.Sides.Fits X.r (SKSharp.Low.depth s) P.η :=
    ⟨hG.fits.1, fun i hi => hG.fits.2 i (hi.trans hd)⟩
  have hW : X.r ≤ X.width s := (hstage.admissible hr hFits).1
  have hWpos : 0 < X.width s := lt_of_lt_of_le hr hW
  have hWtop : X.width s ≤ X.r * SKSharp.Sides.price (SKSharp.Low.depth s) 16 :=
    hstage.top hr
  have hR : SKSharp.Path.replicaMoment X.D (X.mark s e x) (X.width s) 4 ≤
      ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4 :=
    hG.localMoment (SKSharp.Low.depth s) hd (X.offset s e) (X.width s) hstage x hx 4 (by norm_num)
  have h4 := fourth_le X.D X.ht.1 (X.mark s e x) hr hWpos
  have hK : (0:ℝ) ≤ ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4 := by positivity
  have hc4bd : ∫ ω : SKSharp.Path.Point X.D, (centeredSelf X.D (X.mark s e x) ω)^4
      ∂SKSharp.Path.law X.D ≤
      X.r^4 * SKSharp.Sides.price (SKSharp.Low.depth s) (C0 + 4*C1 + 120) := by
    have hW4 : (X.width s)^4 * SKSharp.Path.replicaMoment X.D (X.mark s e x) (X.width s) 4 ≤
        (X.width s)^4 * ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4 :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    have hWp : (X.width s)^4 ≤ (X.r * SKSharp.Sides.price (SKSharp.Low.depth s) 16)^4 :=
      pow_le_pow_left₀ hWpos.le hWtop 4
    calc _ ≤ (X.width s)^4 * SKSharp.Path.replicaMoment X.D (X.mark s e x) (X.width s) 4 := h4
      _ ≤ (X.width s)^4 * ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4 := hW4
      _ ≤ (X.r * SKSharp.Sides.price (SKSharp.Low.depth s) 16)^4 *
            ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4 := mul_le_mul_of_nonneg_right hWp hK
      _ = X.r^4 * (SKSharp.Sides.price (SKSharp.Low.depth s) 16 ^ 4 *
            ((2:ℝ)^C1 * ((4:ℕ):ℝ)^7)^4) := by ring
      _ ≤ X.r^4 * SKSharp.Sides.price (SKSharp.Low.depth s) (C0 + 4*C1 + 120) :=
            mul_le_mul_of_nonneg_left (budget_le _ _ _).2 (by positivity)
  have hJ := sideAverage_memLp_top X.D (X.times s e x) (X.test s x)
  have hJ' := sideAverage_memLp_top X.D (X.times s e x) (fun w => (X.test s x w)^2)
  have hcL := SKSharp.Thermal.centeredSelf_memLp X.D (X.mark s e x) ⊤
  have hc2 : MemLp (fun ω : SKSharp.Path.Point X.D => centeredSelf X.D (X.mark s e x) ω ^ 2) ⊤
      (SKSharp.Path.law X.D) := by
    have e2 : (fun ω : SKSharp.Path.Point X.D => centeredSelf X.D (X.mark s e x) ω ^ 2) =
        fun ω => centeredSelf X.D (X.mark s e x) ω * centeredSelf X.D (X.mark s e x) ω :=
      funext fun ω => sq _
    rw [e2]
    exact hcL.fun_mul hcL
  have hc4 : MemLp (fun ω : SKSharp.Path.Point X.D => centeredSelf X.D (X.mark s e x) ω ^ 4) ⊤
      (SKSharp.Path.law X.D) := by
    have e4 : (fun ω : SKSharp.Path.Point X.D => centeredSelf X.D (X.mark s e x) ω ^ 4) =
        fun ω => (centeredSelf X.D (X.mark s e x) ω ^ 2) * (centeredSelf X.D (X.mark s e x) ω ^ 2) :=
      funext fun ω => by ring
    rw [e4]
    exact hc2.fun_mul hc2
  exact abstract_bound (SKSharp.Path.law X.D)
    (fun ω => SKSharp.jointSideAverage X.D (X.times s e x) (X.test s x) ω)
    (fun ω => SKSharp.jointSideAverage X.D (X.times s e x) (fun w => (X.test s x w)^2) ω)
    (fun ω => centeredSelf X.D (X.mark s e x) ω) hr hJ hJ' hc2 hc4
    (fun ω => side_sq_le X.D (X.times s e x) (X.test s x) ω) hYle hc4bd

public theorem CurrentPrefix : SKSharp.Low.CurrentPrefixStatement := by
  unfold SKSharp.Low.CurrentPrefixStatement
  intro h
  unfold SKSharp.Low.Uniform
  intro P
  obtain ⟨C0, hM⟩ := h.moments P
  obtain ⟨C1, hG⟩ := h.geo P
  refine ⟨C0 + 4*C1 + 120, ?_⟩
  refine along_mono_aux (along_and_aux (along_and_aux hM hG) (h.charts P)) ?_
  rintro X ⟨⟨hMX, hGX⟩, hCX⟩ s hs e x hx
  exact core X h.shared.expand.2.2.1 hMX hGX hCX s hs e x hx

end SKSharp.Lower.Proofs
