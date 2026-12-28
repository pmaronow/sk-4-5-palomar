module
public import SX.Short.Statements.TwigShift
public import LowerConditionalSquare
public import EnergyCovariance
public import EnergyActiveArm
public import ShortThermalMatrixOrder
public import EnergyRootConditional
public import EnergyThermalWeight
public import PathSpine
public import SidesFrame

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 1000000

private instance lawProb (D : Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold SKSharp.Path.law
  infer_instance

private theorem sg_meas (D : Trial) (i : Fin D.N) :
    Measurable (fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 i)) :=
  (measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))).comp
    (measurable_snd.comp (SKSharp.Path.measurable_sample D))

private theorem spin_coord (D : Trial) (ω : SKSharp.Path.Point D) (i : Fin D.N) :
    SKSharp.Path.spin D ω i = (Real.sqrt (D.N:ℝ))⁻¹ * Paper.spinSign (ω.2 i) := by
  simp [SKSharp.Path.spin, SKUpper.sweepSpin, PiLp.smul_apply]

private theorem x_coord (D : Trial) (q : Level) (ω : SKSharp.Path.Point D) (i : Fin D.N) :
    SKSharp.Path.x D q ω i = (Real.sqrt (D.N:ℝ))⁻¹ * spinMean D q ω.1 i := by
  simp [SKSharp.Path.x, SKUpper.sweepMean, PiLp.smul_apply]

private theorem x_abs (D : Trial) (q : Level) (ω : SKSharp.Path.Point D) (i : Fin D.N) :
    |SKSharp.Path.x D q ω i| ≤ 1 := by
  have h : ‖SKSharp.Path.x D q ω i‖ ≤ 1 :=
    (PiLp.norm_apply_le _ _).trans (SKSharp.Path.meanNorm D q ω)
  rwa [Real.norm_eq_abs] at h

private theorem spin_abs (D : Trial) (ω : SKSharp.Path.Point D) (i : Fin D.N) :
    |SKSharp.Path.spin D ω i| ≤ 1 := by
  have h : ‖SKSharp.Path.spin D ω i‖ ≤ 1 :=
    (PiLp.norm_apply_le _ _).trans (SKSharp.Path.spinNorm D ω).le
  rwa [Real.norm_eq_abs] at h

private theorem mean_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    Measurable[SKSharp.Path.past D q] (fun ω : SKSharp.Path.Point D => spinMean D q ω.1 i) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D q
  have hx : Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Path.x D q ω i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ q)
  have hs : Real.sqrt (D.N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have e : (fun ω : SKSharp.Path.Point D => spinMean D q ω.1 i) =
      fun ω => Real.sqrt (D.N:ℝ) * SKSharp.Path.x D q ω i := by
    funext ω
    rw [x_coord, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [e]
  exact hx.const_mul _

private theorem first_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 i) |
        SKSharp.Path.past D q] ω = spinMean D q ω.1 i :=
  ((native.spin.1 D hN hρ).2 q i i).2.2.1

private theorem second_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i j : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        Paper.spinSign (ω.2 i) * Paper.spinSign (ω.2 j) | SKSharp.Path.past D q] ω =
        spinCovariance D q ω.1 i j + spinMean D q ω.1 i * spinMean D q ω.1 j :=
  (native.spin.1 D hN hρ).2 q i j |>.2.2.2

private theorem integrable_bdd {D : Trial} {f : SKSharp.Path.Point D → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ ω, |f ω| ≤ c) :
    Integrable f (SKSharp.Path.law D) :=
  Integrable.of_bound hf.aestronglyMeasurable c (.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hc ω)

private theorem spin_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D => SKSharp.Path.spin D ω i |
        SKSharp.Path.past D q] ω = SKSharp.Path.x D q ω i := by
  have e : (fun ω : SKSharp.Path.Point D => SKSharp.Path.spin D ω i) =
      ((Real.sqrt (D.N:ℝ))⁻¹ • fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 i)) := by
    funext ω
    rw [spin_coord]
    rfl
  have hc := condExp_smul (μ := SKSharp.Path.law D) ((Real.sqrt (D.N:ℝ))⁻¹)
    (fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 i)) (SKSharp.Path.past D q)
  filter_upwards [hc, first_cond D hN hρ q i] with ω hc1 h
  rw [e, hc1, Pi.smul_apply, smul_eq_mul, h, x_coord]

private theorem sqrtN_ge_one (D : Trial) (hN : 2 ≤ D.N) : (1:ℝ) ≤ Real.sqrt (D.N:ℝ) := by
  rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ D.N))

private theorem mean_eq (D : Trial) (hN : 2 ≤ D.N) (q : Level) (ω : SKSharp.Path.Point D)
    (i : Fin D.N) :
    spinMean D q ω.1 i = Real.sqrt (D.N:ℝ) * SKSharp.Path.x D q ω i := by
  have hs : Real.sqrt (D.N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  rw [x_coord, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private theorem mean_abs (D : Trial) (hN : 2 ≤ D.N) (q : Level) (ω : SKSharp.Path.Point D)
    (i : Fin D.N) : |spinMean D q ω.1 i| ≤ Real.sqrt (D.N:ℝ) := by
  rw [mean_eq D hN q ω i, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (x_abs D q ω i)

private theorem mean_meas (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    Measurable (fun ω : SKSharp.Path.Point D => spinMean D q ω.1 i) :=
  (mean_past D hN hρ q i).mono (SKSharp.Path.pastLe hN hρ q) le_rfl

private theorem spin_meas (D : Trial) (i : Fin D.N) :
    Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Path.spin D ω i) := by
  simp only [spin_coord]
  exact measurable_const.mul (sg_meas D i)

private theorem x_meas (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Path.x D q ω i) :=
  ((EuclideanSpace.proj i).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ q)).mono
    (SKSharp.Path.pastLe hN hρ q) le_rfl

private theorem x_meas_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q r : Level} (hqr : q ≤ r)
    (i : Fin D.N) :
    Measurable[SKSharp.Path.past D r] (fun ω : SKSharp.Path.Point D => SKSharp.Path.x D q ω i) :=
  ((EuclideanSpace.proj i).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ q)).mono
    (SKSharp.Path.pastMono D hqr) le_rfl

private theorem abs_mul_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) (hA : 0 ≤ A) :
    |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hA

private theorem cov_entry_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (i j : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D), |SKSharp.Energy.covarianceMatrix D q ω i j| ≤ 1 := by
  filter_upwards [SKSharp.Energy.V_ae_le_one D hN hρ q] with ω hω
  rw [SKSharp.Energy.V_eq_sum] at hω
  have h1 : (SKSharp.Energy.covarianceMatrix D q ω i j)^2 ≤
      ∑ a : Fin D.N, ∑ b : Fin D.N, (SKSharp.Energy.covarianceMatrix D q ω a b)^2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin D.N,
      (SKSharp.Energy.covarianceMatrix D q ω a b)^2) (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun b => (SKSharp.Energy.covarianceMatrix D q ω i b)^2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  exact (sq_le_one_iff_abs_le_one _).mp (h1.trans hω)

private theorem covForm_eq (D : Trial) (q : Level) (v : Field D.N) (ω : SKSharp.Path.Point D) :
    SKSharp.Path.covarianceForm D q v ω =
      ∑ i : Fin D.N, ∑ j : Fin D.N, SKSharp.Energy.covarianceMatrix D q ω i j * (v i * v j) := by
  unfold SKSharp.Path.covarianceForm
  simp only [SKSharp.Energy.covarianceMatrix, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem second_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) (i j : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.spin D ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω =
        SKSharp.Energy.covarianceMatrix D p ω i j := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt (D.N:ℝ))⁻¹ := ⟨_, rfl⟩
  have hsub : (fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.spin D ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j)) =
      (fun ω => (r*r) * (Paper.spinSign (ω.2 i) * Paper.spinSign (ω.2 j))) -
        (fun ω => (r*r*spinMean D p ω.1 j) * Paper.spinSign (ω.2 i)) -
        (fun ω => (r*r*spinMean D p ω.1 i) * Paper.spinSign (ω.2 j)) +
        (fun ω => (r*r) * (spinMean D p ω.1 i * spinMean D p ω.1 j)) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, spin_coord, x_coord, ← hr]
    ring
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact inv_le_one_of_one_le₀ (sqrtN_ge_one D hN)
  have hrr : ∀ _ω : SKSharp.Path.Point D, |r*r| ≤ 1 := fun _ => by
    rw [abs_of_nonneg (mul_nonneg hr0 hr0)]
    nlinarith
  have hsg : ∀ k : Fin D.N, ∀ ω : SKSharp.Path.Point D, |Paper.spinSign (ω.2 k)| ≤ 1 :=
    fun k ω => (Paper.abs_spinSign _).le
  have hsN : 0 ≤ Real.sqrt (D.N:ℝ) := Real.sqrt_nonneg _
  have hrm : ∀ k : Fin D.N, ∀ ω : SKSharp.Path.Point D,
      |r*r*spinMean D p ω.1 k| ≤ Real.sqrt (D.N:ℝ) := fun k ω =>
    (abs_mul_le (hrr ω) (mean_abs D hN p ω k) zero_le_one).trans_eq (one_mul _)
  have hmm : ∀ k l : Fin D.N, ∀ ω : SKSharp.Path.Point D,
      |r*r*(spinMean D p ω.1 k * spinMean D p ω.1 l)| ≤
        1 * (Real.sqrt (D.N:ℝ) * Real.sqrt (D.N:ℝ)) := fun k l ω =>
    abs_mul_le (hrr ω) (abs_mul_le (mean_abs D hN p ω k) (mean_abs D hN p ω l) hsN) zero_le_one
  have hmP : ∀ k : Fin D.N, Measurable[SKSharp.Path.past D p]
      (fun ω : SKSharp.Path.Point D => r*r*spinMean D p ω.1 k) :=
    fun k => (mean_past D hN hρ p k).const_mul _
  have hmeas : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D => spinMean D p ω.1 k) :=
    fun k => mean_meas D hN hρ p k
  have hsgs : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 k)) :=
    fun k => sg_meas D k

  have hI1 : Integrable (fun ω : SKSharp.Path.Point D =>
      (r*r) * (Paper.spinSign (ω.2 i) * Paper.spinSign (ω.2 j))) (SKSharp.Path.law D) := by
    refine integrable_bdd (c := 1 * (1 * 1)) ?_ ?_
    · exact measurable_const.mul ((hsgs i).mul (hsgs j))
    · intro ω
      exact (abs_mul_le (hrr ω) (abs_mul_le (hsg i ω) (hsg j ω) zero_le_one) zero_le_one)
  have hI2 : Integrable (fun ω : SKSharp.Path.Point D =>
      (r*r*spinMean D p ω.1 j) * Paper.spinSign (ω.2 i)) (SKSharp.Path.law D) := by
    refine integrable_bdd (c := Real.sqrt (D.N:ℝ) * 1) ?_ ?_
    · exact ((measurable_const.mul (hmeas j))).mul (hsgs i)
    · intro ω
      exact abs_mul_le (hrm j ω) (hsg i ω) hsN
  have hI3 : Integrable (fun ω : SKSharp.Path.Point D =>
      (r*r*spinMean D p ω.1 i) * Paper.spinSign (ω.2 j)) (SKSharp.Path.law D) := by
    refine integrable_bdd (c := Real.sqrt (D.N:ℝ) * 1) ?_ ?_
    · exact ((measurable_const.mul (hmeas i))).mul (hsgs j)
    · intro ω
      exact abs_mul_le (hrm i ω) (hsg j ω) hsN
  have hI4 : Integrable (fun ω : SKSharp.Path.Point D =>
      (r*r) * (spinMean D p ω.1 i * spinMean D p ω.1 j)) (SKSharp.Path.law D) := by
    refine integrable_bdd (c := 1 * (Real.sqrt (D.N:ℝ) * Real.sqrt (D.N:ℝ))) ?_ ?_
    · exact measurable_const.mul ((hmeas i).mul (hmeas j))
    · intro ω
      exact hmm i j ω
  have hI12 := hI1.sub hI2
  have s1 := condExp_sub hI1 hI2 (SKSharp.Path.past D p)
  have s2 := condExp_sub hI12 hI3 (SKSharp.Path.past D p)
  have s3 := condExp_add (hI12.sub hI3) hI4 (SKSharp.Path.past D p)
  have hIs : ∀ k : Fin D.N, Integrable (fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 k))
      (SKSharp.Path.law D) := fun k => integrable_bdd (c := 1) (hsgs k) (hsg k)
  have c1 : ∀ᵐ ω ∂(SKSharp.Path.law D), (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      (r*r) * (Paper.spinSign (ω.2 i) * Paper.spinSign (ω.2 j)) | SKSharp.Path.past D p] ω =
      (r*r) * (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        Paper.spinSign (ω.2 i) * Paper.spinSign (ω.2 j) | SKSharp.Path.past D p] ω := by
    filter_upwards [condExp_smul (μ := SKSharp.Path.law D) (r*r)
      (fun ω : SKSharp.Path.Point D => Paper.spinSign (ω.2 i) * Paper.spinSign (ω.2 j))
      (SKSharp.Path.past D p)] with ω hω
    exact hω
  have c2 : ∀ᵐ ω ∂(SKSharp.Path.law D), (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      (r*r*spinMean D p ω.1 j) * Paper.spinSign (ω.2 i) | SKSharp.Path.past D p] ω =
      (r*r*spinMean D p ω.1 j) * (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        Paper.spinSign (ω.2 i) | SKSharp.Path.past D p] ω :=
    (condExp_mul_of_stronglyMeasurable_left (μ := SKSharp.Path.law D)
      (m := SKSharp.Path.past D p) (hmP j).stronglyMeasurable hI2 (hIs i))
  have c3 : ∀ᵐ ω ∂(SKSharp.Path.law D), (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      (r*r*spinMean D p ω.1 i) * Paper.spinSign (ω.2 j) | SKSharp.Path.past D p] ω =
      (r*r*spinMean D p ω.1 i) * (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        Paper.spinSign (ω.2 j) | SKSharp.Path.past D p] ω :=
    (condExp_mul_of_stronglyMeasurable_left (μ := SKSharp.Path.law D)
      (m := SKSharp.Path.past D p) (hmP i).stronglyMeasurable hI3 (hIs j))
  have c4 : ∀ᵐ ω ∂(SKSharp.Path.law D), (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      (r*r) * (spinMean D p ω.1 i * spinMean D p ω.1 j) | SKSharp.Path.past D p] ω =
      (r*r) * (spinMean D p ω.1 i * spinMean D p ω.1 j) :=
    Filter.Eventually.of_forall fun ω => congrFun (condExp_of_stronglyMeasurable
      (SKSharp.Path.pastLe hN hρ p)
      (((mean_past D hN hρ p i).mul (mean_past D hN hρ p j)).const_mul (r*r)).stronglyMeasurable
      hI4) ω
  have hrr' : r * r = (D.N:ℝ)⁻¹ := by
    rw [hr, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [hsub]
  filter_upwards [s1, s2, s3, c1, c2, c3, c4, second_cond D hN hρ p i j,
    first_cond D hN hρ p i, first_cond D hN hρ p j] with ω e1 e2 e3 f1 f2 f3 f4 g1 g2 g3
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  simp only [SKSharp.Energy.covarianceMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [e3, e2, e1, f1, f2, f3, f4, g1, g2, g3, hrr']
  ring

private theorem resid_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p p' : Level}
    (hpp : p ≤ p') (j : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j | SKSharp.Path.past D p'] ω =
        SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j := by
  have hxp : Measurable[SKSharp.Path.past D p']
      (fun ω : SKSharp.Path.Point D => SKSharp.Path.x D p ω j) := x_meas_past D hN hρ hpp j
  have hint_x : Integrable (fun ω : SKSharp.Path.Point D => SKSharp.Path.x D p ω j)
      (SKSharp.Path.law D) := integrable_bdd (x_meas D hN hρ p j) (fun ω => x_abs D p ω j)
  have hint_s : Integrable (fun ω : SKSharp.Path.Point D => SKSharp.Path.spin D ω j)
      (SKSharp.Path.law D) := integrable_bdd (spin_meas D j) (fun ω => spin_abs D ω j)
  have hsplit : (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j | SKSharp.Path.past D p'] =ᵐ[SKSharp.Path.law D]
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D => SKSharp.Path.spin D ω j |
        SKSharp.Path.past D p'] -
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D => SKSharp.Path.x D p ω j |
        SKSharp.Path.past D p'] :=
    condExp_sub hint_s hint_x (SKSharp.Path.past D p')
  have hxc : (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D => SKSharp.Path.x D p ω j |
      SKSharp.Path.past D p'] = fun ω => SKSharp.Path.x D p ω j :=
    condExp_of_stronglyMeasurable (SKSharp.Path.pastLe hN hρ p') hxp.stronglyMeasurable hint_x
  filter_upwards [hsplit, spin_cond D hN hρ p' j, Filter.Eventually.of_forall (congrFun hxc)]
    with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

private theorem dl_abs (D : Trial) (p p' : Level) (k : Fin D.N) (ω : SKSharp.Path.Point D) :
    |SKSharp.Path.x D p' ω k - SKSharp.Path.x D p ω k| ≤ 2 := by
  have h1 := x_abs D p' ω k
  have h2 := x_abs D p ω k
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem cross_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p p' : Level}
    (hpp : p ≤ p') (i j : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω =
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω := by
  have hdI : Measurable[SKSharp.Path.past D p']
      (fun ω : SKSharp.Path.Point D => SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) :=
    (x_meas_past D hN hρ le_rfl i).sub (x_meas_past D hN hρ hpp i)
  have hdI_m : Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) :=
    hdI.mono (SKSharp.Path.pastLe hN hρ p') le_rfl
  have hdI_b : ∀ ω : SKSharp.Path.Point D,
      |SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i| ≤ 2 := fun ω => dl_abs D p p' i ω
  have hR_m : Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j) :=
    (spin_meas D j).sub (x_meas D hN hρ p j)
  have hR_b : ∀ ω : SKSharp.Path.Point D,
      |SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j| ≤ 2 := fun ω => by
    have h1 := spin_abs D ω j
    have h2 := x_abs D p ω j
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hRint : Integrable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j) (SKSharp.Path.law D) :=
    integrable_bdd hR_m hR_b
  have hprod : Integrable (fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j)) (SKSharp.Path.law D) :=
    integrable_bdd (c := 2 * 2) (hdI_m.mul hR_m) (fun ω => abs_mul_le (hdI_b ω) (hR_b ω) (by norm_num))
  have hA : (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p'] =ᵐ[SKSharp.Path.law D]
      fun ω => (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j | SKSharp.Path.past D p'] ω :=
    condExp_mul_of_stronglyMeasurable_left (μ := SKSharp.Path.law D)
      (m := SKSharp.Path.past D p') hdI.stronglyMeasurable hprod hRint
  have hA' : (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p'] =ᵐ[SKSharp.Path.law D]
      fun ω => (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) := by
    filter_upwards [hA, resid_cond D hN hρ hpp j] with ω h1 h2
    rw [h1, h2]
  have T := condExp_condExp_of_le (μ := SKSharp.Path.law D)
    (f := fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j))
    (SKSharp.Path.pastMono D hpp) (SKSharp.Path.pastLe hN hρ p')
  have C := condExp_congr_ae (μ := SKSharp.Path.law D) (m := SKSharp.Path.past D p) hA'
  filter_upwards [T, C] with ω h1 h2
  exact h1.symm.trans h2

private theorem q_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p p' : Level}
    (hpp : p ≤ p') (i j : Fin D.N) :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i) *
          (SKSharp.Path.spin D ω j - SKSharp.Path.x D p' ω j) | SKSharp.Path.past D p] ω =
      SKSharp.Energy.covarianceMatrix D p ω i j -
        (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) *
            (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) | SKSharp.Path.past D p] ω := by
  have hfun : (fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i) *
          (SKSharp.Path.spin D ω j - SKSharp.Path.x D p' ω j)) =
      ((fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.spin D ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j)) -
        (fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) *
            (SKSharp.Path.spin D ω i - SKSharp.Path.x D p ω i))) -
        (fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j)) +
        (fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hR_m : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.spin D ω k - SKSharp.Path.x D p ω k) :=
    fun k => (spin_meas D k).sub (x_meas D hN hρ p k)
  have hR_b : ∀ k : Fin D.N, ∀ ω : SKSharp.Path.Point D,
      |SKSharp.Path.spin D ω k - SKSharp.Path.x D p ω k| ≤ 2 := fun k ω => by
    have h1 := spin_abs D ω k
    have h2 := x_abs D p ω k
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hΔ_m : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.x D p' ω k - SKSharp.Path.x D p ω k) :=
    fun k => (x_meas D hN hρ p' k).sub (x_meas D hN hρ p k)
  have hI_RR : Integrable (fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.spin D ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p ω j)) (SKSharp.Path.law D) :=
    integrable_bdd (c := 2 * 2) ((hR_m i).mul (hR_m j))
      (fun ω => abs_mul_le (hR_b i ω) (hR_b j ω) (by norm_num))
  have hI_dR : ∀ k l : Fin D.N, Integrable (fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω k - SKSharp.Path.x D p ω k) *
        (SKSharp.Path.spin D ω l - SKSharp.Path.x D p ω l)) (SKSharp.Path.law D) := fun k l =>
    integrable_bdd (c := 2 * 2) ((hΔ_m k).mul (hR_m l))
      (fun ω => abs_mul_le (dl_abs D p p' k ω) (hR_b l ω) (by norm_num))
  have hI_dd : ∀ k l : Fin D.N, Integrable (fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω k - SKSharp.Path.x D p ω k) *
        (SKSharp.Path.x D p' ω l - SKSharp.Path.x D p ω l)) (SKSharp.Path.law D) := fun k l =>
    integrable_bdd (c := 2 * 2) ((hΔ_m k).mul (hΔ_m l))
      (fun ω => abs_mul_le (dl_abs D p p' k ω) (dl_abs D p p' l ω) (by norm_num))
  rw [hfun]
  have s1 := condExp_sub hI_RR (hI_dR j i) (SKSharp.Path.past D p)
  have s2 := condExp_sub (hI_RR.sub (hI_dR j i)) (hI_dR i j) (SKSharp.Path.past D p)
  have s3 := condExp_add ((hI_RR.sub (hI_dR j i)).sub (hI_dR i j)) (hI_dd i j)
    (SKSharp.Path.past D p)
  filter_upwards [s1, s2, s3, second_moment D hN hρ p i j, cross_cond D hN hρ hpp j i,
    cross_cond D hN hρ hpp i j] with ω e1 e2 e3 f1 g1 g2
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
  rw [e3, e2, e1, f1, g1, g2]
  ring

private theorem psd_cond (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p p' : Level}
    (hpp : p ≤ p') :
    ∀ᵐ ω ∂(SKSharp.Path.law D),
      (Matrix.of fun i j : Fin D.N => SKSharp.Energy.covarianceMatrix D p ω i j -
        (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) *
            (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) | SKSharp.Path.past D p] ω).PosSemidef := by
  have hR : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.spin D ω k - SKSharp.Path.x D p' ω k) :=
    fun k => (spin_meas D k).sub (x_meas D hN hρ p' k)
  have hRb : ∀ k : Fin D.N, ∀ ω : SKSharp.Path.Point D,
      |SKSharp.Path.spin D ω k - SKSharp.Path.x D p' ω k| ≤ 2 := fun k ω => by
    have h1 := spin_abs D ω k
    have h2 := x_abs D p' ω k
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hi : ∀ i j : Fin D.N, Integrable (fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p' ω j)) (SKSharp.Path.law D) :=
    fun i j => integrable_bdd (c := 2 * 2) ((hR i).mul (hR j))
      (fun ω => abs_mul_le (hRb i ω) (hRb j ω) (by norm_num))
  have hA : ∀ ω : SKSharp.Path.Point D, (Matrix.of fun i j : Fin D.N =>
      (SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p' ω j)).PosSemidef := fun ω =>
    SKSharp.Thermal.outerProduct_posSemidef (fun i => SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i)
  have hc := SKSharp.Thermal.conditionalMatrix_posSemidef (P := SKSharp.Path.law D)
    (m := SKSharp.Path.past D p)
    (A := fun ω : SKSharp.Path.Point D => Matrix.of fun i j : Fin D.N =>
      (SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i) *
        (SKSharp.Path.spin D ω j - SKSharp.Path.x D p' ω j))
    hi (Filter.Eventually.of_forall hA)
  filter_upwards [hc, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    q_cond D hN hρ hpp i j] with ω h1 h2
  have e : (Matrix.of fun i j : Fin D.N => SKSharp.Energy.covarianceMatrix D p ω i j -
        (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) *
            (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) | SKSharp.Path.past D p] ω) =
      Matrix.of fun i j : Fin D.N => (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
        (SKSharp.Path.spin D ω i - SKSharp.Path.x D p' ω i) *
          (SKSharp.Path.spin D ω j - SKSharp.Path.x D p' ω j) | SKSharp.Path.past D p] ω := by
    ext i j
    simp only [Matrix.of_apply]
    exact (h2 i j).symm
  rw [e]
  exact h1

private theorem trace_ae (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p p' : Level}
    (hpp : p ≤ p') :
    ∀ᵐ ω ∂(SKSharp.Path.law D), 0 ≤ ∑ i : Fin D.N, ∑ j : Fin D.N,
      SKSharp.Energy.covarianceMatrix D o ω i j *
        (SKSharp.Energy.covarianceMatrix D p ω j i -
          (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
            (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
              (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω) := by
  filter_upwards [SKSharp.Energy.covarianceMatrix_ae_posSemidef D hN hρ,
    psd_cond D hN hρ (p := p) (p' := p') hpp] with ω hO hB
  have h := QuantitativePaper.matrix_trace_mul_nonneg _ _ (hO o) hB
  have e : Matrix.trace (SKSharp.Energy.covarianceMatrix D o ω * Matrix.of fun i j : Fin D.N =>
        SKSharp.Energy.covarianceMatrix D p ω i j -
          (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) *
              (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) | SKSharp.Path.past D p] ω) =
      ∑ i : Fin D.N, ∑ j : Fin D.N,
        SKSharp.Energy.covarianceMatrix D o ω i j *
          (SKSharp.Energy.covarianceMatrix D p ω j i -
            (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
              (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
                (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [← e]
  exact h

private theorem spinCov_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) (i j : Fin D.N) :
    Measurable[SKSharp.Path.past D u]
      (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have hR : StronglyMeasurable[SKSharp.Path.past D u] (SKSharp.Path.read D u
      (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j))) :=
    SKSharp.Path.read_known hN hρ (le_refl u) (fun σ => by
      dsimp only
      exact measurable_const)
  have hs : Real.sqrt (D.N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hmean : ∀ (ω : SKSharp.Path.Point D) (k : Fin D.N),
      spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * (SKSharp.Path.x D u ω) k := by
    intro ω k
    change spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * ((Real.sqrt (D.N:ℝ))⁻¹ * spinMean D u ω.1 k)
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hsq : Real.sqrt (D.N:ℝ) * Real.sqrt (D.N:ℝ) = (D.N:ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have key : (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) = fun ω =>
      SKSharp.Path.read D u (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)) ω
        - (D.N:ℝ) * ((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j) := by
    funext ω
    have h := SKSharp.Energy.drawSpin_second D u ω i j
    unfold SKSharp.Path.read
    dsimp only
    rw [h, hmean ω i, hmean ω j]
    linear_combination (-((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j)) * hsq
  have hxi : ∀ k : Fin D.N,
      Measurable (fun ω : SKSharp.Path.Point D => (SKSharp.Path.x D u ω) k) := fun k =>
    (EuclideanSpace.proj k).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ u)
  rw [key]
  exact hR.measurable.sub (measurable_const.mul ((hxi i).mul (hxi j)))

private theorem covMat_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) (i j : Fin D.N) :
    Measurable[SKSharp.Path.past D u]
      (fun ω : SKSharp.Path.Point D => SKSharp.Energy.covarianceMatrix D u ω i j) := by
  have e : (fun ω : SKSharp.Path.Point D => SKSharp.Energy.covarianceMatrix D u ω i j) =
      fun ω => (D.N:ℝ)⁻¹ * spinCovariance D u ω.1 i j := by
    funext ω
    simp [SKSharp.Energy.covarianceMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact (spinCov_past hN hρ u i j).const_mul _

private theorem cross_le (D : Trial) (M N : Matrix (Fin D.N) (Fin D.N) ℝ) :
    2 * ∑ i, ∑ j, M i j * N j i ≤ (∑ i, ∑ j, (M i j)^2) + ∑ i, ∑ j, (N i j)^2 := by
  have h1 : ∑ i, ∑ j, 2 * (M i j * N j i) ≤ ∑ i, ∑ j, ((M i j)^2 + (N j i)^2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (M i j - N j i)]
  have h2 : ∑ i, ∑ j, ((M i j)^2 + (N j i)^2) =
      (∑ i, ∑ j, (M i j)^2) + ∑ i, ∑ j, (N i j)^2 := by
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have h3 : 2 * ∑ i, ∑ j, M i j * N j i = ∑ i, ∑ j, 2 * (M i j * N j i) := by
    simp only [Finset.mul_sum]
  rw [h3]
  rw [h2] at h1
  exact h1

private theorem integrable_bdd_ae {D : Trial} {f : SKSharp.Path.Point D → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : ∀ᵐ ω ∂(SKSharp.Path.law D), |f ω| ≤ c) :
    Integrable f (SKSharp.Path.law D) :=
  Integrable.of_bound hf.aestronglyMeasurable c (hc.mono fun ω h => by
    rw [Real.norm_eq_abs]; exact h)

private theorem V_meas (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D q ω) := by
  have e : (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D q ω) =
      fun ω => ∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Energy.covarianceMatrix D q ω i j)^2 :=
    funext fun ω => SKSharp.Energy.V_eq_sum D q ω
  rw [e]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((covMat_past hN hρ q i j).mono (SKSharp.Path.pastLe hN hρ q) le_rfl).pow_const 2

private theorem condExp_pull' {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {F T : Ω → ℝ}
    (hT : StronglyMeasurable[m] T) (hTi : MemLp T ⊤ μ) (hF : MemLp F ⊤ μ) :
    ∫ ω, (μ[F|m]) ω * T ω ∂μ = ∫ ω, F ω * T ω ∂μ := by
  have hFi : Integrable F μ := hF.integrable le_top
  have hTF : Integrable (T * F) μ := (hTi.fun_mul hF).integrable le_top
  have h1 := condExp_mul_of_stronglyMeasurable_left hT hTF hFi
  calc ∫ ω, (μ[F|m]) ω * T ω ∂μ = ∫ ω, (μ[T * F|m]) ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [h1] with ω hω
        simp only [Pi.mul_apply] at hω
        rw [hω]
        ring
    _ = ∫ ω, (T * F) ω ∂μ := integral_condExp hm
    _ = ∫ ω, F ω * T ω ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply]
          ring

private theorem core_sum (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p p' : Level}
    (ψ : SKSharp.Path.Point D → ℝ) (hψ : Measurable ψ) (hCo_m : ∀ i j : Fin D.N,
      Measurable (fun ω => SKSharp.Energy.covarianceMatrix D o ω i j))
    (K : ℝ) (hK0 : 0 ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K) :
    ∫ ω, ψ ω * SKSharp.Path.covarianceForm D o (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) ω
        ∂(SKSharp.Path.law D) =
      ∑ i : Fin D.N, ∑ j : Fin D.N, ∫ ω, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) ∂(SKSharp.Path.law D) := by
  have hcov_ae : ∀ i j : Fin D.N, ∀ᵐ ω ∂(SKSharp.Path.law D),
      |SKSharp.Energy.covarianceMatrix D o ω i j| ≤ 1 := fun i j => cov_entry_le D hN hρ o i j
  have hΔ_m : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.x D p' ω k - SKSharp.Path.x D p ω k) :=
    fun k => (x_meas D hN hρ p' k).sub (x_meas D hN hρ p k)
  have hdec : ∀ ω, ψ ω * SKSharp.Path.covarianceForm D o
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) ω =
      ∑ i : Fin D.N, ∑ j : Fin D.N, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) := by
    intro ω
    rw [covForm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply]
    ring
  have hT_b : ∀ i j : Fin D.N, ∀ᵐ ω ∂(SKSharp.Path.law D),
      |(ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j))| ≤ K * 1 * (2 * 2) := by
    intro i j
    filter_upwards [hcov_ae i j] with ω hω
    exact abs_mul_le (abs_mul_le (hψb ω) hω hK0)
      (abs_mul_le (dl_abs D p p' i ω) (dl_abs D p p' j ω) (by norm_num))
      (mul_nonneg hK0 zero_le_one)
  have hT_int : ∀ i j : Fin D.N, Integrable (fun ω : SKSharp.Path.Point D =>
      (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j))) (SKSharp.Path.law D) := fun i j =>
    integrable_bdd_ae ((hψ.mul (hCo_m i j)).mul ((hΔ_m i).mul (hΔ_m j))) (hT_b i j)
  simp_rw [hdec]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT_int i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hT_int i j]

private theorem core_pull (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p p' : Level}
    (hop : o ≤ p) (ψ : SKSharp.Path.Point D → ℝ) (hψm : Measurable[SKSharp.Path.past D p] ψ)
    (K : ℝ) (hK0 : 0 ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K) (i j : Fin D.N) :
    ∫ ω, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) ∂(SKSharp.Path.law D) =
      ∫ ω, (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω *
        (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) ∂(SKSharp.Path.law D) := by
  have hCo : Measurable[SKSharp.Path.past D p] (fun ω => SKSharp.Energy.covarianceMatrix D o ω i j) :=
    (covMat_past hN hρ o i j).mono (SKSharp.Path.pastMono D hop) le_rfl
  have hcov_ae : ∀ᵐ ω ∂(SKSharp.Path.law D), |SKSharp.Energy.covarianceMatrix D o ω i j| ≤ 1 :=
    cov_entry_le D hN hρ o i j
  have hT : StronglyMeasurable[SKSharp.Path.past D p]
      (fun ω => ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) :=
    (hψm.mul hCo).stronglyMeasurable
  have hTb : ∀ᵐ ω ∂(SKSharp.Path.law D), |ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j| ≤ K * 1 := by
    filter_upwards [hcov_ae] with ω hω
    exact abs_mul_le (hψb ω) hω hK0
  have hTi : MemLp (fun ω => ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) ⊤
      (SKSharp.Path.law D) :=
    MemLp.of_bound (hT.measurable.mono (SKSharp.Path.pastLe hN hρ p) le_rfl).aestronglyMeasurable
      (K * 1) (hTb.mono fun ω h => by rw [Real.norm_eq_abs]; exact h)
  have hΔ_m : ∀ k : Fin D.N, Measurable (fun ω : SKSharp.Path.Point D =>
      SKSharp.Path.x D p' ω k - SKSharp.Path.x D p ω k) :=
    fun k => (x_meas D hN hρ p' k).sub (x_meas D hN hρ p k)
  have hF : MemLp (fun ω : SKSharp.Path.Point D =>
      (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
        (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) ⊤ (SKSharp.Path.law D) :=
    MemLp.of_bound ((hΔ_m i).mul (hΔ_m j)).aestronglyMeasurable (2 * 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_mul_le (dl_abs D p p' i ω) (dl_abs D p p' j ω) (by norm_num))
  have key := condExp_pull' (SKSharp.Path.pastLe hN hρ p) hT hTi hF
  calc ∫ ω, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) ∂(SKSharp.Path.law D)
      = ∫ ω, ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) *
            (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) ∂(SKSharp.Path.law D) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only
        ring
    _ = ∫ ω, (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω *
          (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) ∂(SKSharp.Path.law D) := key.symm

private theorem core_gint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p p' : Level}
    (hop : o ≤ p) (ψ : SKSharp.Path.Point D → ℝ) (hψm : Measurable[SKSharp.Path.past D p] ψ)
    (K : ℝ) (hK0 : 0 ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K) (i j : Fin D.N) :
    Integrable (fun ω => (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω *
        (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j)) (SKSharp.Path.law D) := by
  have hCo : Measurable[SKSharp.Path.past D p] (fun ω => SKSharp.Energy.covarianceMatrix D o ω i j) :=
    (covMat_past hN hρ o i j).mono (SKSharp.Path.pastMono D hop) le_rfl
  refine Integrable.mul_bdd (c := K * 1) integrable_condExp
    (((hψm.mul hCo).mono (SKSharp.Path.pastLe hN hρ p) le_rfl).aestronglyMeasurable) ?_
  filter_upwards [cov_entry_le D hN hρ o i j] with ω hω
  rw [Real.norm_eq_abs]
  exact abs_mul_le (hψb ω) hω hK0

private theorem core_mid (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p p' : Level}
    (hop : o ≤ p) (hpp : p ≤ p') (ψ : SKSharp.Path.Point D → ℝ) (hψm : Measurable[SKSharp.Path.past D p] ψ)
    (hψ0 : ∀ ω, 0 ≤ ψ ω) (K : ℝ) (hK0 : 0 ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K) :
    ∫ ω, ∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω *
        (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) ∂(SKSharp.Path.law D) ≤
      ∫ ω, ∑ i : Fin D.N, ∑ j : Fin D.N, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        SKSharp.Energy.covarianceMatrix D p ω j i ∂(SKSharp.Path.law D) := by
  have hψ : Measurable ψ := hψm.mono (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hCo_m : ∀ i j : Fin D.N, Measurable (fun ω => SKSharp.Energy.covarianceMatrix D o ω i j) :=
    fun i j => ((covMat_past hN hρ o i j).mono (SKSharp.Path.pastMono D hop) le_rfl).mono
      (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hCp_m : ∀ i j : Fin D.N, Measurable (fun ω => SKSharp.Energy.covarianceMatrix D p ω i j) :=
    fun i j => (covMat_past hN hρ p i j).mono (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hcov_ae : ∀ i j : Fin D.N, ∀ᵐ ω ∂(SKSharp.Path.law D),
      |SKSharp.Energy.covarianceMatrix D o ω i j| ≤ 1 := fun i j => cov_entry_le D hN hρ o i j
  have hcovp_ae : ∀ i j : Fin D.N, ∀ᵐ ω ∂(SKSharp.Path.law D),
      |SKSharp.Energy.covarianceMatrix D p ω i j| ≤ 1 := fun i j => cov_entry_le D hN hρ p i j
  have hN_int : ∀ i j : Fin D.N, Integrable (fun ω => (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        SKSharp.Energy.covarianceMatrix D p ω j i) (SKSharp.Path.law D) := fun i j =>
    integrable_bdd_ae ((hψ.mul (hCo_m i j)).mul (hCp_m j i)) (by
      filter_upwards [hcov_ae i j, hcovp_ae j i] with ω h1 h2
      exact abs_mul_le (abs_mul_le (hψb ω) h1 hK0) h2 (mul_nonneg hK0 zero_le_one))
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    core_gint D hN hρ hop ψ hψm K hK0 hψb i j) (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hN_int i j) ?_
  filter_upwards [trace_ae D hN hρ (o := o) hpp] with ω hω
  have key : (∑ i : Fin D.N, ∑ j : Fin D.N, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
          SKSharp.Energy.covarianceMatrix D p ω j i) -
      ∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω *
          (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) =
      ψ ω * ∑ i : Fin D.N, ∑ j : Fin D.N, SKSharp.Energy.covarianceMatrix D o ω i j *
        (SKSharp.Energy.covarianceMatrix D p ω j i -
          (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
            (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
              (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω) := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnn : 0 ≤ ψ ω * ∑ i : Fin D.N, ∑ j : Fin D.N, SKSharp.Energy.covarianceMatrix D o ω i j *
        (SKSharp.Energy.covarianceMatrix D p ω j i -
          (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
            (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
              (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω) :=
    mul_nonneg (hψ0 ω) hω
  linarith

private theorem core_right (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p : Level}
    (hop : o ≤ p) (ψ : SKSharp.Path.Point D → ℝ) (hψm : Measurable[SKSharp.Path.past D p] ψ)
    (hψ0 : ∀ ω, 0 ≤ ψ ω) (K : ℝ) (hK0 : 0 ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K) :
    ∫ ω, ∑ i : Fin D.N, ∑ j : Fin D.N, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        SKSharp.Energy.covarianceMatrix D p ω j i ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * ((SKSharp.Energy.V D o ω + SKSharp.Energy.V D p ω) / 2) ∂(SKSharp.Path.law D) := by
  have hψ : Measurable ψ := hψm.mono (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hCo_m : ∀ i j : Fin D.N, Measurable (fun ω => SKSharp.Energy.covarianceMatrix D o ω i j) :=
    fun i j => ((covMat_past hN hρ o i j).mono (SKSharp.Path.pastMono D hop) le_rfl).mono
      (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hCp_m : ∀ i j : Fin D.N, Measurable (fun ω => SKSharp.Energy.covarianceMatrix D p ω i j) :=
    fun i j => (covMat_past hN hρ p i j).mono (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hcov_ae : ∀ i j : Fin D.N, ∀ᵐ ω ∂(SKSharp.Path.law D),
      |SKSharp.Energy.covarianceMatrix D o ω i j| ≤ 1 := fun i j => cov_entry_le D hN hρ o i j
  have hcovp_ae : ∀ i j : Fin D.N, ∀ᵐ ω ∂(SKSharp.Path.law D),
      |SKSharp.Energy.covarianceMatrix D p ω i j| ≤ 1 := fun i j => cov_entry_le D hN hρ p i j
  have hN_int : ∀ i j : Fin D.N, Integrable (fun ω => (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        SKSharp.Energy.covarianceMatrix D p ω j i) (SKSharp.Path.law D) := fun i j =>
    integrable_bdd_ae ((hψ.mul (hCo_m i j)).mul (hCp_m j i)) (by
      filter_upwards [hcov_ae i j, hcovp_ae j i] with ω h1 h2
      exact abs_mul_le (abs_mul_le (hψb ω) h1 hK0) h2 (mul_nonneg hK0 zero_le_one))
  have hV1 : ∀ᵐ ω ∂(SKSharp.Path.law D), |ψ ω * ((SKSharp.Energy.V D o ω +
      SKSharp.Energy.V D p ω) / 2)| ≤ K * 1 := by
    filter_upwards [SKSharp.Energy.V_ae_le_one D hN hρ o, SKSharp.Energy.V_ae_le_one D hN hρ p,
      Filter.Eventually.of_forall fun ω => SKSharp.Energy.V_nonneg D o ω,
      Filter.Eventually.of_forall fun ω => SKSharp.Energy.V_nonneg D p ω] with ω h1 h2 h3 h4
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ (SKSharp.Energy.V D o ω + SKSharp.Energy.V D p ω) / 2)]
    exact mul_le_mul (hψb ω) (by linarith) (by linarith) hK0
  have hR_int : Integrable (fun ω => ψ ω * ((SKSharp.Energy.V D o ω +
      SKSharp.Energy.V D p ω) / 2)) (SKSharp.Path.law D) :=
    integrable_bdd_ae (hψ.mul (((V_meas D hN hρ o).add (V_meas D hN hρ p)).div_const 2)) hV1
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hN_int i j) hR_int ?_
  filter_upwards with ω
  have hc := cross_le D (SKSharp.Energy.covarianceMatrix D o ω) (SKSharp.Energy.covarianceMatrix D p ω)
  have e : ∑ i : Fin D.N, ∑ j : Fin D.N, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
      SKSharp.Energy.covarianceMatrix D p ω j i =
      ψ ω * ∑ i : Fin D.N, ∑ j : Fin D.N, SKSharp.Energy.covarianceMatrix D o ω i j *
        SKSharp.Energy.covarianceMatrix D p ω j i := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, SKSharp.Energy.V_eq_sum, SKSharp.Energy.V_eq_sum]
  have hS' : ∑ i : Fin D.N, ∑ j : Fin D.N, SKSharp.Energy.covarianceMatrix D o ω i j *
      SKSharp.Energy.covarianceMatrix D p ω j i ≤
      ((∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Energy.covarianceMatrix D o ω i j)^2) +
        ∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Energy.covarianceMatrix D p ω i j)^2) / 2 := by
    linarith
  exact mul_le_mul_of_nonneg_left hS' (hψ0 ω)

private theorem core (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p p' : Level} (hop : o ≤ p)
    (hpp : p ≤ p') (ψ : SKSharp.Path.Point D → ℝ) (hψm : Measurable[SKSharp.Path.past D p] ψ)
    (hψ0 : ∀ ω, 0 ≤ ψ ω) (K : ℝ) (hK0 : 0 ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K) :
    ∫ ω, ψ ω * SKSharp.Path.covarianceForm D o (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) ω
        ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * ((SKSharp.Energy.V D o ω + SKSharp.Energy.V D p ω) / 2) ∂(SKSharp.Path.law D) := by
  have hψ : Measurable ψ := hψm.mono (SKSharp.Path.pastLe hN hρ p) le_rfl
  have hCo_m : ∀ i j : Fin D.N, Measurable (fun ω => SKSharp.Energy.covarianceMatrix D o ω i j) :=
    fun i j => ((covMat_past hN hρ o i j).mono (SKSharp.Path.pastMono D hop) le_rfl).mono
      (SKSharp.Path.pastLe hN hρ p) le_rfl
  rw [core_sum D hN hρ ψ hψ hCo_m K hK0 hψb]
  have hB : ∑ i : Fin D.N, ∑ j : Fin D.N, ∫ ω, (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) *
        ((SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
          (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j)) ∂(SKSharp.Path.law D) =
      ∫ ω, ∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Path.law D)[fun ω : SKSharp.Path.Point D =>
          (SKSharp.Path.x D p' ω i - SKSharp.Path.x D p ω i) *
            (SKSharp.Path.x D p' ω j - SKSharp.Path.x D p ω j) | SKSharp.Path.past D p] ω *
        (ψ ω * SKSharp.Energy.covarianceMatrix D o ω i j) ∂(SKSharp.Path.law D) := by
    simp_rw [core_pull D hN hρ hop ψ hψm K hK0 hψb]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      core_gint D hN hρ hop ψ hψm K hK0 hψb i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => core_gint D hN hρ hop ψ hψm K hK0 hψb i j]
  rw [hB]
  exact (core_mid D hN hρ hop hpp ψ hψm hψ0 K hK0 hψb).trans (core_right D hN hρ hop ψ hψm hψ0 K hK0 hψb)

private theorem covForm_nonneg_ae (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    ∀ᵐ ω ∂(SKSharp.Path.law D), 0 ≤ SKSharp.Path.covarianceForm D q (SKSharp.Path.x D q ω) ω := by
  filter_upwards [SKSharp.Energy.covarianceMatrix_ae_posSemidef D hN hρ] with ω hω
  have h := (hω q).dotProduct_mulVec_nonneg (fun i => SKSharp.Path.x D q ω i)
  rw [QuantitativePaper.real_matrix_quadratic_eq_sum] at h
  rw [covForm_eq]
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

private theorem energy_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o p : Level}
    (ψ : SKSharp.Path.Point D → ℝ) (hψ : Measurable ψ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (K : ℝ)
    (hψb : ∀ ω, |ψ ω| ≤ K) :
    ∫ ω, ψ ω * ((SKSharp.Energy.V D o ω + SKSharp.Energy.V D p ω) / 2) ∂(SKSharp.Path.law D) ≤
      (∫ ω, ψ ω * (SKSharp.Path.covarianceForm D o (SKSharp.Path.x D o ω) ω +
        SKSharp.Energy.V D o ω) ∂(SKSharp.Path.law D)) +
      (∫ ω, ψ ω * (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω +
        SKSharp.Energy.V D p ω) ∂(SKSharp.Path.law D)) := by
  have hVo : Integrable (fun ω => SKSharp.Energy.V D o ω) (SKSharp.Path.law D) :=
    (SKSharp.Energy.V_memLp_top D hN hρ o).integrable le_top
  have hVp : Integrable (fun ω => SKSharp.Energy.V D p ω) (SKSharp.Path.law D) :=
    (SKSharp.Energy.V_memLp_top D hN hρ p).integrable le_top
  have hJo : Integrable (fun ω => SKSharp.Path.covarianceForm D o (SKSharp.Path.x D o ω) ω)
      (SKSharp.Path.law D) :=
    (SKSharp.Energy.covarianceForm_mean_memLp_top D hN hρ o).integrable le_top
  have hJp : Integrable (fun ω => SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω)
      (SKSharp.Path.law D) :=
    (SKSharp.Energy.covarianceForm_mean_memLp_top D hN hρ p).integrable le_top
  have hbd : ∀ f : SKSharp.Path.Point D → ℝ, Integrable f (SKSharp.Path.law D) →
      Integrable (fun ω => ψ ω * f ω) (SKSharp.Path.law D) := fun f hf =>
    hf.bdd_mul hψ.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hψb ω)
  have i1 := hbd _ ((hVo.add hVp).div_const 2)
  have i2 := hbd _ hVo
  have i3 := hbd _ hVp
  have i4 := hbd _ (hJo.add hVo)
  have i5 := hbd _ (hJp.add hVp)
  have s1 : ∫ ω, ψ ω * ((SKSharp.Energy.V D o ω + SKSharp.Energy.V D p ω) / 2)
      ∂(SKSharp.Path.law D) ≤ ∫ ω, (ψ ω * SKSharp.Energy.V D o ω + ψ ω * SKSharp.Energy.V D p ω)
        ∂(SKSharp.Path.law D) := by
    refine integral_mono_ae i1 (i2.add i3) (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := mul_nonneg (hψ0 ω) (SKSharp.Energy.V_nonneg D o ω)
    have h2 := mul_nonneg (hψ0 ω) (SKSharp.Energy.V_nonneg D p ω)
    show ψ ω * ((SKSharp.Energy.V D o ω + SKSharp.Energy.V D p ω) / 2) ≤
      ψ ω * SKSharp.Energy.V D o ω + ψ ω * SKSharp.Energy.V D p ω
    nlinarith
  have s2 : ∫ ω, (ψ ω * SKSharp.Energy.V D o ω + ψ ω * SKSharp.Energy.V D p ω)
      ∂(SKSharp.Path.law D) = (∫ ω, ψ ω * SKSharp.Energy.V D o ω ∂(SKSharp.Path.law D)) +
        ∫ ω, ψ ω * SKSharp.Energy.V D p ω ∂(SKSharp.Path.law D) :=
    integral_add i2 i3
  have s3 : ∫ ω, ψ ω * SKSharp.Energy.V D o ω ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * (SKSharp.Path.covarianceForm D o (SKSharp.Path.x D o ω) ω +
        SKSharp.Energy.V D o ω) ∂(SKSharp.Path.law D) := by
    refine integral_mono_ae i2 i4 ?_
    filter_upwards [covForm_nonneg_ae D hN hρ o] with ω hJ
    nlinarith [mul_nonneg (hψ0 ω) hJ]
  have s4 : ∫ ω, ψ ω * SKSharp.Energy.V D p ω ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * (SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω +
        SKSharp.Energy.V D p ω) ∂(SKSharp.Path.law D) := by
    refine integral_mono_ae i3 i5 ?_
    filter_upwards [covForm_nonneg_ae D hN hρ p] with ω hJ
    nlinarith [mul_nonneg (hψ0 ω) hJ]
  linarith [s1, s2, s3, s4]

end

public theorem TwigTrace : SKSharp.Twig.TraceStatement := by
  intro f b Z _ a s hs
  unfold SKSharp.Twig.Trace
  have hs' := hs
  unfold SKSharp.Twig.Ready at hs'
  have hN : 2 ≤ b.D.N := by
    rw [b.hN]
    have := b.hr
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  filter_upwards [hs'.2.2.2.2.2.2, s.span] with z hz hz2
  obtain ⟨-, hpp', htp, -, -⟩ := hz
  obtain ⟨hmon, -⟩ := hz2
  have hle : ∀ i : Fin s.l, s.τ z i ≤ s.p z := fun i =>
    (hmon (Fin.le_iff_val_le_val.mpr (by
      have := i.isLt
      show i.val ≤ s.l - 1
      omega))).trans htp.le
  have hop : s.o z ≤ s.p z := hle s.e.slot
  have hpp : s.p z ≤ s.p' z := hpp'.le
  have hψ0 : ∀ ω, 0 ≤ SKSharp.Twig.psi s z ω := fun ω =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => SKSharp.Path.sidePair_nonneg _ _ _ _ _)
  have hK0 : (0:ℝ) ≤ 1 + ∑ i : Fin s.l, (2/|b.W|)^(2*(s.m+2)) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by positivity)
  have hψb : ∀ ω, |SKSharp.Twig.psi s z ω| ≤ 1 + ∑ i : Fin s.l, (2/|b.W|)^(2*(s.m+2)) := fun ω => by
    rw [abs_of_nonneg (hψ0 ω)]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin s.l))) =>
      SKSharp.Path.sidePair_bound b.D (s.τ z i) b.W (2*(s.m+2)) ω)
    unfold SKSharp.Twig.psi
    linarith
  have hψm : Measurable[SKSharp.Path.past b.D (s.p z)] (fun ω => SKSharp.Twig.psi s z ω) := by
    let _ : MeasurableSpace (SKSharp.Path.Point b.D) := SKSharp.Path.past b.D (s.p z)
    have hsp : ∀ i : Fin s.l, Measurable (fun ω : SKSharp.Path.Point b.D =>
        SKSharp.Path.sidePair b.D (s.τ z i) b.W (2*(s.m+2)) ω) := fun i =>
      (SKSharp.Sides.side_known hN hρ (s.τ z i) b.W (2*(s.m+2))).mono
        (SKSharp.Path.pastMono b.D (hle i)) le_rfl
    unfold SKSharp.Twig.psi
    exact measurable_const.add (Finset.measurable_sum _ fun i _ => hsp i)
  have hψm' : Measurable (fun ω => SKSharp.Twig.psi s z ω) :=
    hψm.mono (SKSharp.Path.pastLe hN hρ (s.p z)) le_rfl
  have hcore := core b.D hN hρ hop hpp (fun ω => SKSharp.Twig.psi s z ω) hψm hψ0
    (1 + ∑ i : Fin s.l, (2/|b.W|)^(2*(s.m+2))) hK0 hψb
  have hbound := energy_bound b.D hN hρ (o := s.o z) (p := s.p z) (fun ω => SKSharp.Twig.psi s z ω)
    hψm' hψ0 _ hψb
  unfold SKSharp.Twig.centeredTerm SKSharp.Twig.energy
  exact hcore.trans hbound

end SKSharp.Short.Proofs
