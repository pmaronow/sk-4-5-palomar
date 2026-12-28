module
public import SX.Short.Statements.OrderedCurrent
import ShortMixedDoublePath
import EnergyDrawThermalLaw

namespace SKSharp.Short.Proofs

open MeasureTheory Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open Heat Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private theorem sideAverage_abs_le {D : Trial} {j : ℕ} (t : JointTimes j)
    (G : JointTest j D.N) {B : ℝ} (hG : ∀ z, |G z| ≤ B) (ω : Path.Point D) :
    |jointSideAverage D t G ω| ≤ B := by
  rw [← Real.norm_eq_abs]
  exact rawPrefixRead_bound D (comb (jointPast t.1)) G
    (fun z => by simpa only [Real.norm_eq_abs] using hG z) ω

private theorem curvature_integral_bound (D : Trial) (p : Level) (F : Path.Point D → ℝ)
    {B : ℝ} (hF : ∀ ω, |F ω| ≤ B) :
    |∫ ω, F ω * centeredSelf D p ω ^ 2 ∂Path.law D| ≤
      B * ∫ ω, centeredSelf D p ω ^ 2 ∂physicalLaw D := by
  have hm : Measurable (fun ω : Sample D => centeredSelf D p ω ^ 2) :=
    ((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) p).sub_const
      (expectedSelfOverlap D p)).pow_const 2
  have hi : Integrable (fun ω : Path.Point D => centeredSelf D p ω ^ 2) (Path.law D) := by
    refine Integrable.of_bound (hm.comp (Path.measurable_sample D)).aestronglyMeasurable 1
      (.of_forall fun ω => ?_)
    change ‖centeredSelf D p ω ^ 2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Path.centeredSelf_bound D p ω)
  calc
    _ ≤ ∫ ω, B * centeredSelf D p ω ^ 2 ∂Path.law D := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hi.const_mul B) (.of_forall fun ω => ?_)
      change ‖F ω * centeredSelf D p ω ^ 2‖ ≤ B * centeredSelf D p ω ^ 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (centeredSelf D p ω))]
      exact mul_le_mul_of_nonneg_right (hF ω) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, Thermal.integralCompletion (physicalLaw D) hm]

private theorem thermal_integral_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level)
    (F : Path.Point D → ℝ) {B : ℝ} (hF₀ : ∀ ω, 0 ≤ F ω) (hF : ∀ ω, F ω ≤ B) :
    let I := ∫ ω, F ω * (Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω)
      ∂Path.law D
    0 ≤ I ∧ I ≤ B * physicalThermalSquare D p := by
  let E : Path.Point D → ℝ := fun ω => Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω
  change 0 ≤ (∫ ω, F ω * E ω ∂Path.law D) ∧
    (∫ ω, F ω * E ω ∂Path.law D) ≤ B * physicalThermalSquare D p
  have hi : Integrable E (Path.law D) :=
    ((Energy.V_memLp_top D hN hρ p).add
      ((Energy.covarianceForm_mean_memLp_top D hN hρ p).const_mul 2)).integrable le_top
  have hdraw := Energy.drawThermal_eq D hN hρ p
  have hE : ∀ᵐ ω ∂Path.law D, 0 ≤ E ω := by
    filter_upwards [hdraw] with ω hω
    change 0 ≤ Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω
    rw [← hω]
    exact integral_nonneg fun _ => sq_nonneg _
  have hFE : ∀ᵐ ω ∂Path.law D, 0 ≤ F ω * E ω :=
    hE.mono fun ω hω => mul_nonneg (hF₀ ω) hω
  have hInt : (∫ ω, E ω ∂Path.law D) = physicalThermalSquare D p :=
    (integral_congr_ae hdraw.symm).trans (Energy.drawThermal_integral_eq D p)
  refine ⟨integral_nonneg_of_ae hFE, ?_⟩
  calc
    _ ≤ ∫ ω, B * E ω ∂Path.law D :=
      integral_mono_of_nonneg hFE (hi.const_mul B)
        (hE.mono fun ω hω => mul_le_mul_of_nonneg_right (hF ω) hω)
    _ = _ := by rw [integral_const_mul, hInt]

private theorem coefficient_bounds (k C : ℕ) (hk : 4 * 2^(C*(1+1)^2) ≤ k)
    (hlarge : 100000 ≤ k) :
    4 * (2:ℝ)^(C*(1+1)^2) * k ≤ (k:ℝ)^4 ∧ (4:ℝ) ≤ (k:ℝ)^4 := by
  have hbase : 4 * (2:ℝ)^(C*(1+1)^2) ≤ (k:ℝ) := by exact_mod_cast hk
  have hlargeR : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hlarge
  have h₁ : (1:ℝ) ≤ (k:ℝ) := by linarith
  have hk₃ : (k:ℝ) ≤ (k:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : (1:ℕ) ≤ 3)
  constructor
  · calc
      _ ≤ (k:ℝ)^3 * k := mul_le_mul_of_nonneg_right (hbase.trans hk₃) (Nat.cast_nonneg k)
      _ = _ := by ring
  · calc
      (4:ℝ) ≤ (k:ℝ) := by linarith
      _ ≤ (k:ℝ)^4 := by
        simpa only [pow_one] using pow_le_pow_right₀ h₁ (by decide : (1:ℕ) ≤ 4)

private theorem combine_prices {Y a c P I K g H b V T v k : ℝ}
    (hY : |Y - a*c*P| ≤ K*g*I) (ha₀ : 0 ≤ a) (ha : a ≤ 1/2) (hc : |c| ≤ 4*b)
    (hP : |P| ≤ 2*H*V) (hI₀ : 0 ≤ I) (hI : I ≤ 2*H*T) (hK : 0 ≤ K) (hg : g ≤ 2*k*v)
    (hcoeff : 4*K*k ≤ k^4) (hk₄ : 4 ≤ k^4) (hk : 0 ≤ k)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (hV : 0 ≤ V) (hT : 0 ≤ T) (hv : 0 ≤ v) :
    |Y| ≤ k^4*H*(b*V + v*T) := by
  have hcurv : |a*c*P| ≤ k^4*(H*b*V) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha₀]
    have hac : a*|c| ≤ (1/2)*(4*b) := mul_le_mul ha hc (abs_nonneg _) (by norm_num)
    calc
      _ ≤ ((1/2)*(4*b))*(2*H*V) := mul_le_mul hac hP (abs_nonneg _) (by positivity)
      _ = 4*(H*b*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk₄ (by positivity)
  have htherm : K*g*I ≤ k^4*(H*v*T) := by
    calc
      _ ≤ (K*(2*k*v))*(2*H*T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg hK) hI hI₀ (by positivity)
      _ = (4*K*k)*(H*v*T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  calc
    |Y| ≤ |Y - a*c*P| + |a*c*P| := by simpa using abs_add_le (Y - a*c*P) (a*c*P)
    _ ≤ k^4*(H*v*T) + k^4*(H*b*V) := add_le_add (hY.trans htherm) hcurv
    _ = _ := by ring

private theorem term_five {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (q p : Level)
    (ht : (![q],p) ∈ jointDomain d.D 1 (· < ·)) :
    d.f.T.terms 1 ((![q],p),shortTieClip d.D d.H q) 5 =
      combTwoCurrent d.D d.f.ht.1 d.Q (none,false) (none,true) (shortTieClip d.D d.H q)
        (jointTree (![q],p)) p shortTiePool := by
  rw [((d.f.ready 0).2.2.2.2.2.1 (![q],p) ht (shortTieClip d.D d.H q)).1]
  rfl

public theorem ShortOrderedParity : SKSharp.ShortOrderedParityStatement := by
  intro seed s
  obtain ⟨C, hseed⟩ := seed s.β s.beta
  refine eventually_atTop.2 ⟨4 * 2^(C*(1+1)^2), fun k hk => ?_⟩
  refine eventually_atTop.2 ⟨0, fun n _ d _ hgood => ?_⟩
  intro q p hlocal
  let G := shortTieClip d.D d.H q
  have hIgnore : IgnoresMovingPair (D := d.D) G (none,false) (none,true) := by
    intro z z' hz
    simp only [G, shortTieClip]
    congr 1
    · exact hz (some 0, false) (by simp) (by simp)
    · exact hz (some 0, true) (by simp) (by simp)
  have hEst := hseed d.D d.f.m d.f.hm d.f.size d.x.time.2.1 d.f.ht d.f.hc d.x.geometry.2.2.1
    1 le_rfl shortTiePool (by simp [shortTiePool]) (![q],p) hlocal.strict G hIgnore
  have hN : 2 ≤ d.D.N := by
    have hm := d.f.hm
    rw [d.f.size]
    omega
  have hA : 0 ≤ d.x.A := zero_le_one.trans d.x.one
  have hr : 0 ≤ d.x.r := (radius_pos d.D.positiveSize).le
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA _)
  have hb : 0 ≤ d.x.b₀ := mul_nonneg hr (Real.rpow_nonneg hA _)
  have hv : 0 ≤ d.x.v := (Real.rpow_nonneg hA _).trans d.x.high
  have hV : 0 ≤ d.V p := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ d.T p := integral_nonneg fun _ => sq_nonneg _
  have hG : ∀ z, |G z| ≤ 2*d.H := fun z => centeredPairClipAt_bound d.D hH q _ _
  have hcurv := curvature_integral_bound d.D p (jointSideAverage d.D (![q],p) G)
    (sideAverage_abs_le (![q],p) G hG)
  have htherm := thermal_integral_bound d.D hN d.f.ht.1 p
    (jointSideAverage d.D (![q],p) (fun z => |G z|))
    (fun ω => by unfold jointSideAverage; exact integral_nonneg fun _ => abs_nonneg _)
    (fun ω => (le_abs_self _).trans (sideAverage_abs_le (![q],p) _
      (fun z => by simpa only [abs_abs] using hG z) ω))
  obtain ⟨hblend₀, hblend₁⟩ := blendRange d.D d.f.ht.1
  have hblend : (blend d.D)^2/2 ≤ 1/2 :=
    div_le_div_of_nonneg_right ((pow_le_pow_left₀ hblend₀ hblend₁.le 2).trans_eq (one_pow 2))
      (by norm_num)
  obtain ⟨hcoeff, hk₄⟩ := coefficient_bounds k C hk hgood.geom.large
  rw [term_five d q p hlocal.strict]
  exact combine_prices hEst (by positivity) hblend hlocal.curvature hcurv htherm.1 htherm.2
    (by positivity) hlocal.cap hcoeff hk₄ (Nat.cast_nonneg k) hH hb hV hT hv

end SKSharp.Short.Proofs
