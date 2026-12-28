module
public import SX.Lower.Statements.Current
public import LowerMarkList
public import EnergyArmIntegral
public import EnergyThermalWordPrice
public import MovingPrice

@[expose] public section

set_option maxHeartbeats 400000

open MeasureTheory Set Filter SKUpper
open SKSharp.LowerFork

namespace SKSharp.Lower.Proofs
noncomputable section

private theorem price_budget (B Cth d k : ℕ) (hk : k ≤ d + 1) :
    SKSharp.Sides.price k B * (3 * SKSharp.Sides.price d Cth) ≤
      SKSharp.Sides.price d (4 * B + Cth + 2) := by
  unfold SKSharp.Sides.price
  have h1 : k + 1 ≤ d + 2 := by omega
  have hsq : (d + 2) ^ 2 ≤ 4 * (d + 1) ^ 2 := by nlinarith
  have hone : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have hE : B * (d + 2) ^ 2 + Cth * (d + 1) ^ 2 + 2 ≤ (4 * B + Cth + 2) * (d + 1) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left B hsq]
  have hA : (2:ℝ) ^ (B * (k + 1) ^ 2) ≤ (2:ℝ) ^ (B * (d + 2) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h1 2))
  have hpos : (0:ℝ) ≤ (2:ℝ) ^ (Cth * (d + 1) ^ 2) := by positivity
  calc (2:ℝ) ^ (B * (k + 1) ^ 2) * (3 * (2:ℝ) ^ (Cth * (d + 1) ^ 2))
      ≤ (2:ℝ) ^ (B * (d + 2) ^ 2) * (3 * (2:ℝ) ^ (Cth * (d + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ (2:ℝ) ^ (B * (d + 2) ^ 2) * (2:ℝ) ^ (Cth * (d + 1) ^ 2) * 4 := by
        have := mul_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (B * (d + 2) ^ 2)) hpos
        nlinarith
    _ = (2:ℝ) ^ (B * (d + 2) ^ 2 + Cth * (d + 1) ^ 2 + 2) := by
        rw [pow_add, pow_add]; ring
    _ ≤ (2:ℝ) ^ ((4 * B + Cth + 2) * (d + 1) ^ 2) :=
        pow_le_pow_right₀ (by norm_num) hE

private theorem both_facts (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level)
    (A : Path.Point D → ℝ) (hA : Integrable A (Path.law D)) :
    Integrable (fun ω => A ω * (Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω))
        (Path.law D) ∧
    Integrable (fun ω => |A ω| * Energy.V D p ω) (Path.law D) ∧
    Integrable (fun ω => |A ω| * Path.covarianceForm D p (Path.x D p ω) ω) (Path.law D) ∧
    (∫ ω, A ω * (Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω) ∂Path.law D) ≤
      (∫ ω, |A ω| * Energy.V D p ω ∂Path.law D) +
        2 * ∫ ω, |A ω| * Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D := by
  have hV : MemLp (Energy.V D p) ⊤ (Path.law D) := Energy.V_memLp_top D hN hρ p
  have hJm : MemLp (fun ω => Path.covarianceForm D p (Path.x D p ω) ω) ⊤ (Path.law D) :=
    Energy.covarianceForm_mean_memLp_top D hN hρ p
  have hJ0 : ∀ᵐ ω ∂Path.law D, 0 ≤ Path.covarianceForm D p (Path.x D p ω) ω :=
    (Energy.covarianceForm_longitudinal D hN hρ p).2.1
  have hsum : MemLp (fun ω => Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω)
      ⊤ (Path.law D) :=
    hV.add (hJm.const_mul 2)
  have hAbs : Integrable (fun ω => |A ω|) (Path.law D) := hA.abs
  have h1 : Integrable
      (fun ω => A ω * (Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω))
      (Path.law D) :=
    hA.mul_of_top_left hsum
  have h2 : Integrable (fun ω => |A ω| * Energy.V D p ω) (Path.law D) :=
    hAbs.mul_of_top_left hV
  have h3 : Integrable (fun ω => |A ω| * Path.covarianceForm D p (Path.x D p ω) ω)
      (Path.law D) :=
    hAbs.mul_of_top_left hJm
  have hae : ∀ᵐ ω ∂Path.law D,
      A ω * (Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω) ≤
        |A ω| * Energy.V D p ω + 2 * (|A ω| * Path.covarianceForm D p (Path.x D p ω) ω) := by
    filter_upwards [hJ0] with ω hω
    have hVω := Energy.V_nonneg D p ω
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self (A ω)))
      (add_nonneg hVω (mul_nonneg zero_le_two hω))]
  have hR : Integrable
      (fun ω => |A ω| * Energy.V D p ω + 2 * (|A ω| * Path.covarianceForm D p (Path.x D p ω) ω))
      (Path.law D) :=
    h2.add (h3.const_mul 2)
  refine ⟨h1, h2, h3, ?_⟩
  refine (integral_mono_ae h1 hR hae).trans (le_of_eq ?_)
  rw [integral_add h2 (h3.const_mul 2), integral_const_mul]

public theorem CurrentTrace : SKSharp.Low.CurrentTraceStatement := by
  intro hI B P
  obtain ⟨Cth, hTh⟩ := hI.thermal P
  have hCh : ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ X : SKSharp.Low.Sample P, X.b = b → X.n = n → X.Charts := hI.charts P
  have hTh' : ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ X : SKSharp.Low.Sample P, X.b = b → X.n = n → X.Thermal Cth := hTh
  have hS : SKSharp.SpineReadoutStatement := hI.shared.expand.2.2.1
  refine ⟨4 * B + Cth + 2, ?_⟩
  unfold SKSharp.Low.Along
  refine (hTh'.and hCh).mono fun b hb => (hb.1.and hb.2).mono fun n hn X hXb hXn => ?_
  have hT : X.Thermal Cth := hn.1 X hXb hXn
  have hC : X.Charts := hn.2 X hXb hXn
  intro s hs e
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hdep : SKSharp.Low.depth s ≤ X.d := by unfold SKSharp.Low.depth; omega
  have hTw := hT s hdep e (SKSharp.Low.depth s) hdep (X.offset s e) (X.width s)
    ((hC.stages s hdep).2 e) le_rfl 1 (by norm_num)
  have hW : SKSharp.Energy.WordThermalPrice X.D X.χ (translatedMark (X.offset s e))
      (fun x => SKSharp.jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z|))
      (SKSharp.Sides.price (SKSharp.Low.depth s) Cth * X.r ^ 3) := by
    simpa only [pow_one] using hTw

  have hA : ∀ x ∈ X.region,
      Integrable (fun ω => SKSharp.jointSideAverage X.D (X.times s e x)
        (fun z => |X.test s x z|) ω) (Path.law X.D) := by
    intro x hx
    have hjd : X.times s e x ∈ SKSharp.jointDomain X.D s.length (· ≤ ·) := by
      have h := hC.strict s hdep e x hx
      simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at h ⊢
      exact ⟨h.1.imp (fun hab => hab.le), h.2⟩
    exact (hS X.D X.ht hN2 X.hc X.mass s.length (X.times s e x) hjd
      (fun z => |X.test s x z|)
      (fun z z' h => congrArg (fun t => |t|) (hC.ignore s x z z' h))).1
  have hmeas : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hr : 0 ≤ X.r ^ 3 := pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) 3
  refine ⟨fun x hx => (both_facts X.D hN2 X.ht.1 (X.mark s e x)
      (fun ω => SKSharp.jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z|) ω)
      (hA x hx)).1, ?_⟩
  have MT := hW.transverse
  have ML := hW.longitudinal
  have M := (MT.add (ML.scale (a := 2) (by norm_num))).scale
    (a := SKSharp.Sides.price s.length B) (SKSharp.Sides.price_pos _ _).le
  have hK : SKSharp.Sides.price s.length B *
      (SKSharp.Sides.price (SKSharp.Low.depth s) Cth * X.r ^ 3 +
        2 * (SKSharp.Sides.price (SKSharp.Low.depth s) Cth * X.r ^ 3)) ≤
      SKSharp.Sides.price (SKSharp.Low.depth s) (4 * B + Cth + 2) * X.r ^ 3 := by
    have hb := price_budget B Cth (SKSharp.Low.depth s) s.length (by unfold SKSharp.Low.depth; omega)
    calc SKSharp.Sides.price s.length B *
          (SKSharp.Sides.price (SKSharp.Low.depth s) Cth * X.r ^ 3 +
            2 * (SKSharp.Sides.price (SKSharp.Low.depth s) Cth * X.r ^ 3))
        = (SKSharp.Sides.price s.length B * (3 * SKSharp.Sides.price (SKSharp.Low.depth s) Cth))
            * X.r ^ 3 := by ring
      _ ≤ SKSharp.Sides.price (SKSharp.Low.depth s) (4 * B + Cth + 2) * X.r ^ 3 :=
          mul_le_mul_of_nonneg_right hb hr
  refine (M.mono ?_).enlarge hK
  refine ae_restrict_of_forall_mem hmeas (fun z hz => ?_)
  have key : X.bothNoise s e z ≤
      (∫ ω, |SKSharp.jointSideAverage X.D (X.times s e z) (fun w => |X.test s z w|) ω| *
        Energy.V X.D (X.mark s e z) ω ∂Path.law X.D) +
      2 * ∫ ω, |SKSharp.jointSideAverage X.D (X.times s e z) (fun w => |X.test s z w|) ω| *
        Path.covarianceForm X.D (X.mark s e z) (Path.x X.D (X.mark s e z) ω) ω ∂Path.law X.D :=
    (both_facts X.D hN2 X.ht.1 (X.mark s e z)
      (fun ω => SKSharp.jointSideAverage X.D (X.times s e z) (fun w => |X.test s z w|) ω)
      (hA z hz)).2.2.2
  exact mul_le_mul_of_nonneg_left key (SKSharp.Sides.price_pos _ _).le

end
end SKSharp.Lower.Proofs
