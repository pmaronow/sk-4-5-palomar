module
public import SX.Long.Statements.TaylorBasic
public import EnergyDrawThermalLaw
public import EnergyThermalConditional
public import ShortThermalReassembly
public import UQClipExterior
public import EnergyPhysicalWeak
public import EnergySpineTrial
public import EnergyCovariance
public import ImageClock
public import UShortClip
public import KSitesProjection
public import SitesCombTerms
public import Direction
public import LowerConditionalSquare

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Filter

private theorem integral_sq_eq (D : SKUpper.Trial) (p : SKUpper.Level) :
    ∫ ω, (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D
      = ∫ z, (SKUpper.centeredSelf D p z) ^ 2 ∂SKUpper.physicalLaw D := by
  have hM : Measurable (fun z : SKUpper.Sample D => SKUpper.centeredSelf D p z) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
      (SKUpper.oldTime D) (SKUpper.oldTimeBound D) p).sub_const _
  exact SKSharp.Energy.integral_measure_completion (SKUpper.physicalLaw D)
    (fun z : SKUpper.Sample D => (SKUpper.centeredSelf D p z) ^ 2) (hM.pow_const 2)

private theorem integrable_sq (D : SKUpper.Trial) (p : SKUpper.Level) :
    Integrable (fun ω : SKSharp.Path.Point D => (SKUpper.centeredSelf D p ω) ^ 2)
      (SKSharp.Path.law D) :=
  (SKSharp.Thermal.centeredSelf_memLp D p 2).integrable_sq

private theorem integrable_thermal (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : SKUpper.Level) :
    Integrable (fun ω : SKSharp.Path.Point D => SKSharp.Energy.drawThermal D p ω)
      (SKSharp.Path.law D) :=
  Integrable.congr integrable_condExp (SKSharp.Energy.drawThermal_redraw D hN hρ p).symm

private theorem thermal_nonneg (D : SKUpper.Trial) (p : SKUpper.Level)
    (ω : SKSharp.Path.Point D) : 0 ≤ SKSharp.Energy.drawThermal D p ω :=
  integral_nonneg fun _ => sq_nonneg _

private theorem physThermal_nonneg (D : SKUpper.Trial) (p : SKUpper.Level) :
    0 ≤ SKUpper.physicalThermalSquare D p := by
  unfold SKUpper.physicalThermalSquare
  exact integral_nonneg fun _ => sq_nonneg _

private theorem side_abs_le (D : SKUpper.Trial) (x : SKSharp.JointTimes 1)
    (f : SKSharp.JointTest 1 D.N) (C : ℝ) (hf : ∀ w, |f w| ≤ C)
    (ω : SKUpper.Sample D) :
    |SKSharp.jointSideAverage D x f ω| ≤ C := by
  have _hk := SKSharp.Heat.Spine.trialSideKernel_markov D
    (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1))
  dsimp only [SKSharp.jointSideAverage]
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun y => ?_))
    (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    exact hf _
  · simp

private theorem side_nonneg (D : SKUpper.Trial) (x : SKSharp.JointTimes 1)
    (f : SKSharp.JointTest 1 D.N) (hf : ∀ w, 0 ≤ f w) (ω : SKUpper.Sample D) :
    0 ≤ SKSharp.jointSideAverage D x f ω := by
  dsimp only [SKSharp.jointSideAverage]
  exact integral_nonneg fun y => hf _

private theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h g : α → ℝ) (M : ℝ) (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    (hh : ∀ x, |h x| ≤ M) :
    |∫ x, h x * g x ∂μ| ≤ M * ∫ x, g x ∂μ := by
  have h1 : |∫ x, h x * g x ∂μ| ≤ ∫ x, ‖h x * g x‖ ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖h x * g x‖ ∂μ ≤ ∫ x, M * g x ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hg.const_mul M)
      (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
    exact mul_le_mul_of_nonneg_right (hh x) (hg0 x)
  rw [integral_const_mul] at h2
  exact h1.trans h2

private theorem thermal_bound (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : SKUpper.Level) (F : SKSharp.Path.Point D → ℝ) (M : ℝ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hF : ∀ ω, F ω ≤ M) :
    0 ≤ ∫ ω, F ω * (SKSharp.Energy.V D p ω
        + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) ∂SKSharp.Path.law D ∧
      ∫ ω, F ω * (SKSharp.Energy.V D p ω
        + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) ∂SKSharp.Path.law D
        ≤ M * SKUpper.physicalThermalSquare D p := by
  have hcongr : ∫ ω, F ω * (SKSharp.Energy.V D p ω
        + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) ∂SKSharp.Path.law D
      = ∫ ω, F ω * SKSharp.Energy.drawThermal D p ω ∂SKSharp.Path.law D := by
    refine integral_congr_ae ?_
    filter_upwards [SKSharp.Energy.drawThermal_eq D hN hρ p] with ω hω
    simp [hω]
  rw [hcongr]
  have hnn : ∀ ω, 0 ≤ F ω * SKSharp.Energy.drawThermal D p ω :=
    fun ω => mul_nonneg (hF0 ω) (thermal_nonneg D p ω)
  refine ⟨integral_nonneg hnn, ?_⟩
  have h1 : ∫ ω, F ω * SKSharp.Energy.drawThermal D p ω ∂SKSharp.Path.law D
      ≤ ∫ ω, M * SKSharp.Energy.drawThermal D p ω ∂SKSharp.Path.law D :=
    integral_mono_of_nonneg (ae_of_all _ hnn) ((integrable_thermal D hN hρ p).const_mul M)
      (ae_of_all _ fun ω => mul_le_mul_of_nonneg_right (hF ω) (thermal_nonneg D p ω))
  rw [integral_const_mul, SKSharp.Energy.drawThermal_integral_eq] at h1
  exact h1

private theorem row_core (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : SKUpper.Level) (H b κ g T5 c t : ℝ) (Hs Fs : SKSharp.Path.Point D → ℝ)
    (hH : 0 < H) (hb0 : 0 ≤ b) (hb1 : b < 1) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (ht : 1 + 2 * c ≤ t)
    (hHs : ∀ ω, |Hs ω| ≤ 2 * H) (hFs0 : ∀ ω, 0 ≤ Fs ω) (hFs : ∀ ω, Fs ω ≤ 2 * H)
    (hseed : |T5 - b ^ 2 / 2 * κ * ∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D|
      ≤ c * g * ∫ ω, Fs ω * (SKSharp.Energy.V D p ω
          + 2 * SKSharp.Path.covarianceForm D p (SKSharp.Path.x D p ω) ω) ∂SKSharp.Path.law D) :
    |T5| ≤ t * (H * (|κ| * (∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D)
      + g * SKUpper.physicalThermalSquare D p)) := by
  have hV0 : 0 ≤ ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D :=
    integral_nonneg fun w => sq_nonneg _
  have hθ : 0 ≤ SKUpper.physicalThermalSquare D p := physThermal_nonneg D p
  have hI : |∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D|
      ≤ 2 * H * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D := by
    have h1 : |∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D|
        ≤ 2 * H * ∫ ω, (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D :=
      abs_integral_mul_le (SKSharp.Path.law D) Hs (fun ω => (SKUpper.centeredSelf D p ω) ^ 2)
        (2 * H) (integrable_sq D p) (fun ω => sq_nonneg _) hHs
    rw [integral_sq_eq] at h1
    exact h1
  have hb2 : 0 ≤ b ^ 2 / 2 := by positivity
  have hbb : b ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hP : |b ^ 2 / 2 * κ * ∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D|
      ≤ H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb2]
    calc b ^ 2 / 2 * |κ| * |∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D|
        ≤ 1 / 2 * |κ| * |∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D| := by
          gcongr
      _ ≤ 1 / 2 * |κ| * (2 * H * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D) := by
          gcongr
      _ = H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D) := by ring
  obtain ⟨hF0, hF1⟩ := thermal_bound D hN hρ p Fs (2 * H) hFs0 hFs
  have hR : |T5 - b ^ 2 / 2 * κ * ∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D|
      ≤ c * g * (2 * H * SKUpper.physicalThermalSquare D p) :=
    hseed.trans (mul_le_mul_of_nonneg_left hF1 (mul_nonneg hc hg))
  have htri := abs_add_le (b ^ 2 / 2 * κ * ∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D)
    (T5 - b ^ 2 / 2 * κ * ∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D)
  have e : b ^ 2 / 2 * κ * (∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D)
      + (T5 - b ^ 2 / 2 * κ * ∫ ω, Hs ω * (SKUpper.centeredSelf D p ω) ^ 2 ∂SKSharp.Path.law D)
      = T5 := by ring
  rw [e] at htri
  have hA : 0 ≤ H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D) :=
    mul_nonneg hH.le (mul_nonneg (abs_nonneg _) hV0)
  have hB : 0 ≤ H * (g * SKUpper.physicalThermalSquare D p) :=
    mul_nonneg hH.le (mul_nonneg hg hθ)
  have ht1 : 0 ≤ t - 1 := by linarith [mul_nonneg hc zero_le_two]
  have ht2 : 0 ≤ t - 2 * c := by linarith
  have hfin : H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D)
      + c * g * (2 * H * SKUpper.physicalThermalSquare D p)
      ≤ t * (H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D)
        + H * (g * SKUpper.physicalThermalSquare D p)) := by
    nlinarith [mul_nonneg hA ht1, mul_nonneg hB ht2]
  have hgoal : |T5| ≤ t * (H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D)
      + H * (g * SKUpper.physicalThermalSquare D p)) := by
    linarith
  have hring : t * (H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D
      + g * SKUpper.physicalThermalSquare D p))
      = t * (H * (|κ| * ∫ w, (SKUpper.centeredSelf D p w) ^ 2 ∂SKUpper.physicalLaw D)
      + H * (g * SKUpper.physicalThermalSquare D p)) := by
    ring
  rw [hring]
  exact hgoal

public theorem TaylorDoubleStrict : SKSharp.Long.Taylor.DoubleStrictStatement := by
  intro seed β hβ K R hR
  obtain ⟨Cs, hCs⟩ := seed β hβ
  refine ⟨1 + 2 * (2:ℝ) ^ (Cs * (1 + 1) ^ 2), 0, ?_, le_refl 0,
    Filter.Eventually.of_forall ?_⟩
  · have : (0:ℝ) ≤ (2:ℝ) ^ (Cs * (1 + 1) ^ 2) := by positivity
    linarith
  · intro n d hdβ _ _ _ t ht hb
    rw [Real.rpow_zero, mul_one] at ht
    intro z hz
    obtain ⟨h21, hA1, hA2, hc1, hc2⟩ := hz
    have hD : d.D.β = β := d.hDB.trans hdβ
    have hmpos := d.hm
    have hm2 : 2 ≤ d.D.N := by
      rw [d.size]
      omega
    have hH : 0 < d.H := hb.signs.2.2.2.1
    have hv : 0 < d.v := hb.signs.2.1
    have hx : ((fun _ : Fin 1 => z.2), z.1) ∈ SKSharp.jointDomain d.D 1 (· < ·) := by
      simp only [SKSharp.jointDomain, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · simp [h21]
      · intro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact hA2
        · exact hA1
    obtain ⟨G, hGdef⟩ : ∃ G : SKSharp.JointTest 1 d.D.N,
        G = fun w => SKSharp.UpperFlank.centeredPairClipAt d.D d.H z.2
          (w (some 0, false)) (w (some 0, true)) := ⟨_, rfl⟩
    have hGb : ∀ w, |G w| ≤ 2 * d.H := by
      intro w
      rw [hGdef]
      exact SKSharp.UpperFlank.centeredPairClipAt_bound d.D hH.le z.2 _ _
    have hG : SKSharp.Heat.Sites.IgnoresMovingPair (D := d.D) G (none, false) (none, true) := by
      intro w w' h
      rw [hGdef]
      dsimp only
      rw [h (some 0, false) (by simp) (by simp), h (some 0, true) (by simp) (by simp)]
    have hT : d.term 5 z = SKSharp.Heat.Sites.combTwoCurrent d.D d.ht.1
        (SKSharp.Heat.CompactRow.ofTrial d.D d.hm d.ht d.hc) (none, false) (none, true) G
        (SKSharp.jointTree ((fun _ : Fin 1 => z.2), z.1)) z.1 SKSharp.Long.pool := by
      have h5 := d.strict ((fun _ : Fin 1 => z.2), z.1) hx G
      have ha : SKSharp.Long.args d.D d.H z = (((fun _ : Fin 1 => z.2), z.1), G) := by
        rw [hGdef]
        rfl
      unfold SKSharp.Long.Row.term
      rw [ha, h5]
      rfl
    have hpool : 2 ≤ SKSharp.Long.pool.card := by simp [SKSharp.Long.pool]
    have hs := hCs d.D d.m d.hm d.size hD d.ht d.hc d.geo.mass 1 (le_refl 1)
      SKSharp.Long.pool hpool ((fun _ : Fin 1 => z.2), z.1) hx G hG
    have hHs : ∀ ω, |SKSharp.jointSideAverage d.D ((fun _ : Fin 1 => z.2), z.1) G ω| ≤ 2 * d.H :=
      fun ω => side_abs_le d.D _ G (2 * d.H) hGb ω
    have hFs0 : ∀ ω, 0 ≤ SKSharp.jointSideAverage d.D ((fun _ : Fin 1 => z.2), z.1)
        (fun w => |G w|) ω :=
      fun ω => side_nonneg d.D _ _ (fun w => abs_nonneg _) ω
    have hFs : ∀ ω, SKSharp.jointSideAverage d.D ((fun _ : Fin 1 => z.2), z.1)
        (fun w => |G w|) ω ≤ 2 * d.H :=
      fun ω => (abs_le.mp (side_abs_le d.D _ (fun w => |G w|) (2 * d.H)
        (fun w => by simpa only [abs_abs] using hGb w) ω)).2
    have hgain : 0 ≤ SKUpper.cdf d.D z.1 + ((SKUpper.varianceMap d.D z.1 : SKUpper.Level) : ℝ) := by
      have h1 := (SKUpper.varianceMap d.D z.1).2.1
      linarith
    have hb0 : 0 ≤ SKSharp.blend d.D := (SKSharp.blendRange d.D d.ht.1).1
    have hb1 : SKSharp.blend d.D < 1 := (SKSharp.blendRange d.D d.ht.1).2
    have hcpos : (0:ℝ) ≤ (2:ℝ) ^ (Cs * (1 + 1) ^ 2) := by positivity
    rw [hT]
    exact row_core d.D hm2 d.ht.1 z.1 d.H (SKSharp.blend d.D)
      (SKUpper.rightCurvature d.D (SKUpper.varianceMap d.D z.1))
      (SKUpper.cdf d.D z.1 + ((SKUpper.varianceMap d.D z.1 : SKUpper.Level) : ℝ)) _
      ((2:ℝ) ^ (Cs * (1 + 1) ^ 2)) t
      (SKSharp.jointSideAverage d.D ((fun _ : Fin 1 => z.2), z.1) G)
      (SKSharp.jointSideAverage d.D ((fun _ : Fin 1 => z.2), z.1) (fun w => |G w|))
      hH hb0 hb1 hcpos hgain ht hHs hFs0 hFs hs

end SKSharp.Long.Proofs
