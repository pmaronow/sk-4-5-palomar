module
public import SX.Long.Statements.SpineFresh

namespace SKSharp.Long.Proofs

open MeasureTheory SKUpper

private lemma abs_add_mul_le_of_coeff (A B a : ℝ) (ha : a = 0 ∨ a = 1) :
    |A + a * B| ≤ |A| + |B| := by
  rcases ha with rfl | rfl
  · simp
  · simpa using abs_add_le A B

private lemma paid_of_split (μ : Measure SKSharp.LongList) (S A B : SKSharp.LongList → ℝ)
    (a X : ℝ) (ha : a = 0 ∨ a = 1)
    (hS : ∀ᵐ z ∂μ, S z = A z + a * B z)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hAb : ∫ z, |A z| ∂μ ≤ X) (hBb : ∫ z, |B z| ∂μ ≤ X) :
    ∫ z, |S z| ∂μ ≤ X + X := by
  have h1 : ∫ z, |S z| ∂μ ≤ ∫ z, (|A z| + |B z|) ∂μ := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ (fun z => abs_nonneg _)
    · exact hA.abs.add hB.abs
    · filter_upwards [hS] with z hz
      rw [hz]
      exact abs_add_mul_le_of_coeff _ _ _ ha
  have h2 : ∫ z, (|A z| + |B z|) ∂μ = ∫ z, |A z| ∂μ + ∫ z, |B z| ∂μ :=
    integral_add hA.abs hB.abs
  linarith

private lemma slice_split (μ : Measure SKSharp.LongList) [SFinite μ]
    (ν : Measure Level) [SFinite ν]
    (c RP RQ F : SKSharp.LongList → Level → ℝ) (a : ℝ)
    (hP : Integrable (Function.uncurry fun z y => c z y * RP z y) (μ.prod ν))
    (hQ : Integrable (Function.uncurry fun z y => c z y * RQ z y) (μ.prod ν))
    (hF : ∀ᵐ z ∂μ, ∀ᵐ y ∂ν, F z y = c z y * (RP z y + a * RQ z y)) :
    ∀ᵐ z ∂μ, ∫ y, F z y ∂ν = (∫ y, c z y * RP z y ∂ν) + a * ∫ y, c z y * RQ z y ∂ν := by
  filter_upwards [hF, hP.prod_right_ae, hQ.prod_right_ae] with z hz hzP hzQ
  have hzP' : Integrable (fun y => c z y * RP z y) ν := hzP
  have hzQ' : Integrable (fun y => c z y * RQ z y) ν := hzQ
  have h1 : (fun y => F z y) =ᵐ[ν] (fun y => c z y * RP z y + a * (c z y * RQ z y)) := by
    filter_upwards [hz] with y hy
    rw [hy]
    ring
  rw [integral_congr_ae h1, integral_add hzP' (hzQ'.const_mul a), integral_const_mul]

public theorem SpineReducedPrice : SKSharp.Long.Spine.ReducedPriceStatement := by
  unfold SKSharp.Long.Spine.ReducedPriceStatement
  intro d t hd _hband hReg hW hWin hPr b h hh r hr hold s
  have : IsFiniteMeasure (SKSharp.Long.Spine.law d s) := (hd.bounds s).1
  have : IsFiniteMeasure (freeMeasure d.D) := by
    unfold freeMeasure
    infer_instance
  have hReg' := hReg
  unfold SKSharp.Long.Spine.Regular at hReg'
  obtain ⟨hR1, _⟩ := hReg'
  filter_upwards [hWin b h hh r hr hold, hPr b h hh r hr hold s] with u hwin hpr
  obtain ⟨w, v, a, hw, hv, ha, hid⟩ := hpr
  obtain ⟨P, hPv, hPw⟩ := hW s b w hw
  obtain ⟨Q, hQv, hQw⟩ := hW s b v hv
  obtain ⟨hJP, hAP⟩ := hPw false _ hwin
  obtain ⟨hJQ, hBQ⟩ := hQw true _ hwin
  obtain ⟨hAint, hAbd⟩ := hAP
  obtain ⟨hBint, hBbd⟩ := hBQ
  have hid' := hid P Q hPv hQv
  have hsl : ∀ z, SKSharp.Long.Spine.slice d b h r u SKSharp.Long.Spine.Stage.reduced z
      = ∫ y, SKSharp.Long.Spine.integrand d b h r u SKSharp.Long.Spine.Stage.reduced z y
          ∂freeMeasure d.D := by
    intro z
    simp [SKSharp.Long.Spine.slice, hold]
  have hAE := slice_split (SKSharp.Long.Spine.law d s) (freeMeasure d.D)
    (SKSharp.Long.Spine.weight d b h r u)
    (SKSharp.Long.Spine.response d P false) (SKSharp.Long.Spine.response d Q true)
    (fun z y => SKSharp.Long.Spine.integrand d b h r u SKSharp.Long.Spine.Stage.reduced z y)
    a hJP hJQ hid'
  have hae : ∀ᵐ z ∂(SKSharp.Long.Spine.law d s),
      SKSharp.Long.Spine.slice d b h r u SKSharp.Long.Spine.Stage.reduced z
      = (∫ y, SKSharp.Long.Spine.weight d b h r u z y * SKSharp.Long.Spine.response d P false z y
            ∂freeMeasure d.D)
        + a * ∫ y, SKSharp.Long.Spine.weight d b h r u z y
            * SKSharp.Long.Spine.response d Q true z y ∂freeMeasure d.D := by
    filter_upwards [hAE] with z hz
    rw [hsl z]
    exact hz
  have hIntS := (hR1 b h hh r hr SKSharp.Long.Spine.Stage.reduced).2.2.1 u s
  unfold SKSharp.Long.Paid
  refine ⟨hIntS, ?_⟩
  have hfin := paid_of_split (SKSharp.Long.Spine.law d s)
    (fun z => SKSharp.Long.Spine.slice d b h r u SKSharp.Long.Spine.Stage.reduced z)
    (fun z => ∫ y, SKSharp.Long.Spine.weight d b h r u z y * SKSharp.Long.Spine.response d P false z y
        ∂freeMeasure d.D)
    (fun z => ∫ y, SKSharp.Long.Spine.weight d b h r u z y * SKSharp.Long.Spine.response d Q true z y
        ∂freeMeasure d.D)
    a _ ha hae hAint hBint hAbd hBbd
  have e : (3*t^2*SKSharp.Long.Spine.amplitude d b/d.M) + (3*t^2*SKSharp.Long.Spine.amplitude d b/d.M)
      = 6*t^2*SKSharp.Long.Spine.amplitude d b/d.M := by ring
  linarith

end SKSharp.Long.Proofs
