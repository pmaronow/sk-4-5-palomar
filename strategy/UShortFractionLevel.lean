module
public import UShortActualDerivative
public import KSitesLinearPhysical

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Heat

def fractionalClock (p q θ : Level) : Level :=
  ⟨(1-(θ:ℝ))*(p:ℝ)+(θ:ℝ)*(q:ℝ), ⟨by
    positivity [p.property.1,q.property.1,θ.property.1,sub_nonneg.mpr θ.property.2],
    by
      have h₁ := mul_le_mul_of_nonneg_left p.property.2 (sub_nonneg.mpr θ.property.2)
      have h₂ := mul_le_mul_of_nonneg_left q.property.2 θ.property.1
      linarith only [h₁,h₂]⟩⟩

theorem fractionalClock_mem {p q : Level} (hpq : p ≤ q) (θ : Level) :
    fractionalClock p q θ ∈ Icc p q := by
  change (p:ℝ) ≤ (1-(θ:ℝ))*p+θ*q ∧ (1-(θ:ℝ))*p+θ*q ≤ (q:ℝ)
  have h : (p:ℝ) ≤ q := hpq
  have h₁ := mul_le_mul_of_nonneg_left h θ.property.1
  have h₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr θ.property.2)
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

def fractionalLevel (D : Trial) (clock : VarianceClockGeometry D) (p q θ : Level) : Level :=
  (trialClockEquiv D clock).symm (fractionalClock (varianceMap D p) (varianceMap D q) θ)

theorem fractionalLevel_clock (D : Trial) (clock : VarianceClockGeometry D) (p q θ : Level) :
    varianceMap D (fractionalLevel D clock p q θ) =
      fractionalClock (varianceMap D p) (varianceMap D q) θ :=
  Sites.varianceMap_trialClockEquiv_symm D clock _

theorem fractionalLevel_mem (D : Trial) (clock : VarianceClockGeometry D)
    {p q : Level} (hpq : p ≤ q) (θ : Level) :
    fractionalLevel D clock p q θ ∈ Icc p q := by
  have hm : StrictMono (varianceMap D) := clock.2.2.2.2.1
  have hi := fractionalClock_mem (hm.monotone hpq) θ
  exact ⟨hm.le_iff_le.mp (by rw [fractionalLevel_clock]; exact hi.1),
    hm.le_iff_le.mp (by rw [fractionalLevel_clock]; exact hi.2)⟩

theorem fractionalLevel_measurable {T : Type*} [MeasurableSpace T] (D : Trial)
    (clock : VarianceClockGeometry D) {p q θ : T → Level}
    (hp : Measurable p) (hq : Measurable q) (hθ : Measurable θ) :
    Measurable (fun z => fractionalLevel D clock (p z) (q z) (θ z)) := by
  have hφ := (varianceMap_continuous clock).measurable
  have hΘ : Measurable (fun z => (θ z:ℝ)) := measurable_subtype_coe.comp hθ
  have hP : Measurable (fun z => (varianceMap D (p z):ℝ)) := measurable_subtype_coe.comp (hφ.comp hp)
  have hQ : Measurable (fun z => (varianceMap D (q z):ℝ)) := measurable_subtype_coe.comp (hφ.comp hq)
  apply (trialClockEquiv D clock).symm.continuous.measurable.comp
  exact (((measurable_const.sub hΘ).mul hP).add (hΘ.mul hQ)).subtype_mk

end
end SKSharp.UpperFlank
