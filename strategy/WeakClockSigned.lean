module
public import WeakClockTransport
public import EnergySignedSpread
public import LowerSupport

@[expose] public section

open Set MeasureTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.WeakClock
noncomputable section

set_option maxHeartbeats 800000
variable {D : Trial} {p q : Level}

open Energy

theorem signed_atomless {β : ℝ} (hβ : 1<β) {J : Core β} {n : ℕ} {l : Fin n → ℝ}
    {B M L δ R : ℝ} (d : Design D J l B M L δ R)
    {v : Fin n → Bool} (hv : Formula D.profile (J.spreadCDF D.s R) l L δ v) (q : Level) :
    freeMeasure D {q}=0 := by
  obtain ⟨K,_,h⟩ := signed_spread_measure_bounds hβ J
  have hs := (h d hv).2 {(q:ℝ)}
  have hm : (Subtype.val : Level → ℝ) ⁻¹' {(q:ℝ)} = {q} :=
    Set.ext fun _ => Subtype.val_injective.eq_iff
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),hm] at hs
  have ht : spreadVolume J.q R {(q:ℝ)} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton _)
  simpa only [Measure.add_apply,Measure.smul_apply,ht,measure_singleton,smul_zero,add_zero,
    nonpos_iff_eq_zero] using hs

theorem signed {β : ℝ} (hβ : 1<β) {J : Core β} {n : ℕ} {l : Fin n → ℝ}
    {B M L δ R : ℝ} (d : Design D J l B M L δ R)
    {v : Fin n → Bool} (hv : Formula D.profile (J.spreadCDF D.s R) l L δ v)
    (hN : 2≤D.N) (hρ : D.ρ∈Ioc (0:ℝ) (1/2)) :
    WeakClock D ∧ (∀ q, freeMeasure D {q}=0) ∧ VarianceClockMassTransport D := by
  have hd : VarianceMapDomain D := ⟨hρ.1,fun h => J.top.2.not_ge (LowerDensity.signed_support_top d hv h)⟩
  have h := of_domain hd hN hρ.2
  have ha := signed_atomless hβ d hv
  exact ⟨h,ha,h.transport ha⟩

end
end SKSharp.WeakClock
