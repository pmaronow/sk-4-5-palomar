module
public import EnergyThermalGeometry
public import ShortThermalTrace
public import QuantitativeFollowup.FoundationContinuousDerivative

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def overlapSlope (D : Trial) (q : Level) : ℝ :=
  vectorMeanOverlapDerivative (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

theorem overlapSlope_eq (D : Trial) (q : Level) :
    overlapSlope D q = clockMass D.N D.β D.ρ * meanHessianSquare D q := by
  rw [meanHessianSquare_eq]
  unfold overlapSlope vectorMeanOverlapDerivative clockMass fieldSpeed oldTime
  have hn : (D.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.positiveSize; omega)
  field_simp [hn]
  ring

theorem overlapSlope_le_on_support (D : Trial) (ht : 0 < D.ρ)
    (hAtom : ∀ q, freeMeasure D {q} = 0) {B : ℝ}
    (hLip : ∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D,
      |expectedSelfOverlap D q-expectedSelfOverlap D p| ≤ B*|(q:ℝ)-(p:ℝ)|)
    {q : Level} (hq : q ∈ freeSupport D) : overlapSlope D q ≤ B := by
  let ν := freeMeasure D
  let A := freeSupport D \ {q}
  have hclosure : q ∈ closure A := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let ball := Metric.ball q ε
    have hpos : 0 < ν ball := (ν.mem_support_iff_forall q).mp hq _ (Metric.ball_mem_nhds q hε)
    have hnonzero : ν.restrict ball ≠ 0 := by
      rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact hpos.ne'
    have : NeBot (ae (ν.restrict ball)) := ae_neBot.mpr hnonzero
    have hsupp : ∀ᵐ r ∂ν, r ∈ freeSupport D := ν.support_mem_ae
    have hgood : ∀ᵐ r ∂ν, r ∈ A := hsupp.and (ae_iff.mpr (by simpa using hAtom q))
    obtain ⟨r, hrb, hr⟩ := ((ae_restrict_mem (μ := ν) (s := ball) Metric.isOpen_ball.measurableSet).and
      (hgood.filter_mono (ae_mono Measure.restrict_le_self))).exists
    exact ⟨r, hr, by simpa only [dist_comm] using (show dist r q < ε from hrb)⟩
  let Ar := (fun r : Level => (r:ℝ)) '' A
  have hcont : ContinuousAt (fun r : Level => (r:ℝ)) q := continuous_subtype_val.continuousAt
  have hAr : NeBot (𝓝[Ar] (q:ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_image hcont hclosure)
  have hsub : Ar ⊆ ({(q:ℝ)} : Set ℝ)ᶜ := by
    rintro _ ⟨r,hr,rfl⟩
    exact fun he => hr.2 (Subtype.ext he)
  let F := vectorMeanOverlapPrimitive (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have ht' : oldTime D < 1 := by unfold oldTime; linarith only [ht]
  have hF (r : Level) : F r = expectedSelfOverlap D r := by
    rw [show F (r:ℝ) = vectorMeanOverlapReal (n:=D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) r from vectorMeanOverlapPrimitive_eq _ _ _ _ D.positiveBeta.ne' ht' r.property]
    unfold vectorMeanOverlapReal
    rw [projIcc_of_mem zero_le_one r.property]
    rfl
  have hd := hasDerivAt_vectorMeanOverlapPrimitive (n:=D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) (q:ℝ)
  rw [projIcc_of_mem zero_le_one q.property] at hd
  unfold overlapSlope
  apply le_of_tendsto_of_tendsto (hd.tendsto_slope.mono_left (nhdsWithin_mono _ hsub)) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨r,hr,rfl⟩ := hx
  rw [slope_def_field]
  change (F r-F q)/((r:ℝ)-q) ≤ B
  rw [hF r,hF q]
  apply le_of_abs_le
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (fun he => hr.2 (Subtype.ext he))))).mpr
    (hLip q hq r hr.1)

theorem meanHessianSquare_le_of_clock (D : Trial) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {q : Level} (hq : q ∈ freeSupport D) :
    meanHessianSquare D q ≤ 16/clockMass D.N D.β D.ρ := by
  have hM : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    positivity [D.positiveSize,D.positiveBeta,ht]
  have hL (p : Level) (hp : p ∈ freeSupport D) (r : Level) (hr : r ∈ freeSupport D) :
      |expectedSelfOverlap D r-expectedSelfOverlap D p| ≤ 16*|(r:ℝ)-(p:ℝ)| := by
    obtain ⟨_,_,_,_,hφ,_,_,hSpan,_,hSec,_,hSpeed⟩ := hClock
    have hb : |(varianceMap D r:ℝ)-(varianceMap D p:ℝ)| ≤ 4*|(r:ℝ)-(p:ℝ)| := by
      rcases lt_trichotomy p r with hh|rfl|hh
      · have hR : (p:ℝ) ≤ (r:ℝ) := hh.le
        have hV : (varianceMap D p:ℝ) ≤ (varianceMap D r:ℝ) := hφ.monotone hh.le
        rw [abs_of_nonneg (sub_nonneg.mpr hV),abs_of_nonneg (sub_nonneg.mpr hR)]
        exact (hSpan p r hh).2
      · simp
      · have hR : (r:ℝ) ≤ (p:ℝ) := hh.le
        have hV : (varianceMap D r:ℝ) ≤ (varianceMap D p:ℝ) := hφ.monotone hh.le
        rw [abs_sub_comm (varianceMap D r:ℝ) (varianceMap D p:ℝ),abs_sub_comm (r:ℝ) (p:ℝ)]
        rw [abs_of_nonneg (sub_nonneg.mpr hV),abs_of_nonneg (sub_nonneg.mpr hR)]
        exact (hSpan r p hh).2
    exact (hSec p hp r hr).trans ((mul_le_mul hSpeed hb (abs_nonneg _) (by norm_num)).trans_eq (by ring))
  have h := overlapSlope_le_on_support D ht hAtom hL hq
  rw [overlapSlope_eq] at h
  exact (le_div_iff₀ hM).mpr ((mul_comm _ _).trans_le h)

theorem meanHessianSquare_ae_le_of_clock (D : Trial) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) (hAtom : ∀ q, freeMeasure D {q} = 0) :
    ∀ᵐ q ∂freeMeasure D, meanHessianSquare D q ≤ 16/clockMass D.N D.β D.ρ := by
  have h : ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D := Measure.support_mem_ae
  exact h.mono fun _ => meanHessianSquare_le_of_clock D ht hClock hAtom

end
end SKSharp.Thermal
