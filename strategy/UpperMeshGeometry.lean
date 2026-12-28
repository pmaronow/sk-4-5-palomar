module
public import UpperLagScale

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerDensity

structure MeshGeometry (D : Trial) (v t : ℝ) : Prop where
  small : t^19 ≤ t^2/2
  wide : 2*t^2 ≤ v
  top : v ≤ 1
  mass : 432/t^14 ≤ clockMass D.N D.β D.ρ * (t^19 * (t^4)^2)
  density : ∃ K : ℝ, 0 ≤ K ∧ freeMeasure D ≤ ENNReal.ofReal K • levelLength
  cost : defect D ≤ t^8
  lower : ∀ a b : Level, (b:ℝ) ≤ v-t^2 → (b:ℝ)-a = t^2/2 →
    4*t^4 ≤ (freeMeasure D).real (Ioc a b)
  upper : ∀ a b : Level, (b:ℝ) ≤ v-t^2 → (b:ℝ)-a = t^19 →
    (freeMeasure D).real (Ioc a b) ≤ t^18

namespace MeshGeometry

variable {D : Trial} {v t : ℝ} (G : MeshGeometry D v t) (ht : 0 < t)
include G ht

theorem elapsed {a b : Level} (hb : t^2 ≤ (b:ℝ)) (hab : t^19 ≤ (b:ℝ)-a) :
    432/t^14 ≤ elapsedClock D a b := by
  let c : Level := ⟨t^2/2,⟨by positivity,by linarith only [hb,b.prop.2]⟩⟩
  have hc : 4*t^4 ≤ (freeMeasure D).real (Ioc 0 c) :=
    G.lower _ _ (by change t^2/2 ≤ _; linarith only [G.wide,sq_nonneg t])
      (by change t^2/2-0 = _; ring)
  have hFin : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have h0c : (0:Level) ≤ c := c.prop.1
  have he : (freeMeasure D).real (Ioc 0 c) = cdf D c - cdf D (0:Level) := nativeStreaming_free_real_Ioc D.profile.val D.s hFin D.profile.property 0 c h0c
  rw [he] at hc
  have hlow : t^4 ≤ cdf D c := by
    change 4*t^4 ≤ cdf D c - cdf D (0:Level) at hc
    linarith only [hc,show 0 ≤ cdf D (0:Level) from Paper.parisiCDF_nonneg _ _,show 0 ≤ t^4 by positivity]
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by
    apply le_of_not_gt
    intro hn
    exact (not_lt.mpr G.mass) ((mul_nonpos_of_nonpos_of_nonneg hn.le (by positivity)).trans_lt (by positivity))
  have h₀ : (a:ℝ) ≤ (b:ℝ)-t^19 := by linarith only [hab]
  have h₁ : (b:ℝ)-t^19 ≤ b := sub_le_self _ (by positivity)
  have h := intervalIntegral.integral_mono_on (μ := volume) h₁
    (intervalIntegrable_const (c := (t^4)^2)) hm.intervalIntegrable (by
      intro z hz
      apply pow_le_pow_left₀ (by positivity)
      exact hlow.trans (Paper.parisiCDF_monotone _ (show (c:ℝ) ≤ z by
        change t^2/2 ≤ z
        linarith only [hz.1,hb,G.small])))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at h
  exact G.mass.trans (mul_le_mul_of_nonneg_left (h.trans
    (intervalIntegral.integral_mono_interval h₀ h₁ le_rfl
      (.of_forall fun _ => sq_nonneg _) hm.intervalIntegrable)) hM)

theorem tent {d : ℝ} (hd : t^2 ≤ d) (hd' : d+t^2 ≤ v-t^2) :
    0 < tentMass (freeMeasure D) d (t^2) ∧
    ∀ q, tentWeight (freeMeasure D) d (t^2) q ≤ 1/t^4 := by
  have := G.top
  have hs : 0 < t^2 := by positivity
  let a : Level := ⟨d+t^2/4,⟨by linarith,by linarith⟩⟩
  let b : Level := ⟨d+3*t^2/4,⟨by linarith,by linarith⟩⟩
  let μ := freeMeasure D
  have : IsFiniteMeasure μ := by unfold μ freeMeasure; infer_instance
  have hμ : 4*t^4 ≤ μ.real (Ioc a b) := G.lower a b
    (by dsimp [b]; linarith only [hd',hs]) (by dsimp [a,b]; ring)
  have hi : Integrable (fun q : Level => LowerDensity.tent d (t^2) q) μ :=
    Integrable.of_bound ((tent_cont d (t^2)).comp continuous_subtype_val).aestronglyMeasurable (t^2/2)
      (.of_forall fun q => by rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]; exact tent_le hs.le _)
  have hI : ∀ q : Level, (Ioc a b).indicator (fun _ => t^2/4) q ≤ LowerDensity.tent d (t^2) q := by
    intro q
    by_cases hq : q ∈ Ioc a b
    · rw [indicator_of_mem hq]
      have hq₁ : d+t^2/4 < q := hq.1
      have hq₂ : (q:ℝ) ≤ d+3*t^2/4 := hq.2
      exact (le_min (by linarith only [hq₁]) (by linarith only [hq₂])).trans (le_max_right _ _)
    · rw [indicator_of_notMem hq]
      exact tent_nonneg _ _ _
  have hM := integral_mono ((integrable_const (t^2/4)).indicator (s := Ioc a b) measurableSet_Ioc) hi hI
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul] at hM
  have hL : t^4*t^2 ≤ tentMass μ d (t^2) :=
    (le_of_eq (by ring : t^4*t^2 = 4*t^4*(t^2/4))).trans
      ((mul_le_mul_of_nonneg_right hμ (by positivity)).trans hM)
  have hpos : 0 < tentMass μ d (t^2) := lt_of_lt_of_le (by positivity) hL
  refine ⟨hpos,fun q => ?_⟩
  unfold tentWeight
  exact (div_le_div_of_nonneg_right ((tent_le hs.le _).trans (half_le_self hs.le)) hpos.le).trans
    ((div_le_div_of_nonneg_left hs.le (by positivity) hL).trans_eq (by field_simp))

end MeshGeometry

end
end SKSharp.Path
