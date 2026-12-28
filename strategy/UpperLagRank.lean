module
public import UpperLag
public import UPairBaseRank

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open UpperFlank MeanBinTailsDeps

def meshQuantile (π : ProbabilityMeasure Level) (z : ℝ) : Level :=
  restrictedQuantile (π : Measure Level) (min z 1)

theorem meshQuantile_mono (π : ProbabilityMeasure Level) : Monotone (meshQuantile π) := by
  intro z y h
  have hh (t : ℝ) : min t 1 ∈ Iic ((π : Measure Level).real univ) := by
    rw [probReal_univ]
    exact min_le_right _ _
  exact quantile_monoOn (hh z) (hh y) (min_le_min h le_rfl)

def meshPast (π : ProbabilityMeasure Level) (u : ℝ) (q : Level) : Level :=
  meshQuantile π (retainedRank (π : Measure Level) q-u)

variable {π : ProbabilityMeasure Level} {K u : ℝ}

theorem meshPast_measurable (hK : 0 ≤ K) (hπ : (π : Measure Level) ≤ ENNReal.ofReal K • levelLength)
    (u : ℝ) : Measurable (meshPast π u) :=
  (meshQuantile_mono π).measurable.comp ((retainedRank_measurable hK hπ).sub_const u)

theorem meshPast_le {p q : Level} (hpq : p ≤ q)
    (hgap : (π : Measure Level).real (Ioc p q) ≤ u) : meshPast π u q ≤ p := by
  let Q : Measure Level := π
  have ht : min (retainedRank Q q-u) 1 ≤ Q.real univ := by
    have : IsProbabilityMeasure Q := by unfold Q; infer_instance
    rw [probReal_univ]
    exact min_le_right _ _
  have he : retainedRank Q q - below Q p = Q.real (Ioc p q) :=
    below_interval (ζ := Q) p q hpq
  exact (restrictedQuantile_le_iff Q ht p.prop).mpr
    ((min_le_left _ _).trans (sub_le_comm.mp (he.trans_le hgap)))

theorem meshPast_increment {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hK : 0 ≤ K) (hπ : (π : Measure Level) ≤ ENNReal.ofReal K • levelLength)
    (hu : 0 < u) (j : ℕ) :
    (∫ ω, (∫ q, ‖x D q ω - x D (meshPast π u q) ω‖^2 ∂(π : Measure Level))^(j+2) ∂law D) ≤
      (u*(16*((j:ℝ)+2)))^(j+2) := by
  let P : Measure Level := π
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  let f (q : Level) (ω : Point D) := ‖x D q ω - x D (meshPast π u q) ω‖^2
  have he (ω : Point D) : (∫ q, f q ω ∂P) =
      ∫ z in (0:ℝ)..1, ‖x D (meshQuantile π z) ω - x D (meshQuantile π (z-u)) ω‖^2 := by
    have hrev : (volume.restrict (Ioo (0:ℝ) 1)).map (restrictedQuantile P) = P :=
      map_restrict_eq P 1 (by simp)
    have hX : Measurable (fun q => x D q ω) := (xCont hN hρ ω).measurable
    have hf : Measurable (fun q => f q ω) :=
      (hX.sub (hX.comp (meshPast_measurable hK hπ u))).norm.pow_const 2
    rw [intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← hrev,integral_map (measurable_restrictedQuantile P).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
    have hz' : z ∈ Icc 0 (P.real univ) := by rw [probReal_univ]; exact ⟨hz.1.le,hz.2.le⟩
    have h₁ : meshQuantile π z = restrictedQuantile P z := by
      unfold meshQuantile
      rw [min_eq_left hz.2.le]
    have h₂ : meshPast π u (restrictedQuantile P z) = meshQuantile π (z-u) := by
      have heq : retainedRank P (restrictedQuantile P z) = z := quantile_below hK hπ hz'
      change meshQuantile π (retainedRank P (restrictedQuantile P z)-u) = _
      rw [heq]
    dsimp only [f]
    rw [h₁,h₂]
  have h := rankLag_moment hN hρ (meshQuantile_mono π) hu j
  simp_rw [← he,div_pow] at h
  rw [integral_div,div_le_iff₀ (pow_pos hu _),mul_comm] at h
  rw [mul_pow]
  exact h

end
end SKSharp.Path
