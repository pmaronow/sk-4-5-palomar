module
public import EnergyThermalUpperHistoryCover
public import EnergyThermalUpperBudgetAt
public import EnergyThermalUpperScale

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Spine SKSharp.UpperFlank SKSharp.BudgetScale
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem short_weighted_order {D₀ : ℝ} (_hD₀ : 0 ≤ D₀) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d k : ℕ, k ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
      max ((20*k:ℕ):ℝ) 16 ≤ (root n)⁻¹ := by
  let C := max 16 (20*(J:ℝ)*D₀)
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 16).trans (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_to_root hC 1] with n hn h d k hk hd
  have hℓ := ell_ge_one hn
  have hk' : (k:ℝ) ≤ (J:ℝ)*((d:ℝ)+1) := by exact_mod_cast hk
  have hk'' : (k:ℝ) ≤ (J:ℝ)*(D₀*(ell n)^(1/3:ℝ)) :=
    hk'.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  have hℓ' : (ell n)^(1/3:ℝ) ≤ ell n := (Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)).trans_eq (Real.rpow_one _)
  have h' : C*ell n ≤ (root n)⁻¹ := by simpa only [pow_one] using h
  refine (max_le ?_ ?_).trans h'
  · push_cast
    refine (mul_le_mul_of_nonneg_left hk'' (by norm_num)).trans_eq
      (show 20*((J:ℝ)*(D₀*(ell n)^(1/3:ℝ)))=(20*(J:ℝ)*D₀)*(ell n)^(1/3:ℝ) by ring) |>.trans ?_
    exact mul_le_mul (le_max_right _ _) hℓ' (Real.rpow_nonneg (zero_le_one.trans hℓ) _) (zero_le_one.trans hC)
  · exact (le_max_left _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hC) hℓ)

theorem short_closedBand_enclosure {D : Trial} {ν : Measure Level}
    {top A v : ℝ} (hν : ν ≠ 0) (hcdf : Continuous (fun q : Level => cdf D q))
    (hS : ∀ᵐ p ∂ν, p ∈ closedBand D top A v) :
    ∃ a b : Level, a ≤ b ∧ BandCell D top A v a b ∧ ∀ᵐ p ∂ν, p ∈ Icc a b := by
  let a := sInf ν.support
  let b := sSup ν.support
  have hC : IsCompact ν.support := isCompact_univ.of_isClosed_subset ν.isClosed_support (subset_univ _)
  have hNon := Measure.nonempty_support hν
  have hA := hC.isLeast_sInf hNon
  have hB := hC.isGreatest_sSup hNon
  have hSub := Measure.support_subset_of_isClosed (closedBand_closed hcdf) hS
  exact ⟨a,b,hA.2 hB.1,⟨(hSub hA.1).1.1,(hSub hB.1).1.2,(hSub hB.1).2⟩,
    (show ∀ᵐ p ∂ν, p ∈ ν.support from Measure.support_mem_ae).mono (fun _ hp => ⟨hA.2 hp,hB.2 hp⟩)⟩

theorem short_history_admit {D O : Trial} {ν ζ : Measure Level} [IsFiniteMeasure ν]
    {W m top A v : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hCDF : Continuous (fun q : Level => cdf D q)) (hν : ν ≤ fineMeasure O D v)
    (hνS : ∀ᵐ p ∂ν, p ∈ closedBand D top A v) (hζ : ζ ≤ trimmedMeasure ν W m) :
    ∀ᵐ z ∂ζ, ∃ (τ : Measure Level) (a b : Level),
      τ ≤ fineMeasure O D v ∧ (∀ᵐ y ∂τ, y ∈ Icc a b) ∧
      (b:ℝ)-(a:ℝ) ≤ W ∧ BandCell D top A v a b ∧ 2*m < τ.real univ ∧ z ∈ trimmedCore τ m := by
  filter_upwards [ae_mono hζ (trimmedMeasure_kept ν W m)] with z hz
  obtain ⟨a,_,ha⟩ := trimCell_of_kept hW hm hCDF hνS hz
  exact ⟨cellLaw ν W a.index,a.a,a.b,(cellLaw_le ν W a.index).trans hν,a.support,a.length,a.band,a.mass,ha⟩

theorem short_marginal_enlarge {T : Type*} [MeasurableSpace T] {χ : Measure T} {p : T → ℝ} {K L : ℝ}
    (h : Delay.Marginal χ p K) (hKL : K ≤ L) : Delay.Marginal χ p L := by
  refine ⟨h.measurable,h.mass,h.bound.trans hKL,h.dominates.trans ?_⟩
  intro s
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKL) bot_le

theorem short_weighted_cutoff_position (D : Trial) {C v u Δ : ℝ} (hC : 0 < C)
    (_hu : 0 < u) (hKu : 3*C*u ≤ v) (hΔ : Δ ≤ u)
    (hCDF : ∀ x ∈ Icc (0:ℝ) 1, cdf D x ≤ C*(x+Δ))
    (p : Level) (hp : v ≤ cdf D p) :
    2*u ≤ (p:ℝ) := by
  by_contra! h
  have ht := hCDF p p.property
  have hu' := mul_le_mul_of_nonneg_left hΔ hC.le
  have ht' := mul_lt_mul_of_pos_left h hC
  nlinarith only [hKu,hp,ht,hu',ht']

end
end SKSharp.Energy
