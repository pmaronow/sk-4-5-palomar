module
public import LowerBootstrap
public import LowerScaledWindows

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper
open scoped Topology ENNReal

namespace SKSharp.LowerTruncation
noncomputable section
open SKSharp.Path

theorem parameter_small_multiple {A : ℝ} {p : ℕ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, A*(parameter n)^p ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => A*(parameter n)^p) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := A)).mul (parameter_tendsto.pow p)
    simpa only [zero_pow hp.ne',mul_zero] using h
  exact (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)).mono fun _ h => h.le

theorem first_score_scale {t A : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {k p : ℕ}
    (hk : k+2 = 32*p) (hA : A*t^(k+2) ≤ 1) :
    A*t^(61*(k+2)) ≤ t^(32*p)*(t^29)^(2*(k+2)) := by
  calc
    _ = (A*t^(k+2))*t^(60*(k+2)) := by rw [mul_assoc,← pow_add]; congr 2; omega
    _ ≤ t^(60*(k+2)) := mul_le_of_le_one_left (pow_nonneg ht.le _) hA
    _ ≤ t^(59*(k+2)) := pow_le_pow_of_le_one ht.le ht₁ (by omega)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem second_score_scale {t A : ℝ} (ht : 0 < t) (p : ℕ) (hA : A*t^p ≤ 1) :
    A*t^(90*p) ≤ t^(25*p)*(t^32)^(2*p) := by
  calc
    _ = (A*t^p)*t^(89*p) := by rw [mul_assoc,← pow_add]; congr 2; omega
    _ ≤ t^(89*p) := mul_le_of_le_one_left (pow_nonneg ht.le _) hA
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem two_pass_flanks {β v κ C K B₀ : ℝ} (hβ : 1 < β) (hv : v ∈ Ioo (0:ℝ) 1)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hK : 0 ≤ K) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : Trial} (_hN : D.N = n) (_hβD : D.β = β)
      (_hρ : D.ρ = radius n^2) (_hDef : defect D ≤ B₀*(radius n)^2)
      (_F : WindowGeometry D v ((parameter n)^32) κ C K),
      FlankControl D v ((parameter n)^32) ((parameter n)^32)
        (ENNReal.ofReal ((parameter n)^(25*(k+2)))) := by
  let p := k+2
  let k₀ := 32*p-2
  let B := max 5 (2/v)
  have hB : 0 ≤ B := (by norm_num : (0:ℝ) ≤ 5).trans (le_max_left _ _)
  have hpk : k₀+2 = 32*p := by dsimp [k₀,p]; omega
  obtain ⟨A₀,_hA₀,hScore₀⟩ := shifted_window_moments (zero_lt_one.trans hβ) hκ hC hK
    (by norm_num : (0:ℝ) ≤ 1) 32 le_rfl k₀
  obtain ⟨A₁,_hA₁,hScore₁⟩ := shifted_window_moments (zero_lt_one.trans hβ) hκ hC hK
    (show 0 ≤ 4*B by positivity) 3 (by decide) k
  have hV : ∀ᶠ n : ℕ in atTop, 6*(parameter n)^32 ≤ v := by
    have hh : Tendsto (fun n : ℕ => 6*(parameter n)^32) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (32:ℕ) ≠ 0),mul_zero] using
        ((tendsto_const_nhds (x := (6:ℝ))).mul (parameter_tendsto.pow 32))
    exact (hh.eventually_lt_const hv.1).mono fun _ h => h.le
  filter_upwards [eventually_ge_atTop (2:ℕ),hV,parameter_small_multiple (p:=k₀+2) (by omega) (A:=A₀),
    parameter_small_multiple (p:=p) (by dsimp [p]; omega) (A:=A₁),
    parameter_small_multiple (p:=32) (by decide) (A:=K*B₀)] with n hn hnV hn₀ hn₁ hnD
  intro D hN hβD hρ hDef F
  let t := parameter n
  let h := t^32
  have hn' : 0 < n := by omega
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have ht : 0 < t := parameter_pos hn'
  have ht₁ : t ≤ 1 := parameter_le hn'
  have hh : 0 < h := pow_pos ht 32
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos (radius_pos hn') 2
  have hM : clockMass D.N D.β D.ρ = β^2/t^192 :=
    (parameter_mass hn' hN hρ).trans (by rw [hβD])
  have hD : K*defect D ≤ h^3 := by
    refine (mul_le_mul_of_nonneg_left hDef hK).trans ?_
    rw [← parameter_pow n]
    change K*(B₀*(t^64)^2) ≤ (t^32)^3
    rw [← pow_mul,← pow_mul,← mul_assoc]
    norm_num only [Nat.reduceMul]
    rw [show (128:ℕ) = 32+96 by decide,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg ht.le _) hnD
  have F₀ : FlankControl D v h (t^29) (ENNReal.ofReal (t^(32*p))) := by
    refine flankControl_from_scores hN' hρ' hh hK hD (pow_pos ht 29) (by omega) F (p:=2*(k₀+2)) ?_
    intro d hd hd'
    have hA (s : ℝ) (_hs : s ∈ Icc (0:ℝ) (d+h)) :
        (∫ ω, (‖realPath D s ω‖^2)^(k₀+2) ∂law D) ≤ (1*d/t^32)^(k₀+2) := by
      have hP : IsProbabilityMeasure (physicalLaw D) :=
        QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
      have h := integral_mono_of_nonneg
        (μ:=law D) (f:=fun (ω : Point D) => (‖realPath D s ω‖^2)^(k₀+2))
        (.of_forall fun ω => pow_nonneg (sq_nonneg _) _) (integrable_const (1:ℝ))
        (.of_forall fun ω => pow_le_one₀ (sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (realPath_norm D s ω)))
      rw [integral_const,probReal_univ,one_smul] at h
      have h₁ : 1 ≤ 1*d/t^32 := (le_div_iff₀ hh).mpr (by simpa only [one_mul] using hd)
      exact h.trans (one_le_pow₀ h₁)
    have h₀ := hScore₀ hN' hρ' hβD hv.2.le ht ht₁ hM F d hd hd' hA
    exact h₀.trans (first_score_scale ht ht₁ hpk hn₀)
  refine flankControl_from_scores hN' hρ' hh hK hD hh (by omega) F (p:=2*p) ?_
  intro d hd hd'
  have hd₁ : d+h ≤ 1 := by linarith only [hd',hv.2,hh]
  have hA (s : ℝ) (hs : s ∈ Icc (0:ℝ) (d+h)) :
      (∫ ω, (‖realPath D s ω‖^2)^p ∂law D) ≤ (4*B*d/t^3)^p :=
    bootstrap_realPath hN' (hβD.symm ▸ hβ) hρ' hv.1 ht ht₁ hnV hd hd₁ p (by dsimp [p]; omega) F₀ s hs
  have h₁ := hScore₁ hN' hρ' hβD hv.2.le ht ht₁ hM F d hd hd' hA
  exact h₁.trans (second_score_scale ht p hn₁)

end
end SKSharp.LowerTruncation
