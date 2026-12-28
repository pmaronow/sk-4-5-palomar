module
public import Core
public import FRSB.GridMeasureIdentification
public import FourPapersCommon.ParisiMomentL1
public import Targets.TalagrandCore
public import Solution

@[expose] public section

open Filter Set SpinGlass SpinGlass.Targets
open scoped Topology

namespace SKSharp.SchemeApprox
noncomputable section

def gridIndex (n j : ℕ) : ℕ := (j+1)*n-1

def scheme (β : ℝ) (n j : ℕ) : RSBScheme (gridIndex n j+1) :=
  Paper.parisiGridRSBScheme (FRSB.parisiMinimizer β 0) (gridIndex n j)

private theorem index_succ {n : ℕ} (hn : 0 < n) (j : ℕ) :
    gridIndex n j+1 = (j+1)*n := by
  have hp : 0 < (j+1)*n := Nat.mul_pos (by omega) hn
  unfold gridIndex
  omega

private theorem index_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (gridIndex n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop j] with i hi
  have hs := index_succ hn i
  have hm : (i+1)*1 ≤ (i+1)*n := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem numerator {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc 0 1)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    ∃ b : ℕ, b ≤ n ∧ (b : ℝ) / (n : ℝ) = u := by
  obtain ⟨σ,τ,hστ⟩ := hatt
  let spinInt (x : Config n) (i : Fin n) : ℤ := if x i then 1 else -1
  let z : ℤ := ∑ i, spinInt σ i * spinInt τ i
  have hz : (z : ℝ) = (n : ℝ)*u := by
    unfold z
    push_cast
    have hsum : (∑ i, (spinInt σ i : ℝ) * (spinInt τ i : ℝ)) =
        ∑ i, spin n σ i * spin n τ i := by
      apply Finset.sum_congr rfl
      intro i _
      cases hs : σ i <;> cases ht : τ i <;> simp [spinInt, spin, hs, ht]
    rw [hsum, ← hστ, overlap, ← mul_assoc]
    rw [mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), one_mul]
  have hz0 : 0 ≤ z := by
    exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by rw [hz]; exact mul_nonneg (Nat.cast_nonneg _) hu.1)
  let b := z.toNat
  have hb : (b : ℝ) = (n : ℝ)*u := by
    have hcast : (b : ℤ) = z := Int.toNat_of_nonneg hz0
    exact (Int.cast_inj.2 hcast).trans hz
  refine ⟨b, ?_, (div_eq_iff (by positivity : (n : ℝ) ≠ 0)).2 ?_⟩
  · exact_mod_cast (show (b : ℝ) ≤ (n : ℝ) by
      rw [hb]
      exact mul_le_of_le_one_right (by positivity) hu.2)
  · simpa only [mul_comm] using hb

theorem scheme_level (β : ℝ) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc 0 1)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) (j : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ gridIndex n j+2 ∧
      (scheme β n j).q r = u ∧ (scheme β n j).q (r-1) ≤ u := by
  obtain ⟨b,hb,hbu⟩ := numerator hn hu hatt
  let r := (j+1)*b+1
  have hr0 : 1 ≤ r := by unfold r; omega
  have hr : r ≤ gridIndex n j+2 := by
    have h := Nat.mul_le_mul_left (j+1) hb
    have h' := index_succ hn j
    unfold r
    omega
  have hq : (scheme β n j).q r = u := by
    have hm : (j+1)*b ≤ gridIndex n j+1 := by
      rw [index_succ hn j]
      exact Nat.mul_le_mul_left _ hb
    change Paper.parisiGridSchemeOverlap (gridIndex n j) r = u
    rw [Paper.parisiGridSchemeOverlap, show r-1 = (j+1)*b by simp [r], min_eq_left hm,
      index_succ hn j, ← hbu]
    push_cast
    field_simp
  refine ⟨r,hr0,hr,hq,?_⟩
  rw [← hq]
  simpa only [Nat.sub_add_cancel hr0] using (scheme β n j).q_mono (r-1) (by omega)

theorem scheme_pressure {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j => parisiFunctional (scheme β n j) β 0) atTop
      (𝓝 (SKMeanBias.parisiLimit β)) := by
  have hβ0 := zero_lt_one.trans hβ
  rw [SKMeanBias.parisiLimit_eq_variational β hβ0, ← FRSB.parisiMinimizer_value β 0]
  exact (Paper.tendsto_parisiFiniteFunctional_grid β hβ0.ne' 0
    (FRSB.parisiMinimizer β 0)).comp (index_tendsto hn)

theorem scheme_cdf (β : ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j => Paper.parisiCDFDistance (FRSB.parisiMinimizer β 0)
      (Paper.parisiSchemeMeasure (scheme β n j))) atTop (𝓝 0) := by
  simp_rw [scheme, FRSB.parisiSchemeMeasure_grid_eq]
  exact (Paper.tendsto_parisiCDFDistance_grid (FRSB.parisiMinimizer β 0)).comp (index_tendsto hn)

theorem scheme_gamma {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : u ∈ Icc 0 1) :
    Tendsto (fun j => FRSB.Gamma β (Paper.parisiSchemeMeasure (scheme β n j)) u) atTop
      (𝓝 (FRSB.Gamma β (FRSB.parisiMinimizer β 0) u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim := (scheme_cdf β hn).const_mul (FourPapersCommon.parisiMomentL1Constant β)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (eventually_lt_nhds hε)] with j hj
  rw [dist_eq_norm, norm_sub_rev, FRSB.Gamma_eq_selectedSecondMoment β hβ.ne',
    FRSB.Gamma_eq_selectedSecondMoment β hβ.ne']
  exact (FourPapersCommon.selectedParisiSecondMoment_CDF_L1_bound β 0 hβ.ne'
    (FRSB.parisiMinimizer β 0) (Paper.parisiSchemeMeasure (scheme β n j)) u hu).trans_lt hj

end
end SKSharp.SchemeApprox
