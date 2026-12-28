module
public import SX.Short.Statements.MeanHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Filter
open scoped Classical
open SKSharp.UpperFlank
open SKUpper
open SKSharp.Mean (routeCap bill)

private theorem listAbs_add_le_aux {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {f g : T → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    listAbs μ (fun z => f z + g z) ≤ listAbs μ f + listAbs μ g := by
  unfold listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private theorem list_sum_bound_aux {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    (G : ι → T → ℝ) (C : ℝ) (l : List ι)
    (h : ∀ i ∈ l, Integrable (G i) μ ∧ listAbs μ (G i) ≤ C) :
    Integrable (fun z => (l.map fun i => G i z).sum) μ ∧
      listAbs μ (fun z => (l.map fun i => G i z).sum) ≤ (l.length : ℝ) * C := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp
    · simp [listAbs]
  | cons i l ih =>
    obtain ⟨hi, hbi⟩ := h i (by simp)
    obtain ⟨ht, hl⟩ := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨hi.add ht, ?_⟩
    calc listAbs μ (fun z => G i z + (l.map fun j => G j z).sum)
        ≤ listAbs μ (G i) + listAbs μ (fun z => (l.map fun j => G j z).sum) :=
          listAbs_add_le_aux hi ht
      _ ≤ C + (l.length : ℝ) * C := add_le_add hbi hl
      _ = ((l.length + 1 : ℕ) : ℝ) * C := by push_cast; ring

private theorem routeCap_nonneg_aux {s : ShortScope} {n : ℕ} (x : ShortCase s n) (u k : ℕ)
    (hM : 0 ≤ x.M) (hr : 0 ≤ x.r) : 0 ≤ routeCap x u k := by
  have hA : 0 ≤ x.A := le_trans zero_le_one x.one
  have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hst : 0 ≤ x.star := mul_nonneg hr (Real.rpow_nonneg hA _)
  unfold routeCap bill
  refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hk (Real.rpow_nonneg hA _)) hM)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) (pow_nonneg hr 12)) hst
  · exact mul_nonneg (mul_nonneg (by positivity) hst)
      (mul_nonneg (by norm_num) (mul_nonneg hk (sq_nonneg _)))

public theorem MeanSum : SKSharp.Mean.SumStatement := by
  intro _hPhys s n x f a c ha hae u k hsmall hmix
  obtain ⟨hlen, -⟩ := hsmall
  have ha34 := Finset.mem_Icc.mp ha

  have hN : (x.D.N : ℝ) = (f.m : ℝ) + 1 := by
    rw [f.size, Nat.cast_add, Nat.cast_one]
  have hN1 : (1:ℝ) ≤ (x.D.N : ℝ) := by
    rw [hN]
    have : (0:ℝ) ≤ (f.m : ℝ) := Nat.cast_nonneg _
    linarith
  have hNpos : (0:ℝ) < (x.D.N : ℝ) := by linarith
  have hNnat : 0 < x.D.N := by
    rw [f.size]
    exact Nat.succ_pos _
  have hρ0 : 0 < x.D.ρ := f.ht.1
  have hρ1 : x.D.ρ < 1 := f.ht.2
  have hβ : x.D.β = s.β := by
    obtain ⟨_, h, _, _⟩ := x.time
    exact h

  have hα0 : 0 ≤ f.Q.alpha ∧ f.Q.alpha ≤ x.D.β ^ 2 := by
    rw [SKSharp.Heat.CompactRow.ofTrial_alpha x.D f.hm f.size f.ht f.hc]
    unfold incidentVariance oldTime
    constructor
    · refine div_nonneg ?_ hNpos.le
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    · rw [div_le_iff₀ hNpos]
      have h1 : (1 - x.D.ρ) * ((x.D.N : ℝ) - 1) ≤ (x.D.N : ℝ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg x.D.β)
      nlinarith [h2]

  have hK0 : 0 ≤ (f.Q.alpha / 2) ^ a / (a.factorial : ℝ) :=
    div_nonneg (pow_nonneg (div_nonneg hα0.1 (by norm_num)) _) (Nat.cast_nonneg _)
  have hK1 : (f.Q.alpha / 2) ^ a / (a.factorial : ℝ) ≤ (1 + x.D.β ^ 2) ^ 4 := by
    have hfac : (1:ℝ) ≤ (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
    have hb0 : 0 ≤ f.Q.alpha / 2 := div_nonneg hα0.1 (by norm_num)
    have hb1 : f.Q.alpha / 2 ≤ 1 + x.D.β ^ 2 := by linarith [hα0.2, sq_nonneg x.D.β]
    have hone : (1:ℝ) ≤ 1 + x.D.β ^ 2 := by linarith [sq_nonneg x.D.β]
    have hp : (f.Q.alpha / 2) ^ a ≤ (1 + x.D.β ^ 2) ^ 4 :=
      (pow_le_pow_left₀ hb0 hb1 a).trans (pow_le_pow_right₀ hone ha34.2)
    exact (div_le_self (pow_nonneg hb0 _) hfac).trans hp

  have hr : 0 ≤ x.r := (SKSharp.radius_pos hNnat).le
  have hM : 0 ≤ x.M := by
    show 0 ≤ (x.D.N : ℝ) * (x.D.β ^ 2 * x.D.ρ)
    exact mul_nonneg hNpos.le (mul_nonneg (sq_nonneg _) hρ0.le)
  have hrc : 0 ≤ routeCap x u k := routeCap_nonneg_aux x u k hM hr

  have hL : ∀ V ∈ c.rs,
      Integrable (fun p => if c.mixed V then Mean.term f c V p else 0) x.η₀ ∧
      listAbs x.η₀ (fun p => if c.mixed V then Mean.term f c V p else 0) ≤ routeCap x u k := by
    intro V _
    by_cases hv : c.mixed V
    · obtain ⟨h1, h2⟩ := hmix V hv
      simp only [hv, ↓reduceIte]
      exact ⟨h1, h2⟩
    · simp only [hv, ↓reduceIte]
      refine ⟨by simp, ?_⟩
      unfold listAbs
      simpa using hrc
  have hS := list_sum_bound_aux (μ := x.η₀)
    (fun V p => if c.mixed V then Mean.term f c V p else 0) (routeCap x u k) c.rs hL
  have hlen' : (c.rs.length : ℝ) ≤ (2:ℝ) ^ u := by exact_mod_cast hlen
  have hSb : listAbs x.η₀
      (fun z => (c.rs.map fun V => if c.mixed V then Mean.term f c V z else 0).sum)
      ≤ (2:ℝ) ^ u * routeCap x u k :=
    hS.2.trans (mul_le_mul_of_nonneg_right hlen' hrc)
  have hT : Integrable (Mean.table f c) x.η₀ := by
    have := hS.1.const_mul ((f.Q.alpha / 2) ^ a / (a.factorial : ℝ))
    exact this
  have hTabs : listAbs x.η₀ (Mean.table f c) ≤
      (1 + x.D.β ^ 2) ^ 4 * ((2:ℝ) ^ u * routeCap x u k) := by
    have e : listAbs x.η₀ (Mean.table f c) =
        ((f.Q.alpha / 2) ^ a / (a.factorial : ℝ)) *
          listAbs x.η₀
            (fun z => (c.rs.map fun V => if c.mixed V then Mean.term f c V z else 0).sum) := by
      unfold listAbs
      rw [← integral_const_mul]
      congr 1
      funext z
      simp only [Mean.table, abs_mul, abs_of_nonneg hK0]
    rw [e]
    exact mul_le_mul hK1 hSb (listAbs_nonneg _ _) (by positivity)

  have habs : listAbs x.η₀ (f.meanHigh a) = listAbs x.η₀ (Mean.table f c) := by
    unfold listAbs
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    simp only [hz]
  unfold SKSharp.ShortBill
  refine ⟨hT.congr hae.symm, ?_⟩
  rw [habs]
  unfold Mean.tableCap
  rw [hβ] at hTabs
  rw [mul_assoc]
  exact hTabs

end SKSharp.Short.Proofs
