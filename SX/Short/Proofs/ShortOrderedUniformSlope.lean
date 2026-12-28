module
public import SX.Short.Statements.OrderedSlope
public import PlacementCount
public import PlacementComb

@[expose] public section

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKSharp SKSharp.UpperFlank SKSharp.Heat SKSharp.Heat.Placement
open scoped Classical

private theorem lAbs_add_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g : Z → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    listAbs μ (fun z => f z + g z) ≤ listAbs μ f + listAbs μ g := by
  unfold listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (ae_of_all _ fun z => abs_add_le _ _)

private theorem lAbs_congr {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g : Z → ℝ}
    (h : f =ᵐ[μ] g) : listAbs μ f = listAbs μ g := by
  unfold listAbs
  apply integral_congr_ae
  filter_upwards [h] with z hz
  simp [hz]

private theorem lAbs_const_mul {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (c : ℝ)
    (f : Z → ℝ) : listAbs μ (fun z => c * f z) = |c| * listAbs μ f := by
  unfold listAbs
  simp only [abs_mul]
  rw [integral_const_mul]

private theorem integrable_list_sum {Z ι : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (g : ι → Z → ℝ) : ∀ L : List ι, (∀ i ∈ L, Integrable (g i) μ) →
    Integrable (fun z => (L.map fun i => g i z).sum) μ
  | [], _ => by simp
  | a :: L, h => by
    have hL : ∀ i ∈ L, Integrable (g i) μ := fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (integrable_list_sum g L hL)

private theorem listAbs_list_sum {Z ι : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (g : ι → Z → ℝ) : ∀ L : List ι, (∀ i ∈ L, Integrable (g i) μ) →
    listAbs μ (fun z => (L.map fun i => g i z).sum) ≤ (L.map fun i => listAbs μ (g i)).sum
  | [], _ => by simp [listAbs]
  | a :: L, h => by
    have hL : ∀ i ∈ L, Integrable (g i) μ := fun i hi => h i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons]
    exact (lAbs_add_le (h a (List.mem_cons_self ..)) (integrable_list_sum g L hL)).trans
      (add_le_add le_rfl (listAbs_list_sum g L hL))

private theorem ae_list_sub {Z ι : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (F G H : ι → Z → ℝ) : ∀ L : List ι, (∀ i ∈ L, ∀ᵐ z ∂μ, F i z - G i z = H i z) →
    ∀ᵐ z ∂μ, (L.map fun i => F i z).sum - (L.map fun i => G i z).sum
      = (L.map fun i => H i z).sum
  | [], _ => ae_of_all _ fun z => by simp
  | a :: L, h => by
    have hL : ∀ i ∈ L, ∀ᵐ z ∂μ, F i z - G i z = H i z :=
      fun i hi => h i (List.mem_cons_of_mem _ hi)
    filter_upwards [h a (List.mem_cons_self ..), ae_list_sub F G H L hL] with z h1 h2
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem sum_le_len {ι : Type*} (L : List ι) (φ : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ L, φ i ≤ B) : (L.map φ).sum ≤ L.length * B := by
  have := List.sum_le_length_nsmul (L.map φ) B (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i hi)
  simpa [nsmul_eq_mul] using this

private theorem alpha_le_sq {n : ℕ} (Q : CompactRow n) : Q.alpha ≤ Q.beta ^ 2 := by
  have hb : 0 ≤ Q.beta ^ 2 := sq_nonneg _
  have hm0 : 0 ≤ (n:ℝ) / ((n:ℝ) + 1) := by positivity
  have hm1 : (n:ℝ) / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h1 : Q.beta ^ 2 * ((n:ℝ) / ((n:ℝ) + 1)) ≤ Q.beta ^ 2 := mul_le_of_le_one_right hb hm1
  have h2 : Q.time * (Q.beta ^ 2 * ((n:ℝ) / ((n:ℝ) + 1))) ≤ Q.beta ^ 2 := by
    calc Q.time * (Q.beta ^ 2 * ((n:ℝ) / ((n:ℝ) + 1)))
        ≤ 1 * Q.beta ^ 2 := mul_le_mul Q.time_range.2.le h1 (mul_nonneg hb hm0) zero_le_one
      _ = Q.beta ^ 2 := one_mul _
  have e : Q.alpha = Q.time * (Q.beta ^ 2 * ((n:ℝ) / ((n:ℝ) + 1))) := by
    change (n:ℝ) * (Q.time * (Q.beta ^ 2 / ((n:ℝ) + 1))) = _
    ring
  rw [e]
  exact h2

private theorem scalar_le_sq {n : ℕ} (Q : CompactRow n) : Q.scalarRate ≤ 2 * Q.beta ^ 2 := by
  have hb : 0 ≤ Q.beta ^ 2 := sq_nonneg _
  have h1 : (1 - Q.time) * Q.beta ^ 2 ≤ Q.beta ^ 2 :=
    mul_le_of_le_one_left hb (by linarith [Q.time_range.1])
  have h2 := alpha_le_sq Q
  change (1 - Q.time) * Q.beta ^ 2 + Q.alpha ≤ 2 * Q.beta ^ 2
  linarith

private theorem c0_bounds {n : ℕ} (Q : CompactRow n) :
    0 ≤ Q.alpha / 2 * (Q.scalarRate / 2) ∧
      Q.alpha / 2 * (Q.scalarRate / 2) ≤ Q.beta ^ 4 / 2 := by
  have hA := Q.alpha_pos
  have hS := Q.scalarRate_pos
  have hA2 := alpha_le_sq Q
  have hS2 := scalar_le_sq Q
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  have hprod : Q.alpha * Q.scalarRate ≤ Q.beta ^ 2 * (2 * Q.beta ^ 2) :=
    mul_le_mul hA2 hS2 hS.le (sq_nonneg _)
  have e1 : Q.alpha / 2 * (Q.scalarRate / 2) = Q.alpha * Q.scalarRate / 4 := by ring
  have e2 : Q.beta ^ 2 * (2 * Q.beta ^ 2) = 2 * Q.beta ^ 4 := by ring
  rw [e1]
  linarith [hprod, e2]

public theorem ShortOrderedUniformSlope : SKSharp.ShortOrderedUniformSlopeStatement := by
  unfold SKSharp.ShortOrderedUniformSlopeStatement SKSharp.ShortOrderedAlong
  intro _hNorm s
  refine Filter.Eventually.of_forall fun k =>
    Filter.Eventually.of_forall fun n d _hk hGood hPanels e hRows hOne => ?_
  unfold ShortOrderedData.UniformSlope
  intro p hp

  have hlarge : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hGood.geom.large
  have hβeq : d.Q.beta = s.β := d.x.time.2.1
  have hβk : d.Q.beta ≤ (k:ℝ) := by
    rw [hβeq]
    exact hGood.geom.constants.1
  have hβ1 : 1 < d.Q.beta := by
    rw [hβeq]
    exact s.beta

  have hA1 : (1:ℝ) ≤ d.x.A := d.x.one
  have hW0 : 0 ≤ d.W k := by
    show 0 ≤ (k:ℝ) * (1 + Real.log d.x.A)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_nonneg hA1])
  have hr0 : 0 ≤ d.x.r := by
    show 0 ≤ (((d.x.D.N : ℕ) : ℝ)) ^ (-(1/5:ℝ))
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH0 : 0 ≤ d.H := by
    show 0 ≤ d.x.r * d.x.A ^ (1/250:ℝ)
    exact mul_nonneg hr0 (Real.rpow_nonneg (by linarith) _)
  have herr : 0 ≤ d.err k 1 := by
    have hprice : 0 ≤ d.price k 1 := by
      unfold ShortOrderedData.price
      simp only [↓reduceIte]
      exact mul_nonneg (mul_nonneg (pow_nonneg hW0 5) (sq_nonneg _)) (Real.sqrt_nonneg _)
    have hrest : 0 ≤ (d.W k) ^ 5 * d.H * d.x.r ^ 10 :=
      mul_nonneg (mul_nonneg (pow_nonneg hW0 5) hH0) (by positivity)
    show 0 ≤ d.price k 1 + (d.W k) ^ 5 * d.H * d.x.r ^ 10
    linarith

  have hlt : ∀ᵐ z ∂d.χ, z.2 < z.1 := by
    have h1 : ∀ᵐ z ∂d.π, z.2 < z.1 := d.pair.actual.pair.mono fun z hz => hz.1
    exact Measure.ae_smul_measure (ae_restrict_of_ae h1) _
  have hsnd : d.between Prod.snd := by
    unfold ShortOrderedData.between
    exact ⟨measurable_snd, hlt.mono fun z hz => Set.mem_Icc.2 ⟨le_rfl, hz.le⟩⟩
  have hslope := hRows _ hsnd
  have hslope_p := hRows p hp

  have hcard : ∀ R ∈ e.c.panels, e.onSlope R →
      Integrable (d.omitted e.c R {e.i} p) d.χ ∧
        listAbs d.χ (d.omitted e.c R {e.i} p) ≤ d.err k 1 := by
    intro R hR hOn
    have hsub : ({e.i} : Finset ℕ) ⊆ Finset.range 2 := by
      apply Finset.singleton_subset_iff.2
      rw [e.pool]
      simp
    have hiso : ShortOrderedData.isolates ({e.i} : Finset ℕ).card {e.i} e.c R := by
      unfold ShortOrderedData.isolates
      exact ⟨by simp, hR, hsub, Finset.singleton_nonempty _, rfl, hOn.1,
        fun h => by simp at h⟩
    have h := hPanels e.c R {e.i} hiso p hp
    rw [Finset.card_singleton] at h
    have hc : Integrable (d.omitted e.c R {e.i} p) d.χ ∧
        listAbs d.χ (d.omitted e.c R {e.i} p) ≤ d.err k 1 := h.2.2
    exact hc

  have hlist : ∀ᵐ z ∂d.χ,
      (e.c.panels.map fun R => if e.onSlope R then d.panel e.c R {e.i} Prod.snd z else 0).sum
        - (e.c.panels.map fun R => if e.onSlope R then d.panel e.c R {e.i} p z else 0).sum
        = (e.c.panels.map fun R => if e.onSlope R then d.omitted e.c R {e.i} p z else 0).sum :=
    ae_list_sub _ _ _ _ (by
      intro R hR
      by_cases hOn : e.onSlope R
      · filter_upwards [hOne R hR hOn p hp] with z hz
        simp only [hOn, ↓reduceIte, ShortOrderedData.omitted, ShortOrderedData.diff, hz,
          Pi.zero_apply, sub_zero]
      · exact ae_of_all _ fun z => by simp [hOn])

  have hae : d.slopeDiff p =ᵐ[d.χ] fun z => (d.Q.alpha / 2 * (d.Q.scalarRate / 2)) *
      (e.c.panels.map fun R => if e.onSlope R then d.omitted e.c R {e.i} p z else 0).sum := by
    filter_upwards [hslope, hslope_p, hlist] with z h1 h2 h3
    have hsd : d.slopeDiff p z = d.stamped e Prod.snd z - d.stamped e p z := by
      unfold ShortOrderedData.slopeDiff
      rw [h1, h2]
    have hst : ∀ q, d.stamped e q z = (d.Q.alpha / 2 * (d.Q.scalarRate / 2)) *
        (e.c.panels.map fun R => if e.onSlope R then d.panel e.c R {e.i} q z else 0).sum :=
      fun q => rfl
    rw [hsd, hst, hst, ← h3]
    ring

  have hgint : ∀ R ∈ e.c.panels,
      Integrable (fun z => if e.onSlope R then d.omitted e.c R {e.i} p z else 0) d.χ := by
    intro R hR
    by_cases hOn : e.onSlope R
    · simp only [hOn, ↓reduceIte]
      exact (hcard R hR hOn).1
    · simp [hOn]
  have hΦi := integrable_list_sum
    (fun R z => if e.onSlope R then d.omitted e.c R {e.i} p z else 0) e.c.panels hgint
  have hΦbound : listAbs d.χ (fun z => (e.c.panels.map fun R =>
      if e.onSlope R then d.omitted e.c R {e.i} p z else 0).sum)
      ≤ (e.c.panels.length : ℝ) * d.err k 1 := by
    refine (listAbs_list_sum
      (fun R z => if e.onSlope R then d.omitted e.c R {e.i} p z else 0) e.c.panels hgint).trans
      (sum_le_len _ _ _ ?_)
    intro R hR
    by_cases hOn : e.onSlope R
    · simp only [hOn, ↓reduceIte]
      exact (hcard R hR hOn).2
    · simp only [hOn, ↓reduceIte]
      unfold listAbs
      simp [herr]

  have hlen : (e.c.panels.length : ℝ) ≤ 614656 := by
    have h := route_count 0 e.c.slots (jointTree (![e.c.q], e.c.p))
    have hsz : (jointTree (![e.c.q], e.c.p)).size = 6 := by
      unfold jointTree
      rw [comb_size]
      simp [jointPast]
    have hlen4 : e.c.slots.length = 4 := by
      have := congrArg List.length e.order
      simpa [SKSharp.Heat.MarkedNames.marks] using this
    rw [hsz, hlen4] at h
    have h' : e.c.panels.length ≤ 614656 := by
      have h2 : e.c.panels.length ≤ (2 * (6 + 2 * 4)) ^ 4 := h
      norm_num at h2
      exact h2
    exact_mod_cast h'
  obtain ⟨hc0, hc1⟩ := c0_bounds d.Q
  have hβ4 : d.Q.beta ^ 4 ≤ (k:ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hβk 4
  have hpow : 307328 * (k:ℝ) ^ 4 ≤ (k:ℝ) ^ 10 := by
    have h6 : (307328:ℝ) ≤ (k:ℝ) ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlarge 6)
    have e10 : (k:ℝ) ^ 10 = (k:ℝ) ^ 4 * (k:ℝ) ^ 6 := by ring
    rw [e10]
    calc 307328 * (k:ℝ) ^ 4 = (k:ℝ) ^ 4 * 307328 := by ring
      _ ≤ (k:ℝ) ^ 4 * (k:ℝ) ^ 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
  unfold ShortOrderedData.Cost
  refine ⟨(hΦi.const_mul _).congr hae.symm, ?_⟩
  have hlenerr : (e.c.panels.length : ℝ) * d.err k 1 ≤ 614656 * d.err k 1 :=
    mul_le_mul_of_nonneg_right hlen herr
  calc listAbs d.χ (d.slopeDiff p)
      = |d.Q.alpha / 2 * (d.Q.scalarRate / 2)| * listAbs d.χ (fun z => (e.c.panels.map fun R =>
          if e.onSlope R then d.omitted e.c R {e.i} p z else 0).sum) := by
        rw [lAbs_congr hae, lAbs_const_mul]
    _ ≤ (d.Q.alpha / 2 * (d.Q.scalarRate / 2)) * ((e.c.panels.length : ℝ) * d.err k 1) := by
        rw [abs_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left hΦbound hc0
    _ ≤ ((k:ℝ) ^ 4 / 2) * (614656 * d.err k 1) := by
        refine mul_le_mul ?_ hlenerr (mul_nonneg (Nat.cast_nonneg _) herr) (by positivity)
        exact hc1.trans (by linarith [hβ4])
    _ = (307328 * (k:ℝ) ^ 4) * d.err k 1 := by ring
    _ ≤ (k:ℝ) ^ 10 * d.err k 1 := mul_le_mul_of_nonneg_right hpow herr

end SKSharp.Short.Proofs
