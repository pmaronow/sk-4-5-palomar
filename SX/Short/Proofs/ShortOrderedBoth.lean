module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale
open Heat.CompactShape Heat.Cubic Heat.Spine

private theorem so36_perm (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    {F : Times → ℝ} (hF : Regular F) {l l' : List ClockLevel} (h : l.Perm l') :
    ∀ σ : Times, integrateSlots ν F l σ = integrateSlots ν F l' σ := by
  induction h with
  | nil => intro σ; rfl
  | cons x _ ih =>
    intro σ
    simp only [integrateSlots]
    congr 1
    funext r
    exact ih _
  | swap x y l =>
    intro σ
    by_cases hxy : x = y
    · subst hxy; rfl
    · exact (integrateSlots_swap hF hxy l σ).symm
  | trans _ _ ih1 ih2 =>
    intro σ
    exact (ih1 σ).trans (ih2 σ)

private theorem so36_rest (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) (G : Times → ℝ) (B : ℝ) (hG : ∀ σ : Times, |G σ| ≤ B) :
    ∀ (l : List ClockLevel) (σ : Times), |integrateSlots ν G l σ| ≤ B := by
  intro l
  induction l with
  | nil => intro σ; exact hG σ
  | cons u us ih =>
    intro σ
    have hB : 0 ≤ B := (abs_nonneg _).trans (hG σ)
    have hpt : ∀ r : ClockLevel, ‖integrateSlots ν G us (Function.update σ u r)‖ ≤ B :=
      fun r => by rw [Real.norm_eq_abs]; exact ih _
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun r : ClockLevel => integrateSlots ν G us (Function.update σ u r)) (C := B)
      (ae_of_all _ hpt)
    rw [Real.norm_eq_abs] at h
    simp only [integrateSlots]
    exact h.trans (mul_le_of_le_one_right hB hν)

private theorem so36_change (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) (F : Times → ℝ) (hF : Regular F) (S : List ClockLevel)
    {u v : ClockLevel} (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) (B : ℝ)
    (hB : ∀ σ : Times, |integrateSlots ν F [u, v] σ| ≤ B) :
    |integrateSlots ν F S id| ≤ B := by
  have hv' : v ∈ S.erase u := (List.mem_erase_of_ne huv.symm).mpr hv
  have h1 : S.Perm (u :: S.erase u) := List.perm_cons_erase hu
  have h2 : (S.erase u).Perm (v :: (S.erase u).erase v) := List.perm_cons_erase hv'
  have h3 : (u :: v :: (S.erase u).erase v).Perm ((S.erase u).erase v ++ [u, v]) := by
    simpa only [List.cons_append, List.nil_append] using
      (List.perm_append_comm (l₁ := [u, v]) (l₂ := (S.erase u).erase v))
  have hperm : S.Perm ((S.erase u).erase v ++ [u, v]) :=
    (h1.trans (h2.cons u)).trans h3
  rw [so36_perm ν hF hperm id, integrateSlots_append]
  exact so36_rest ν hν (integrateSlots ν F [u, v]) B hB _ id

private theorem so36_paid (k : ℕ) (L H J M s E : ℝ) (hk : (2:ℝ) ≤ k) (hL : 1 ≤ L)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hs : 0 ≤ s) (hE : 0 ≤ E) :
    0 ≤ (k:ℝ)^3 * H * (((k:ℝ)*L)^4 / M) ∧
    2 * ((k:ℝ)^3 * H * (((k:ℝ)*L)^4 / M)) ≤
      ((k:ℝ)*L)^10 * (H * (J^2 + ((k:ℝ)*L)^4 / M) + H^2 * E / (M*s)) := by
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hW : (0:ℝ) ≤ (k:ℝ)*L := mul_nonneg hk0 hL0
  have hP : 0 ≤ ((k:ℝ)*L)^4 / M := div_nonneg (pow_nonneg hW 4) hM
  have hk1 : (k:ℝ) ≤ (k:ℝ)*L := le_mul_of_one_le_right hk0 hL
  have hpow : (k:ℝ)^10 ≤ ((k:ℝ)*L)^10 := pow_le_pow_left₀ hk0 hk1 10
  have h7' : (2:ℝ)^7 ≤ (k:ℝ)^7 := pow_le_pow_left₀ (by norm_num) hk 7
  have h7 : (2:ℝ) ≤ (k:ℝ)^7 := by norm_num at h7'; linarith
  have hk3 : (0:ℝ) ≤ (k:ℝ)^3 := pow_nonneg hk0 3
  have h2k : 2 * (k:ℝ)^3 ≤ (k:ℝ)^10 := by
    have e10 : (k:ℝ)^10 = (k:ℝ)^3 * (k:ℝ)^7 := by ring
    have := mul_le_mul_of_nonneg_left h7 hk3
    rw [e10]
    nlinarith
  have hX : 2 * (k:ℝ)^3 ≤ ((k:ℝ)*L)^10 := h2k.trans hpow
  have hHP : 0 ≤ H * (((k:ℝ)*L)^4 / M) := mul_nonneg hH hP
  have hI : H * (((k:ℝ)*L)^4 / M) ≤ H * (J^2 + ((k:ℝ)*L)^4 / M) + H^2 * E / (M*s) := by
    have h1 : 0 ≤ H * J^2 := mul_nonneg hH (sq_nonneg J)
    have h2 : 0 ≤ H^2 * E / (M*s) := div_nonneg (mul_nonneg (sq_nonneg H) hE) (mul_nonneg hM hs)
    have e : H * (J^2 + ((k:ℝ)*L)^4 / M) = H * J^2 + H * (((k:ℝ)*L)^4 / M) := by ring
    linarith
  have hX0 : 0 ≤ ((k:ℝ)*L)^10 := pow_nonneg hW 10
  refine ⟨mul_nonneg (mul_nonneg hk3 hH) hP, ?_⟩
  have c1 := mul_le_mul_of_nonneg_right hX hHP
  have c2 := mul_le_mul_of_nonneg_left hI hX0
  have e2 : 2 * ((k:ℝ)^3 * H * (((k:ℝ)*L)^4 / M))
      = 2 * (k:ℝ)^3 * (H * (((k:ℝ)*L)^4 / M)) := by ring
  rw [e2]
  exact c1.trans c2

public theorem ShortOrderedBoth : SKSharp.ShortOrderedBothStatement := by
  intro s n d k hg hp hb e R hord f hfb
  unfold ShortOrderedData.regular ShortOrderedData.Cost
  obtain ⟨hRp, hact, hns⟩ := hord
  have hiso : ShortOrderedData.isolates (Finset.range 2).card (Finset.range 2) e.c R := by
    unfold ShortOrderedData.isolates
    exact ⟨by simp, hRp, subset_refl _, by simp, rfl, hact, fun h => absurd h (by simp)⟩

  have hπ : ∀ᵐ z ∂d.π, z.2 < z.1 := d.pair.actual.pair.mono fun z hz => hz.1
  have hlt : ∀ᵐ z ∂d.χ, z.2 < z.1 := ae_mono d.pair.history.dominated hπ
  have hbetw : ShortOrderedData.between d Prod.fst := by
    unfold ShortOrderedData.between
    exact ⟨measurable_fst, hlt.mono fun z hz => ⟨hz.le, le_rfl⟩⟩
  have hint : Integrable (d.change e.c R (Finset.range 2) Prod.fst) d.χ :=
    (hp e.c R (Finset.range 2) hiso Prod.fst hbetw).2.1
  obtain ⟨u, hu, v, hv, huv, hae⟩ := hb e R ⟨hRp, hact, hns⟩ f hfb
  have : IsFiniteMeasure d.ν := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hνm : d.ν.real univ ≤ 1 := free_submeasure_mass_le_one le_rfl
  have hpt : ∀ᵐ z ∂d.χ, |d.change e.c R (Finset.range 2) Prod.fst z|
      ≤ (k:ℝ)^3 * d.H * d.P k := by
    filter_upwards [hae] with z hz
    exact so36_change d.ν hνm _ (hz id).1 R.freeSlots huv hu hv _ (fun σ => (hz σ).2)

  have hk2 : (2:ℝ) ≤ k := by
    have : (100000:ℝ) ≤ k := by exact_mod_cast hg.geom.large
    linarith
  have hA1 : (1:ℝ) ≤ d.x.A := d.x.one
  have hL : (1:ℝ) ≤ d.L := by
    show (1:ℝ) ≤ 1 + Real.log d.x.A
    linarith [Real.log_nonneg hA1]
  have hr : 0 ≤ d.x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA0 : 0 ≤ d.x.A := by linarith
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hρ : 0 ≤ d.x.D.ρ := d.x.O.timeRange.1
  have hM : 0 ≤ d.x.M :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ)
  have hs : 0 ≤ d.D.s := d.D.floorRange.1.le
  have hE : 0 ≤ ell d.D.N ^ 100 := by positivity
  obtain ⟨hBnn, hnum⟩ :=
    so36_paid k d.L d.H (d.J k) d.x.M d.D.s (ell d.D.N ^ 100) hk2 hL hH hM hs hE
  have hv1 : d.x.v ≤ 1 := d.x.band
  have : IsFiniteMeasure d.χ := hg.geom.finite
  have hχ2 : d.χ.real univ ≤ 2 := by linarith [hg.geom.small]
  unfold listAbs
  refine ⟨hint, ?_⟩
  calc ∫ z, |d.change e.c R (Finset.range 2) Prod.fst z| ∂d.χ
      ≤ ∫ _z, (k:ℝ)^3 * d.H * d.P k ∂d.χ :=
        integral_mono_ae hint.abs (integrable_const _) hpt
    _ = d.χ.real univ * ((k:ℝ)^3 * d.H * d.P k) := by rw [integral_const, smul_eq_mul]
    _ ≤ 2 * ((k:ℝ)^3 * d.H * d.P k) := mul_le_mul_of_nonneg_right hχ2 hBnn
    _ ≤ d.paid k := hnum

end SKSharp.Short.Proofs
