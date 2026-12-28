module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKSharp.Heat SKSharp.Heat.Placement

private theorem sx37_mass (D : SKUpper.Trial) : (SKUpper.freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def, SKUpper.freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem sx37_const {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (G : Times → ℝ) (B : ℝ) (hB : 0 ≤ B) (hG : ∀ τ, |G τ| ≤ B) :
    ∀ xs : List ClockLevel, ∀ σ : Times, |integrateSlots ν G xs σ| ≤ B := by
  intro xs
  induction xs with
  | nil => intro σ; exact hG σ
  | cons x xs ih =>
    intro σ
    have h1 : ‖∫ r, integrateSlots ν G xs (Function.update σ x r) ∂ν‖ ≤ B * ν.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all ν fun r => by rw [Real.norm_eq_abs]; exact ih _)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right hB hν)

private theorem sx37_env {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (G : Times → ℝ) (g : ClockLevel → ℝ) (hg : ∀ x, 0 ≤ g x) (v : ClockLevel) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ τ, |G τ| ≤ c * g (τ v)) :
    ∀ xs : List ClockLevel, v ∉ xs → ∀ σ : Times, |integrateSlots ν G xs σ| ≤ c * g (σ v) := by
  intro xs
  induction xs with
  | nil => intro _ σ; exact hG σ
  | cons x xs ih =>
    intro hv σ
    have hvx : v ≠ x := fun h => hv (List.mem_cons.mpr (Or.inl h))
    have hvxs : v ∉ xs := fun h => hv (List.mem_cons.mpr (Or.inr h))
    have hpt : ∀ r : ClockLevel, ‖integrateSlots ν G xs (Function.update σ x r)‖ ≤ c * g (σ v) := by
      intro r
      rw [Real.norm_eq_abs]
      have h := ih hvxs (Function.update σ x r)
      rwa [Function.update_of_ne hvx] at h
    have h1 : ‖∫ r, integrateSlots ν G xs (Function.update σ x r) ∂ν‖ ≤ c * g (σ v) * ν.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all ν hpt)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg hc (hg _)) hν)

private theorem sx37_marg {ν : Measure ClockLevel} [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    (G : Times → ℝ) (g : ClockLevel → ℝ) (hg : ∀ x, 0 ≤ g x) (v : ClockLevel) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ τ, |G τ| ≤ c * g (τ v)) (hint : Integrable (fun r => c * g r) ν)
    (w : List ClockLevel) (hv : v ∉ w) (σ : Times) :
    |∫ r, integrateSlots ν G w (Function.update σ v r) ∂ν| ≤ ∫ r, c * g r ∂ν := by
  have hpt : ∀ r : ClockLevel, ‖integrateSlots ν G w (Function.update σ v r)‖ ≤ c * g r := by
    intro r
    rw [Real.norm_eq_abs]
    have h := sx37_env hν G g hg v c hc hG w hv (Function.update σ v r)
    rwa [Function.update_self] at h
  have h1 := norm_integral_le_of_norm_le hint (ae_of_all ν hpt)
  rwa [Real.norm_eq_abs] at h1

private theorem sx37_split {ν : Measure ClockLevel} [IsFiniteMeasure ν] (F : Times → ℝ)
    (hF : Regular F) (L : List ClockLevel) (hL : L.Nodup) (u : ClockLevel) (hu : u ∈ L) (σ : Times) :
    integrateSlots ν F L σ = integrateSlots ν (integrateSlots ν F [u]) (L.erase u) σ := by
  have hperm : L.Perm ((L.erase u) ++ [u]) :=
    (List.perm_cons_erase hu).trans (List.perm_append_singleton u _).symm
  rw [integrateSlots_perm (ν := ν) hF hperm hL σ, integrateSlots_append]

private theorem sx37_final (kk W H Jv Pv X : ℝ) (hk : 1 ≤ kk) (hkW : kk ≤ W) (hH : 0 ≤ H)
    (hP : 0 ≤ Pv) (hX : 0 ≤ X) :
    2 * (kk ^ 3 * H * Real.sqrt Pv) * Jv ≤ W ^ 10 * (H * (Jv ^ 2 + Pv) + X) := by
  have h1 : 2 * Real.sqrt Pv * Jv ≤ Jv ^ 2 + Pv := by
    nlinarith [Real.sq_sqrt hP, Real.sqrt_nonneg Pv, sq_nonneg (Real.sqrt Pv - Jv)]
  have hk0 : 0 ≤ kk := by linarith
  have hW0 : 0 ≤ W := by linarith
  have h2 : kk ^ 3 ≤ W ^ 10 := by
    have a1 : kk ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hk0 hkW 3
    have a2 : W ^ 3 ≤ W ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact a1.trans a2
  have hHJ : 0 ≤ H * (Jv ^ 2 + Pv) := mul_nonneg hH (by positivity)
  have hkH : 0 ≤ kk ^ 3 * H := mul_nonneg (pow_nonneg hk0 3) hH
  calc 2 * (kk ^ 3 * H * Real.sqrt Pv) * Jv
      = (kk ^ 3 * H) * (2 * Real.sqrt Pv * Jv) := by ring
    _ ≤ (kk ^ 3 * H) * (Jv ^ 2 + Pv) := mul_le_mul_of_nonneg_left h1 hkH
    _ = kk ^ 3 * (H * (Jv ^ 2 + Pv)) := by ring
    _ ≤ W ^ 10 * (H * (Jv ^ 2 + Pv)) := mul_le_mul_of_nonneg_right h2 hHJ
    _ ≤ W ^ 10 * (H * (Jv ^ 2 + Pv) + X) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hW0 10)

public theorem ShortOrderedEither : SKSharp.ShortOrderedEitherStatement := by
  intro s n d k hgood hpan hone e R hR f hf
  obtain ⟨u, hu, v, huv, hv, hbd⟩ := hone e R hR f hf
  have : IsFiniteMeasure d.ν := SKUpper.freeMeasure_finite_reserve d.D
  have : IsFiniteMeasure d.χ := hgood.geom.finite
  have hmass : d.ν.real univ ≤ 1 := sx37_mass d.D
  have hfresh : Unused 0 (SKSharp.jointTree (![e.c.q], e.c.p)) e.c.slots := e.c.panel.fresh
  have hnodup : R.freeSlots.Nodup := freeSlots_unique hfresh hR.1
  have hac : (d.x.χ d.π).AbsolutelyContinuous d.π :=
    Measure.absolutelyContinuous_of_le d.pair.history.dominated
  have hord : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 :=
    (Filter.Eventually.filter_mono hac.ae_le d.pair.actual.pair).mono fun z hz => hz.1.le
  have hbtw : d.between Prod.fst := ⟨measurable_fst, hord.mono fun z hz => ⟨hz, le_rfl⟩⟩
  have hiso : ShortOrderedData.isolates (Finset.range 2).card (Finset.range 2) e.c R := by
    refine ⟨by simp, hR.1, subset_rfl, ⟨0, by simp⟩, rfl, hR.2.1, fun h => absurd h (by simp)⟩
  have hraw : Integrable (d.change e.c R (Finset.range 2) Prod.fst) d.χ :=
    (hpan e.c R (Finset.range 2) hiso Prod.fst hbtw).2.1

  have hk100 : 100000 ≤ k := hgood.geom.large
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkA : (k:ℝ) ≤ d.x.A := hgood.geom.high
  have hA1 : (1:ℝ) ≤ d.x.A := hk1.trans hkA
  have hL : (1:ℝ) ≤ d.L := by
    show (1:ℝ) ≤ 1 + Real.log d.x.A
    linarith [Real.log_nonneg hA1]
  have hkW : (k:ℝ) ≤ d.W k := by
    show (k:ℝ) ≤ (k:ℝ) * d.L
    exact le_mul_of_one_le_right (by positivity) hL
  have hW0 : 0 ≤ d.W k := le_trans (by positivity) hkW
  have hr : 0 ≤ d.x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg (by linarith) _)
  have hρ : 0 ≤ d.x.D.ρ := d.x.O.timeRange.1
  have hM : 0 ≤ d.x.M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ)
  have hs0 : 0 ≤ d.x.D.s := d.x.O.floorRange.1.le
  have hP : 0 ≤ d.P k := div_nonneg (pow_nonneg hW0 4) hM
  have hJ : 0 ≤ d.J k := div_nonneg (pow_nonneg hW0 3) (Real.sqrt_nonneg _)
  have hc : 0 ≤ (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by positivity) 3) hH) (Real.sqrt_nonneg _)
  have hfin : SKSharp.UpperFlank.listAbs d.χ (d.change e.c R (Finset.range 2) Prod.fst) ≤
      2 * ((k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k)) * d.J k := by
    by_cases hq : v = e.c.q
    · have hA' : ∀ᵐ z ∂d.χ, |d.change e.c R (Finset.range 2) Prod.fst z| ≤
          (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * Real.sqrt (d.T (shortOrderedEnd false z)) := by
        filter_upwards [hbd] with z hz
        have hreg := (hz id).1
        have hG : ∀ τ, |integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u] τ| ≤
            (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * Real.sqrt (d.T z.2) := by
          intro τ
          have h := (hz τ).2
          simp only [hq, ↓reduceIte] at h
          exact h
        have hEq : d.change e.c R (Finset.range 2) Prod.fst z =
            integrateSlots d.ν (integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u])
              (R.freeSlots.erase u) id :=
          sx37_split _ hreg _ hnodup u hu id
        rw [hEq]
        exact sx37_const hmass _ _ (mul_nonneg hc (Real.sqrt_nonneg _)) hG (R.freeSlots.erase u) id
      have hintA : Integrable (fun z => (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) *
          Real.sqrt (d.T (shortOrderedEnd false z))) d.χ :=
        ((hgood.bounds.therm false).2.1).const_mul _
      have hJA : ∫ z, Real.sqrt (d.T (shortOrderedEnd false z)) ∂d.χ ≤ d.J k := by
        have h := (hgood.bounds.therm false).2.2
        unfold SKSharp.UpperFlank.listAbs at h
        simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using h
      have hcJ : 0 ≤ (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k := mul_nonneg hc hJ
      calc SKSharp.UpperFlank.listAbs d.χ (d.change e.c R (Finset.range 2) Prod.fst)
          ≤ ∫ z, (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * Real.sqrt (d.T (shortOrderedEnd false z)) ∂d.χ :=
            integral_mono_ae hraw.abs hintA hA'
        _ = (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) *
              ∫ z, Real.sqrt (d.T (shortOrderedEnd false z)) ∂d.χ := integral_const_mul _ _
        _ ≤ (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k := mul_le_mul_of_nonneg_left hJA hc
        _ ≤ 2 * ((k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k)) * d.J k := by linarith
    · have hvF : v ∈ R.freeSlots := hv.resolve_left hq
      have hvu : v ≠ u := fun h => huv h.symm
      have hvrest : v ∈ R.freeSlots.erase u := (List.mem_erase_of_ne hvu).mpr hvF
      have hrestnd : (R.freeSlots.erase u).Nodup := hnodup.sublist List.erase_sublist
      have hperm2 : (R.freeSlots.erase u).Perm (v :: (R.freeSlots.erase u).erase v) :=
        List.perm_cons_erase hvrest
      have hcons : (v :: (R.freeSlots.erase u).erase v).Nodup := hperm2.nodup_iff.mp hrestnd
      have hvnot : v ∉ (R.freeSlots.erase u).erase v := (List.nodup_cons.mp hcons).1
      have hint : Integrable (fun r => (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) *
          Real.sqrt (SKSharp.UpperFlank.earlierSquareEnvelope d.D (d.u k) r)) d.ν :=
        (hgood.tail.earlier.1).const_mul _
      have hgJ : ∫ r, Real.sqrt (SKSharp.UpperFlank.earlierSquareEnvelope d.D (d.u k) r) ∂d.ν ≤ d.J k :=
        hgood.tail.earlier.2
      have hB : ∀ᵐ z ∂d.χ, |d.change e.c R (Finset.range 2) Prod.fst z| ≤
          (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k := by
        filter_upwards [hbd] with z hz
        have hreg := (hz id).1
        have hG : ∀ τ, |integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u] τ| ≤
            (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) *
              (fun x => Real.sqrt (SKSharp.UpperFlank.earlierSquareEnvelope d.D (d.u k) x)) (τ v) := by
          intro τ
          have h := (hz τ).2
          simp only [hq, ↓reduceIte] at h
          exact h
        have hEq : d.change e.c R (Finset.range 2) Prod.fst z =
            integrateSlots d.ν (integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u])
              (R.freeSlots.erase u) id :=
          sx37_split _ hreg _ hnodup u hu id
        have hEq2 : integrateSlots d.ν (integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u])
              (R.freeSlots.erase u) id =
            integrateSlots d.ν (integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u])
              (v :: (R.freeSlots.erase u).erase v) id :=
          integrateSlots_perm (ν := d.ν) (hreg.integrateSlots d.ν [u]) hperm2 hrestnd id
        have hmarg := sx37_marg hmass
          (integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u])
          (fun x => Real.sqrt (SKSharp.UpperFlank.earlierSquareEnvelope d.D (d.u k) x))
          (fun x => Real.sqrt_nonneg _) v ((k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k)) hc hG hint
          ((R.freeSlots.erase u).erase v) hvnot id
        rw [hEq, hEq2]
        calc _ ≤ ∫ r, (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) *
                Real.sqrt (SKSharp.UpperFlank.earlierSquareEnvelope d.D (d.u k) r) ∂d.ν := hmarg
          _ = (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) *
                ∫ r, Real.sqrt (SKSharp.UpperFlank.earlierSquareEnvelope d.D (d.u k) r) ∂d.ν :=
              integral_const_mul _ _
          _ ≤ (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k := mul_le_mul_of_nonneg_left hgJ hc
      have hχ2 : d.χ.real univ ≤ 2 := by
        have h1 := hgood.geom.small
        have h2 : d.x.v ≤ 1 := d.x.band
        linarith
      have hcJ : 0 ≤ (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k := mul_nonneg hc hJ
      calc SKSharp.UpperFlank.listAbs d.χ (d.change e.c R (Finset.range 2) Prod.fst)
          = ∫ z, |d.change e.c R (Finset.range 2) Prod.fst z| ∂d.χ := rfl
        _ ≤ ∫ _z, (k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k ∂d.χ :=
            integral_mono_ae hraw.abs (integrable_const _) hB
        _ = d.χ.real univ * ((k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k) := by
            rw [integral_const, smul_eq_mul]
        _ ≤ 2 * ((k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k) * d.J k) :=
            mul_le_mul_of_nonneg_right hχ2 hcJ
        _ ≤ 2 * ((k:ℝ) ^ 3 * d.H * Real.sqrt (d.P k)) * d.J k := by linarith
  show Integrable (d.change e.c R (Finset.range 2) Prod.fst) d.χ ∧
    SKSharp.UpperFlank.listAbs d.χ (d.change e.c R (Finset.range 2) Prod.fst) ≤ d.paid k
  refine ⟨hraw, hfin.trans (sx37_final _ _ _ _ _ _ hk1 hkW hH hP ?_)⟩
  apply div_nonneg (mul_nonneg (sq_nonneg _) (Even.pow_nonneg ⟨50, by norm_num⟩ _))
  exact mul_nonneg hM hs0

end SKSharp.Short.Proofs
