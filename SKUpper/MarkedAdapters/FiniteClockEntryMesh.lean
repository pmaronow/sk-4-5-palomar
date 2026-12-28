module
public import SKUpper.MarkedAdapters.FiniteProfileNativeCellsV3
public import SKUpper.Marked.ContinuationDensityStieltjes
import all SKUpper.Marked.PotentialComparisonMesh
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Marked

open private sortedGrid sortedGrid_antitone sortedGrid_zero sortedGrid_last from SKUpper.Marked.PotentialComparisonMesh

theorem retainedProfile_entryMesh {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (a : Level) (ha : a ∈ fixed) :
    ∃ (q : ℕ → Level) (n : ℕ), Antitone q ∧ q 0 = 1 ∧ q 1 = 1 ∧ q n = a ∧ q (n+1) = a ∧
      ∀ k ≤ n, Disjoint (range (M.round j)) (Ioo (q (k+1)) (q k)) := by
  let S : Finset Levelᵒᵈ := ((M.finite j).toFinset.image OrderDual.toDual).filter
    (fun z => a ≤ OrderDual.ofDual z)
  have hMem (z : Level) : OrderDual.toDual z ∈ S ↔ z ∈ range (M.round j) ∧ a ≤ z := by
    change _ ∈ Finset.filter _ _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h,haz⟩
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
      have hvz : v = z := he
      exact ⟨hvz ▸ (Set.Finite.mem_toFinset _).mp hv, haz⟩
    · rintro ⟨h,haz⟩
      exact ⟨Finset.mem_image.mpr ⟨z,(Set.Finite.mem_toFinset _).mpr h,rfl⟩,haz⟩
  have hTop : OrderDual.toDual (1 : Level) ∈ S := (hMem 1).2 ⟨⟨1,M.one j⟩,a.property.2⟩
  have hA : OrderDual.toDual a ∈ S := (hMem a).2 ⟨⟨a,M.retain j a ha⟩,le_rfl⟩
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_,hTop⟩
  let p := sortedGrid S hS
  let d := S.card - 1
  have hp : Antitone p := sortedGrid_antitone S hS
  have h0 : p 0 = 1 := sortedGrid_zero S hS hTop
  have hd : p d = a := sortedGrid_last S hS a hA (fun v hv => ((hMem (OrderDual.ofDual v)).mp hv).2)
  have hDis (k : ℕ) (hk : k < d) : Disjoint (range (M.round j)) (Ioo (p (k+1)) (p k)) := by
    apply Set.disjoint_left.mpr
    intro z hz hs
    have haz : a ≤ z := (hd ▸ hp (Nat.succ_le_of_lt hk)).trans hs.1.le
    let O := S.orderIsoOfFin rfl
    let i := O.symm ⟨OrderDual.toDual z,(hMem z).2 ⟨hz,haz⟩⟩
    have hi : i.val ≤ d := by
      have hlt := i.isLt
      dsimp only [d]
      omega
    have heq : p i.val = z := by
      have he : (⟨min i.val (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩ : Fin S.card) = i :=
        Fin.ext (min_eq_left hi)
      unfold p sortedGrid
      rw [he]
      exact congrArg (fun v : S => OrderDual.ofDual v.val) (O.apply_symm_apply _)
    have hlo : k < i.val := by
      by_contra! h
      exact hs.2.not_ge (by simpa only [heq] using hp h)
    have hhi : i.val < k+1 := by
      by_contra! h
      exact hs.1.not_ge (by simpa only [heq] using hp h)
    omega
  let q := fun k => p (min d (k - 1))
  refine ⟨q,d+1,fun _ _ h => hp (min_le_min_left _ (Nat.sub_le_sub_right h _)),
    by simp [q,h0], by simp [q,h0], by simp [q,hd], ?_, ?_⟩
  · simpa only [q, Nat.add_sub_cancel, min_eq_left (Nat.le_succ _)] using hd
  · intro k hk
    cases k with
    | zero => simp [q]
    | succ k =>
      by_cases h : k < d
      · simpa only [q, Nat.add_sub_cancel, min_eq_right (Nat.succ_le_of_lt h), min_eq_right h.le] using hDis k h
      · have h' : d ≤ k := Nat.le_of_not_gt h
        simp only [q, Nat.add_sub_cancel, min_eq_left h', min_eq_left (h'.trans (Nat.le_succ _)), Ioo_self,
          disjoint_empty]

private theorem integralIoc_of_openMassZero {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) (hM : (R.μ : Measure Level) (Ioo a b) = 0) (F : Level → ℝ) :
    (∫ r in Ioc a b, F r ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      (Paper.parisiCDF R.μ b - Paper.parisiCDF R.μ a) * F b := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hle : ν ≤ (R.μ : Measure Level) := by
    rw [← QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s ⟨hr.1.1.le,hr.1.2.le⟩ hr.2.1]
    exact le_add_of_nonneg_left bot_le
  have hν : ν (Ioo a b) = 0 := le_antisymm ((hle _).trans hM.le) bot_le
  have hset : Ioc a b = Ioo a b ∪ {b} := by
    ext r
    constructor
    · intro h
      exact h.2.lt_or_eq.elim (fun hr => Or.inl ⟨h.1,hr⟩) Or.inr
    · rintro (h | h)
      · exact ⟨h.1,h.2.le⟩
      · have hrb : r = b := h
        subst r
        exact ⟨hab,le_rfl⟩
  have hd : Disjoint (Ioo a b) ({b} : Set Level) := by simp
  have hz : ν.real (Ioo a b) = 0 := by simp [Measure.real, hν]
  have hmass : ν.real (Ioc a b) = Paper.parisiCDF R.μ b - Paper.parisiCDF R.μ a :=
    rowFreeMeasure_real_Ioc R hr a b hab.le
  have hreal : ν.real {b} = Paper.parisiCDF R.μ b - Paper.parisiCDF R.μ a := by
    rw [hset, measureReal_union hd (measurableSet_singleton _), hz, zero_add] at hmass
    exact hmass
  have hi : IntegrableOn F (Ioo a b) ν := by
    change Integrable F (ν.restrict (Ioo a b))
    rw [Measure.restrict_eq_zero.mpr hν]
    exact integrable_zero_measure
  rw [hset, setIntegral_union hd (measurableSet_singleton _) hi (integrableOn_singleton (by finiteness)),
    setIntegral_measure_zero _ hν, zero_add, integral_singleton, smul_eq_mul, hreal]

theorem finiteProfile_strictFutureIntegral {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (n : ℕ) (hTop : q 1 = 1)
    (hM : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+2)) (q (j+1))) = 0)
    (F : Level → ℝ) (hF : IntegrableOn F (Ioi (q (n+1))) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    (∫ r in Ioi (q (n+1)), F r ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∑ j ∈ Finset.range n, (Paper.parisiCDF R.μ (q (j+1)) - Paper.parisiCDF R.μ (q (j+2))) * F (q (j+1)) := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have h (k : ℕ) (hk : k ≤ n) : (∫ r in Ioc (q (k+1)) (q 1), F r ∂ν) =
      ∑ j ∈ Finset.range k, (Paper.parisiCDF R.μ (q (j+1)) - Paper.parisiCDF R.μ (q (j+2))) * F (q (j+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hab : q (k+1+1) ≤ q (k+1) := hq (Nat.le_succ _)
      have hbc : q (k+1) ≤ q 1 := hq (by omega)
      have hset : Ioc (q (k+1+1)) (q 1) = Ioc (q (k+1)) (q 1) ∪ Ioc (q (k+1+1)) (q (k+1)) :=
        (Ioc_union_Ioc_eq_Ioc hab hbc).symm.trans (union_comm _ _)
      have hd : Disjoint (Ioc (q (k+1)) (q 1)) (Ioc (q (k+1+1)) (q (k+1))) :=
        Set.disjoint_left.mpr fun _ hx hy => hx.1.not_ge hy.2
      have hsub (j : ℕ) (hj : j ≤ n) (b : Level) : Ioc (q (j+1)) b ⊆ Ioi (q (n+1)) :=
        fun _ hx => (hq (Nat.succ_le_succ hj)).trans_lt hx.1
      rw [hset, setIntegral_union hd measurableSet_Ioc (hF.mono_set (hsub k (Nat.le_of_succ_le hk) _))
        (hF.mono_set (hsub (k+1) hk _)), ih (Nat.le_of_succ_le hk), Finset.sum_range_succ]
      rw [integralIoc_of_openMassZero R hr _ _ hab (hM k (Nat.lt_of_succ_le hk)) F]
  have hset : Ioc (q (n+1)) (q 1) = Ioi (q (n+1)) := by
    rw [hTop]
    exact Set.ext fun r => ⟨fun h => h.1, fun h => ⟨h,r.property.2⟩⟩
  simpa only [hset] using h n le_rfl

end SKUpper.Marked
