module
public import SX.Lower.Statements.Prescribed
public import PlacementProduct
public import HeatCubicSlotCharge
public import HeatCubicSlotSum

namespace SKSharp.Lower.Proofs

open MeasureTheory Set SKSharp.Heat.Placement
open scoped Classical

private theorem lowP09_kernel_nonneg {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hK : SKSharp.Low.boundedKernel K) (a b : SKUpper.Level) : 0 ≤ K a b := by
  obtain ⟨_, B, hB⟩ := hK
  exact (hB a b).1

private theorem lowP09_pair_regular {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hK : SKSharp.Low.boundedKernel K) (q z : SKUpper.Level) :
    Regular (fun τ : Times => K (τ q) (τ z)) := by
  obtain ⟨hm, B, hB⟩ := hK
  refine ⟨?_, B, le_trans (hB q q).1 (hB q q).2, fun τ => ?_⟩
  · have h1 : Measurable (fun τ : Times => (τ q : SKUpper.Level)) := measurable_pi_apply q
    have h2 : Measurable (fun τ : Times => (τ z : SKUpper.Level)) := measurable_pi_apply z
    have hp := h1.prodMk h2
    exact hm.comp hp
  · rw [Real.norm_of_nonneg (hB (τ q) (τ z)).1]
    exact (hB (τ q) (τ z)).2

private theorem lowP09_kernel_integrable {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    {K : SKUpper.Level → SKUpper.Level → ℝ} (hK : SKSharp.Low.boundedKernel K)
    (u v : SKUpper.Level → SKUpper.Level) (hu : Measurable u) (hv : Measurable v) :
    Integrable (fun r => K (u r) (v r)) ν := by
  obtain ⟨hm, B, hB⟩ := hK
  have hmeas : Measurable (fun r => K (u r) (v r)) := hm.comp (hu.prodMk hv)
  refine (integrable_const B).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (hB (u r) (v r)).1]
  exact (hB (u r) (v r)).2

private theorem lowP09_slots_regular {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hK : SKSharp.Low.boundedKernel K) (L : List SKUpper.Level) :
    Regular (SKSharp.Low.slots K L) := by
  unfold SKSharp.Low.slots
  exact regular_finsetSum L.toFinset (fun q τ => ∑ z ∈ L.toFinset, K (τ q) (τ z))
    (fun q _ => regular_finsetSum L.toFinset (fun z τ => K (τ q) (τ z))
      (fun z _ => lowP09_pair_regular hK q z))

private theorem lowP09_tail_le {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    (hm : ν.real Set.univ ≤ 1) {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hK : SKSharp.Low.boundedKernel K) (q z : SKUpper.Level) (R : List SKUpper.Level) :
    q ∉ R → z ∉ R → ∀ τ : Times,
      integrateSlots ν (fun τ => K (τ q) (τ z)) R τ ≤ K (τ q) (τ z) := by
  induction R with
  | nil => intro _ _ τ; exact le_rfl
  | cons u R ih =>
    intro hq hz τ
    have hqu : q ≠ u := fun h => hq (List.mem_cons.2 (Or.inl h))
    have hzu : z ≠ u := fun h => hz (List.mem_cons.2 (Or.inl h))
    have hqR : q ∉ R := fun h => hq (List.mem_cons.2 (Or.inr h))
    have hzR : z ∉ R := fun h => hz (List.mem_cons.2 (Or.inr h))
    have hpt : ∀ r, integrateSlots ν (fun τ => K (τ q) (τ z)) R (Function.update τ u r)
        ≤ K (τ q) (τ z) := by
      intro r
      have h1 := ih hqR hzR (Function.update τ u r)
      rw [Function.update_of_ne hqu, Function.update_of_ne hzu] at h1
      exact h1
    have hint : Integrable
        (fun r => integrateSlots ν (fun τ => K (τ q) (τ z)) R (Function.update τ u r)) ν :=
      ((lowP09_pair_regular hK q z).integrateSlots ν R).integrable (ν := ν) τ u
    simp only [integrateSlots]
    calc ∫ r, integrateSlots ν (fun τ => K (τ q) (τ z)) R (Function.update τ u r) ∂ν
        ≤ ∫ _r, K (τ q) (τ z) ∂ν := integral_mono hint (integrable_const _) hpt
      _ = ν.real Set.univ * K (τ q) (τ z) := by rw [integral_const, smul_eq_mul]
      _ ≤ K (τ q) (τ z) :=
        mul_le_of_le_one_left (lowP09_kernel_nonneg hK (τ q) (τ z)) hm

private theorem lowP09_offdiag_core {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hm : ν.real Set.univ ≤ 1) (hK : SKSharp.Low.boundedKernel K)
    (q z : SKUpper.Level) (hne : q ≠ z) (R : List SKUpper.Level)
    (hqR : q ∉ R) (hzR : z ∉ R) (σ : Times) :
    integrateSlots ν (fun τ => K (τ q) (τ z)) (q :: z :: R) σ ≤ ∫ r, ∫ s, K r s ∂ν ∂ν := by
  have hF := lowP09_pair_regular hK q z
  have hA := hF.integrateSlots ν (z :: R)
  have hG := hF.integrateSlots ν [z]
  have hAG : ∀ τ : Times,
      integrateSlots ν (fun τ => K (τ q) (τ z)) (z :: R) τ
        ≤ integrateSlots ν (fun τ => K (τ q) (τ z)) [z] τ := by
    intro τ
    simp only [integrateSlots]
    exact integral_mono ((hF.integrateSlots ν R).integrable (ν := ν) τ z)
      (hF.integrable (ν := ν) τ z)
      (fun r => lowP09_tail_le hm hK q z R hqR hzR (Function.update τ z r))
  have hGeq : ∀ r : SKUpper.Level,
      integrateSlots ν (fun τ => K (τ q) (τ z)) [z] (Function.update σ q r)
        = ∫ s, K r s ∂ν := by
    intro r
    simp only [integrateSlots]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Function.update_of_ne hne, Function.update_self, Function.update_self]
  have hint1 := hA.integrable (ν := ν) σ q
  have hint2 := hG.integrable (ν := ν) σ q
  have hpt : ∀ r : SKUpper.Level,
      integrateSlots ν (fun τ => K (τ q) (τ z)) (z :: R) (Function.update σ q r)
        ≤ integrateSlots ν (fun τ => K (τ q) (τ z)) [z] (Function.update σ q r) :=
    fun r => hAG _
  have hstep : integrateSlots ν (fun τ => K (τ q) (τ z)) (q :: z :: R) σ
      = ∫ r, integrateSlots ν (fun τ => K (τ q) (τ z)) (z :: R) (Function.update σ q r) ∂ν :=
    rfl
  rw [hstep]
  calc ∫ r, integrateSlots ν (fun τ => K (τ q) (τ z)) (z :: R) (Function.update σ q r) ∂ν
      ≤ ∫ r, integrateSlots ν (fun τ => K (τ q) (τ z)) [z] (Function.update σ q r) ∂ν :=
        integral_mono hint1 hint2 hpt
    _ = ∫ r, ∫ s, K r s ∂ν ∂ν := integral_congr_ae (Filter.Eventually.of_forall hGeq)

private theorem lowP09_offdiag_le {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hm : ν.real Set.univ ≤ 1) (hK : SKSharp.Low.boundedKernel K)
    (L : List SKUpper.Level) (hL : L.Nodup) (q z : SKUpper.Level)
    (hq : q ∈ L) (hz : z ∈ L) (hne : q ≠ z) (σ : Times) :
    integrateSlots ν (fun τ => K (τ q) (τ z)) L σ ≤ ∫ r, ∫ s, K r s ∂ν ∂ν := by
  have hperm : L.Perm (q :: z :: ((L.erase q).erase z)) := by
    have h1 : L.Perm (q :: L.erase q) := List.perm_cons_erase hq
    have hz' : z ∈ L.erase q := (List.mem_erase_of_ne (Ne.symm hne)).2 hz
    have h2 : (L.erase q).Perm (z :: (L.erase q).erase z) := List.perm_cons_erase hz'
    exact h1.trans (List.Perm.cons q h2)
  have hnd : (q :: z :: ((L.erase q).erase z)).Nodup := hperm.nodup_iff.1 hL
  obtain ⟨hqzR, hnd'⟩ := List.nodup_cons.1 hnd
  obtain ⟨hzR, _⟩ := List.nodup_cons.1 hnd'
  have hqR : q ∉ (L.erase q).erase z := fun h => hqzR (List.mem_cons_of_mem z h)
  exact (le_of_eq (integrateSlots_perm (ν := ν) (lowP09_pair_regular hK q z) hperm hL σ)).trans
    (lowP09_offdiag_core hm hK q z hne ((L.erase q).erase z) hqR hzR σ)

private theorem lowP09_diag_le {ν : Measure SKUpper.Level} [IsFiniteMeasure ν]
    {K : SKUpper.Level → SKUpper.Level → ℝ}
    (hm : ν.real Set.univ ≤ 1) (hK : SKSharp.Low.boundedKernel K)
    (L : List SKUpper.Level) (hL : L.Nodup) (q : SKUpper.Level) (hq : q ∈ L) (σ : Times) :
    integrateSlots ν (fun τ => K (τ q) (τ q)) L σ ≤ ∫ r, K r r ∂ν :=
  integrateSlots_pay_slot ν hm L hL q hq (fun r => K r r)
    (fun r => lowP09_kernel_nonneg hK r r)
    (lowP09_kernel_integrable hK (fun r => r) (fun r => r) measurable_id' measurable_id') σ

public theorem CoverSlots : SKSharp.Low.CoverSlotsStatement := by
  unfold SKSharp.Low.CoverSlotsStatement
  intro ν hfin hm K hK L hL hlen σ
  refine ⟨lowP09_slots_regular hK L, ?_⟩
  have hsplit : integrateSlots ν (SKSharp.Low.slots K L) L σ
      = ∑ q ∈ L.toFinset, ∑ z ∈ L.toFinset, integrateSlots ν (fun τ => K (τ q) (τ z)) L σ := by
    have h1 : integrateSlots ν (fun τ => ∑ q ∈ L.toFinset, ∑ z ∈ L.toFinset, K (τ q) (τ z)) L σ
        = ∑ q ∈ L.toFinset, integrateSlots ν (fun τ => ∑ z ∈ L.toFinset, K (τ q) (τ z)) L σ :=
      integrateSlots_finsetSum ν L L.toFinset (fun q τ => ∑ z ∈ L.toFinset, K (τ q) (τ z))
        (fun q _ => regular_finsetSum L.toFinset (fun z τ => K (τ q) (τ z))
          (fun z _ => lowP09_pair_regular hK q z)) σ
    have h2 : ∀ q ∈ L.toFinset,
        integrateSlots ν (fun τ => ∑ z ∈ L.toFinset, K (τ q) (τ z)) L σ
          = ∑ z ∈ L.toFinset, integrateSlots ν (fun τ => K (τ q) (τ z)) L σ :=
      fun q _ => integrateSlots_finsetSum ν L L.toFinset (fun z τ => K (τ q) (τ z))
        (fun z _ => lowP09_pair_regular hK q z) σ
    have h3 : SKSharp.Low.slots K L
        = fun τ => ∑ q ∈ L.toFinset, ∑ z ∈ L.toFinset, K (τ q) (τ z) := rfl
    rw [h3, h1]
    exact Finset.sum_congr rfl h2
  rw [hsplit]
  have hterm : ∀ q ∈ L.toFinset, ∀ z ∈ L.toFinset,
      integrateSlots ν (fun τ => K (τ q) (τ z)) L σ
        ≤ (∫ r, K r r ∂ν) + ∫ r, ∫ s, K r s ∂ν ∂ν := by
    intro q hq z hz
    rw [List.mem_toFinset] at hq hz
    by_cases hqz : q = z
    · subst hqz
      have h1 := lowP09_diag_le hm hK L hL q hq σ
      have h2 : 0 ≤ ∫ r, ∫ s, K r s ∂ν ∂ν :=
        integral_nonneg fun r => integral_nonneg fun s => lowP09_kernel_nonneg hK r s
      linarith
    · have h1 := lowP09_offdiag_le hm hK L hL q z hq hz hqz σ
      have h2 : 0 ≤ ∫ r, K r r ∂ν :=
        integral_nonneg fun r => lowP09_kernel_nonneg hK r r
      linarith
  have hsum : ∑ q ∈ L.toFinset, ∑ z ∈ L.toFinset, integrateSlots ν (fun τ => K (τ q) (τ z)) L σ
      ≤ ∑ q ∈ L.toFinset, ∑ z ∈ L.toFinset, ((∫ r, K r r ∂ν) + ∫ r, ∫ s, K r s ∂ν ∂ν) :=
    Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun z hz => hterm q hq z hz
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hDE : 0 ≤ (∫ r, K r r ∂ν) + ∫ r, ∫ s, K r s ∂ν ∂ν :=
    add_nonneg (integral_nonneg fun r => lowP09_kernel_nonneg hK r r)
      (integral_nonneg fun r => integral_nonneg fun s => lowP09_kernel_nonneg hK r s)
  have hc : (L.toFinset.card : ℝ) ≤ 6 := by
    exact_mod_cast (List.toFinset_card_le L).trans hlen
  have hc0 : (0 : ℝ) ≤ (L.toFinset.card : ℝ) := Nat.cast_nonneg _
  have hnn : (L.toFinset.card : ℝ) * (L.toFinset.card : ℝ) ≤ 36 := by nlinarith
  have hfin := mul_le_mul_of_nonneg_right hnn hDE
  unfold SKSharp.Low.press
  nlinarith [hsum, hfin]

end SKSharp.Lower.Proofs
