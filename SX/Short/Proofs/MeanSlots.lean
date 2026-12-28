module
public import SX.Short.Statements.MeanHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKUpper

private theorem MS_slots_eq_of_zero (ν : Measure ClockLevel) (l : List ClockLevel)
    (hl : (0:ClockLevel) ∉ l) (F G : Times → ℝ)
    (h : ∀ τ : Times, τ 0 = 0 → F τ = G τ) :
    integrateSlots ν F l id = integrateSlots ν G l id := by
  have hU : SlotsAE ν (fun τ => τ 0 = id 0) l id := SlotsAE.eq_on_untouched (ν := ν) l id 0 hl
  have hQ : SlotsAE ν (fun τ => F τ = G τ) l id :=
    SlotsAE.mono l id hU (fun τ hτ => h τ hτ)
  exact SlotsAE.integrateSlots_congr l id hQ

private theorem MS_regular_update0 {F : Times → ℝ} (hF : Regular F) :
    Regular (fun τ : Times => F (Function.update τ 0 0)) := by
  obtain ⟨C, hC, hb⟩ := hF.bound
  have hm : Measurable (fun τ : Times => Function.update τ 0 0) :=
    (measurable_update' (a := (0:ClockLevel))).comp (measurable_id.prodMk measurable_const)
  exact ⟨hF.meas.comp hm, C, hC, fun τ => hb _⟩

private theorem MS_mask_le (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (hl : (0:ClockLevel) ∉ l) (H Ψ : Times → ℝ) (hH : ∀ τ, 0 ≤ H τ) (hΨ : Regular Ψ)
    (hle : ∀ τ : Times, τ 0 = 0 → H τ ≤ Ψ τ) :
    integrateSlots ν H l id ≤ integrateSlots ν Ψ l id := by
  have hupd : ∀ τ : Times, τ 0 = 0 → Function.update τ 0 0 = τ :=
    fun τ h => Function.update_eq_self_iff.mpr h.symm
  have e1 : integrateSlots ν H l id =
      integrateSlots ν (fun τ => H (Function.update τ 0 0)) l id :=
    MS_slots_eq_of_zero ν l hl _ _ fun τ h => by rw [hupd τ h]
  have e2 : integrateSlots ν (fun τ => Ψ (Function.update τ 0 0)) l id =
      integrateSlots ν Ψ l id :=
    MS_slots_eq_of_zero ν l hl _ _ fun τ h => by rw [hupd τ h]
  rw [e1, ← e2]
  refine integrateSlots_mono ν l _ _ (fun σ => hH _) (MS_regular_update0 hΨ) (fun σ => ?_) id
  have h0 : Function.update σ 0 0 0 = 0 := by simp
  exact hle _ h0

private theorem MS_affine_slots (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (L : List ClockLevel) (K₀ K₁ : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (v : Times → ℝ) (hv : Regular v) (B : ℝ) (σ : Times)
    (hB : integrateSlots ν v L σ ≤ B) :
    integrateSlots ν (fun τ => K₀ + K₁ * v τ) L σ ≤ K₀ + K₁ * B := by
  have e1 : integrateSlots ν (fun τ => K₀ + K₁ * v τ) L σ =
      integrateSlots ν (fun _ => K₀) L σ + integrateSlots ν (fun τ => K₁ * v τ) L σ :=
    integrateSlots_add ν L _ _ (regular_const K₀) (regular_mul (regular_const K₁) hv) σ
  have e2 : integrateSlots ν (fun τ => K₁ * v τ) L σ = K₁ * integrateSlots ν v L σ :=
    integrateSlots_factor ν L (fun _ => K₁) v (fun _ _ _ _ => rfl) σ
  have e3 : integrateSlots ν (fun _ => K₀) L σ = ν.real univ ^ L.length * K₀ :=
    integrateSlots_constant ν L K₀ σ
  have hpow : ν.real univ ^ L.length ≤ 1 := pow_le_one₀ measureReal_nonneg hm
  have h1 : ν.real univ ^ L.length * K₀ ≤ K₀ := mul_le_of_le_one_left hK₀ hpow
  have h2 : K₁ * integrateSlots ν v L σ ≤ K₁ * B := mul_le_mul_of_nonneg_left hB hK₁
  rw [e1, e2, e3]
  linarith

public theorem MeanSlots : SKSharp.Mean.SlotsStatement := by
  unfold SKSharp.Mean.SlotsStatement
  intro s n x f hB a c ha R hmix hgeo hreg u k hsec hglob
  obtain ⟨hnd, h0, -, -⟩ := hgeo
  obtain ⟨-, -, hcar⟩ := hB
  obtain ⟨hFm, C, hC, hFb⟩ := hreg
  obtain ⟨-, hvar⟩ := hglob
  have : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure x.η₀ := x.finiteBase
  have hm : (freeMeasure x.D).real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass x.D le_rfl
  have hρ : 0 < x.D.ρ := f.ht.1
  have hsec' : ∀ σ : Times, σ 0 = 0 →
      SKSharp.UpperFlank.listAbs x.η₀ (fun p => SKSharp.Mean.reading f c R (p, σ)) ≤
        SKSharp.Mean.bill x u k (SKSharp.Mean.total c R x.D σ) := hsec

  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (2:ℝ)^u * (8*((k:ℝ)*x.A^(1/100:ℝ)/x.M) +
      36*k*x.r^12/x.star) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (2:ℝ)^u * ((1+9*k)*x.star) := ⟨_, rfl⟩

  have hA1 : (1:ℝ) ≤ x.A := x.one
  have hAp : 0 ≤ x.A^(1/100:ℝ) := Real.rpow_nonneg (by linarith) _
  have hApow3 : 0 ≤ x.A^(-(1/3:ℝ)) := Real.rpow_nonneg (by linarith) _
  have hr : 0 ≤ x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstar : 0 ≤ x.star := mul_nonneg hr hApow3
  have hM : 0 ≤ x.M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.le)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hK₀nn : 0 ≤ K₀ := by
    rw [hK₀]
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hk hAp) hM)
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) (pow_nonneg hr 12)) hstar
  have hK₁nn : 0 ≤ K₁ := by
    rw [hK₁]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hstar)

  obtain ⟨v, hvdef⟩ : ∃ v : Times → ℝ,
      v = fun τ => SKSharp.Heat.Sites.frozenReplicaTotal x.D R.tree
        (SKSharp.Mean.charged c R) τ 1 := ⟨_, rfl⟩
  have hv : Regular v := by
    rw [hvdef]
    exact SKSharp.Heat.Sites.frozenReplicaTotal_regular x.D hρ R.tree (SKSharp.Mean.charged c R) 1
  have hΨ : ∀ τ : Times, SKSharp.Mean.bill x u k (SKSharp.Mean.total c R x.D τ) =
      K₀ + K₁ * v τ := by
    intro τ
    rw [hK₀, hK₁, hvdef]
    unfold SKSharp.Mean.bill SKSharp.Mean.total
    ring
  have hI : ∫ q, SKSharp.Heat.Sites.evenReplicaCharge x.D 1 q ∂(freeMeasure x.D) ≤
      (k:ℝ) * x.star^2 := by
    have e : ∫ q, SKSharp.Heat.Sites.evenReplicaCharge x.D 1 q ∂(freeMeasure x.D) =
        shortFreeVariance x.D := by
      unfold shortFreeVariance
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      unfold SKSharp.Heat.Sites.evenReplicaCharge
      simpa using SKSharp.replica_centered_second x.D hρ q
    rw [e]
    exact hvar
  have hcard : ((SKSharp.Mean.charged c R).card : ℝ) ≤ 4 := by
    have h4 : (SKSharp.Mean.charged c R).card ≤ 4 := by
      unfold SKSharp.Mean.charged
      exact (Finset.card_filter_le _ _).trans ((Finset.card_range a).le.trans (Finset.mem_Icc.mp ha).2)
    exact_mod_cast h4
  have hI0 : 0 ≤ ∫ q, SKSharp.Heat.Sites.evenReplicaCharge x.D 1 q ∂(freeMeasure x.D) :=
    integral_nonneg fun q => SKSharp.Heat.Sites.evenReplicaCharge_nonneg x.D 1 q
  have hvbd : integrateSlots (freeMeasure x.D) v R.freeSlots id ≤
      4 * ((k:ℝ) * x.star^2) := by
    rw [hvdef]
    refine (SKSharp.Heat.Sites.integrateSlots_frozenReplicaTotal_le x.D hρ (freeMeasure x.D) hm
      R.freeSlots hnd R.tree (SKSharp.Mean.charged c R) ?_ id 1).trans ?_
    · intro i hi
      unfold SKSharp.Mean.charged at hi
      have h2 := (Finset.mem_filter.mp hi).2
      unfold SKSharp.ShortPanel.charged at h2
      exact h2.2
    · exact (mul_le_mul hcard hI hI0 (by norm_num))

  have hΨreg : Regular (fun τ : Times => K₀ + K₁ * v τ) :=
    Regular.add (regular_const K₀) (regular_mul (regular_const K₁) hv)
  have hH : ∀ τ : Times, 0 ≤ ∫ p, |SKSharp.Mean.reading f c R (p, τ)| ∂x.η₀ :=
    fun τ => integral_nonneg fun p => abs_nonneg _
  have hle : ∀ τ : Times, τ 0 = 0 →
      ∫ p, |SKSharp.Mean.reading f c R (p, τ)| ∂x.η₀ ≤ K₀ + K₁ * v τ := by
    intro τ h
    have h' := hsec' τ h
    rw [hΨ τ] at h'
    exact h'
  have hmask := MS_mask_le (freeMeasure x.D) R.freeSlots h0
    (fun τ => ∫ p, |SKSharp.Mean.reading f c R (p, τ)| ∂x.η₀)
    (fun τ => K₀ + K₁ * v τ) hH hΨreg hle
  have haff := MS_affine_slots (freeMeasure x.D) hm R.freeSlots K₀ K₁ hK₀nn hK₁nn v hv
    (4 * ((k:ℝ) * x.star^2)) id hvbd

  have hG_meas : Measurable (fun p : Level =>
      integrateSlots (freeMeasure x.D) (fun τ => SKSharp.Mean.reading f c R (p, τ))
        R.freeSlots id) :=
    (measurable_integrateSlots_family (freeMeasure x.D) R.freeSlots
      (SKSharp.Mean.reading f c R) hFm).comp (measurable_id.prodMk measurable_const)
  have hG_bd : ∀ p : Level,
      ‖integrateSlots (freeMeasure x.D) (fun τ => SKSharp.Mean.reading f c R (p, τ))
        R.freeSlots id‖ ≤ (freeMeasure x.D).real univ ^ R.freeSlots.length * C :=
    fun p => integrateSlots_norm_le (freeMeasure x.D) R.freeSlots _ hC
      (fun τ => hFb (p, τ)) id
  have hGint : Integrable (fun p : Level =>
      integrateSlots (freeMeasure x.D) (fun τ => SKSharp.Mean.reading f c R (p, τ))
        R.freeSlots id) x.η₀ :=
    Integrable.of_bound hG_meas.aestronglyMeasurable _ (Eventually.of_forall hG_bd)
  have hterm : ∀ p ∈ SKSharp.Mean.carrier x,
      SKSharp.Mean.term f c R p = integrateSlots (freeMeasure x.D)
        (fun τ => SKSharp.Mean.reading f c R (p, τ)) R.freeSlots id := by
    intro p hp
    unfold SKSharp.Mean.term SKSharp.ShortPanel.term
    congr 1
    funext τ
    simp [SKSharp.Mean.reading, hp]
  have hae : SKSharp.Mean.term f c R =ᵐ[x.η₀] (fun p : Level =>
      integrateSlots (freeMeasure x.D) (fun τ => SKSharp.Mean.reading f c R (p, τ))
        R.freeSlots id) :=
    hcar.mono fun p hp => hterm p hp.1
  have hTint : Integrable (SKSharp.Mean.term f c R) x.η₀ := hGint.congr hae.symm

  have hFub := integrateSlots_abs_fubini (ν := freeMeasure x.D) x.η₀ R.freeSlots
    (SKSharp.Mean.reading f c R) hFm hC hFb id
  have hLA : SKSharp.UpperFlank.listAbs x.η₀ (SKSharp.Mean.term f c R) ≤
      integrateSlots (freeMeasure x.D)
        (fun τ => ∫ p, |SKSharp.Mean.reading f c R (p, τ)| ∂x.η₀) R.freeSlots id := by
    unfold SKSharp.UpperFlank.listAbs
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hFub
    filter_upwards [hae] with p hp
    simp only [hp]

  have hrc : SKSharp.Mean.routeCap x u k = K₀ + K₁ * (4 * ((k:ℝ) * x.star^2)) := by
    unfold SKSharp.Mean.routeCap
    rw [hK₀, hK₁]
    unfold SKSharp.Mean.bill
    ring
  unfold ShortBill
  refine ⟨hTint, ?_⟩
  rw [hrc]
  exact hLA.trans (hmask.trans haff)

end SKSharp.Short.Proofs
