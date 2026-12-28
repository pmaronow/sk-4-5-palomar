module
public import UEarlyCutClipped

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

def cutMeanError (D : Trial) (P : Level → ℝ) (q : Level) : ℝ :=
  |scalarDisplacement D (varianceMap D q)-P (varianceMap D q)|

private theorem sublevelHull_bounds (A : Set ℝ) (hA : A ⊆ Icc (0:ℝ) 1)
    {w : ℝ} (hw : 0 ≤ w) (hDiam : ∀ x ∈ A, ∀ y ∈ A, |y-x| ≤ w) :
    sInf A ≤ sSup A ∧ A ⊆ Icc (sInf A) (sSup A) ∧ sSup A-sInf A ≤ w := by
  have h₁ : BddBelow A := ⟨0,fun _ h => (hA h).1⟩
  have h₂ : BddAbove A := ⟨1,fun _ h => (hA h).2⟩
  rcases A.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty,Real.sInf_empty,Real.sSup_empty,sub_zero]
    exact ⟨le_rfl,empty_subset _,hw⟩
  refine ⟨csInf_le_csSup hNe h₁ h₂,fun z hz => ⟨csInf_le h₁ hz,le_csSup h₂ hz⟩,?_⟩
  rw [sub_le_iff_le_add]
  refine csSup_le hNe ?_
  intro y hy
  rw [← sub_le_iff_le_add,sub_le_comm]
  exact le_csInf hNe fun x hx => (sub_le_iff_le_add).2 (by linarith only [(le_abs_self _).trans (hDiam x hx y hy)])

set_option maxHeartbeats 1700000 in
theorem actual_clippedSublevel_price (D : Trial) (hD : MomentTrial D)
    (clock : VarianceClockGeometry D) (i : ℕ) (P : Level → ℝ)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    {G : ℝ} (hG : 0 ≤ G)
    (hAllHull : ∀ᵐ q : Level ∂η, (varianceMap D q:ℝ) ≤ G*bandValue D.s i)
    (hErr : Integrable (cutMeanError D P) η) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ} (U : Fin n → Set Level) (hU : ∀ j, MeasurableSet (U j))
    (hd : Pairwise (fun j k => Disjoint (U j) (U k)))
    (hCover : ∀ᵐ q ∂η, varianceMap D q ∈ ⋃ j, U j)
    (width : Fin n → ℝ) (hWidth : ∀ j, 0 ≤ width j)
    (hDiam : ∀ j (x y : Level), x ∈ U j → y ∈ U j →
      |scalarDisplacement D x-P x| ≤ τ → |scalarDisplacement D y-P y| ≤ τ →
      |(y:ℝ)-(x:ℝ)| ≤ width j)
    {L H c : ℝ} (hL : ∑ j, width j ≤ L) (hc : 0 < c) (hCount : (n:ℝ) ≤ c) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ*v
    let C := (512:ℝ)*4^(2/3:ℝ)
    let e := ∫ q, cutMeanError D P q ∂η
    (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤
      (1024*c/M)*Real.log (1+(2*v)*H^2*M/(512*c))+
      (1024/M)*Real.log (1+(2*v)*H^2*M/512)+
      C*M^(-(2/3:ℝ))*(L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ)) := by
  intro v M C e
  let f := cutMeanError D P
  let g := hErr.aestronglyMeasurable.mk f
  let S := {q | g q ≤ τ}
  let V := fun j : Fin n => (varianceMap D ⁻¹' U j) ∩ S
  let goodSet := fun j : Fin n =>
    {a : ℝ | ∃ p : Level, p ∈ U j ∧ |scalarDisplacement D p-P p| ≤ τ ∧ (p:ℝ) = a}
  let lo := fun j : Fin n => sInf (goodSet j)
  let hi := fun j : Fin n => sSup (goodSet j)
  have hg := hErr.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq := hErr.aestronglyMeasurable.ae_eq_mk
  have hS : MeasurableSet S := measurableSet_le hg measurable_const
  have hφm := clock.2.2.2.2.1.monotone.measurable
  have hV (j : Fin n) : MeasurableSet (V j) := (hφm (hU j)).inter hS
  have hVS (j : Fin n) : V j ⊆ S := inter_subset_right
  have hdV : Pairwise (fun j k => Disjoint (V j) (V k)) := fun _ _ h =>
    ((hd h).preimage _).mono inter_subset_left inter_subset_left
  have hCov : ∀ᵐ q ∂η.restrict S, q ∈ ⋃ j, V j := by
    filter_upwards [ae_mono Measure.restrict_le_self hCover,ae_restrict_mem hS] with q hq hqS
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨j,hj,hqS⟩
  have hBound (j : Fin n) : lo j ≤ hi j ∧ goodSet j ⊆ Icc (lo j) (hi j) ∧ hi j-lo j ≤ width j := by
    refine sublevelHull_bounds (goodSet j) ?_ (hWidth j) ?_
    · rintro _ ⟨q,_,_,rfl⟩
      exact q.property
    · rintro _ ⟨x,hx,hxE,rfl⟩ _ ⟨y,hy,hyE,rfl⟩
      exact hDiam j x y hx hy hxE hyE
  have hHull (j : Fin n) : ∀ᵐ q : Level ∂η.restrict (V j), (varianceMap D q:ℝ) ∈ Icc (lo j) (hi j) := by
    filter_upwards [ae_mono Measure.restrict_le_self heq,ae_restrict_mem (hV j)] with q hq hqI
    apply (hBound j).2.1
    exact ⟨varianceMap D q,hqI.1,(show cutMeanError D P q≤τ by rw [hq]; exact hqI.2),rfl⟩
  have hL' : (∑ j, (hi j-lo j)) ≤ L := (Finset.sum_le_sum fun j _ => (hBound j).2.2).trans hL
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans Measure.restrict_le_self)
  have hBad : (η.restrict Sᶜ).real univ ≤ e/τ := by
    have hErrMon := integral_mono_measure (Measure.restrict_le_self (μ:=η) (s:=Sᶜ))
      (.of_forall fun q => abs_nonneg (scalarDisplacement D (varianceMap D q)-P (varianceMap D q))) hErr
    have hp : ∀ᵐ q ∂η.restrict Sᶜ, τ ≤ f q := by
      filter_upwards [ae_mono Measure.restrict_le_self heq,ae_restrict_mem hS.compl] with q he hs
      exact le_trans (lt_of_not_ge (show ¬ g q ≤ τ from hs)).le he.symm.le
    have h := (integral_mono_ae (integrable_const τ) hErr.restrict hp).trans hErrMon
    rw [integral_const,smul_eq_mul] at h
    exact (le_div_iff₀ hτ).2 h
  have he : 0 ≤ e/τ := div_nonneg (integral_nonneg fun _ => abs_nonneg _) hτ.le
  exact clipped_scalar_sublevel_price D hD clock i hη hG he hAllHull S hS hBad V hV hVS hdV hCov
    lo hi (fun j => (hBound j).1) hHull hL' hc hCount

end
end SKSharp.UpperFlank
