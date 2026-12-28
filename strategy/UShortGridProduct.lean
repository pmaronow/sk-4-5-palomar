module
public import UShortDyadicFunctional
public import UShortGridLimit
public import UShortLabelProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper SKUpper
open scoped ContDiff

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 2200000 in
theorem physical_dyadic_product_variance {T J : Type*} [MeasurableSpace T] [Fintype J] [DecidableEq J]
    (hFin : FinitePinnedPosteriorStatement) (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (n : ℕ)
    (χ : Measure T) [IsFiniteMeasure χ] (q : J → T → Level)
    (hq : ∀ j, Measurable (q j)) (hDom : ∀ j, χ.map (q j) ≤ freeMeasure D)
    {w : T → ℝ} (hw : Measurable w) (hW : ∀ z, |w z| ≤ 1)
    {φ : J → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    {b : J → ℝ} (hb : ∀ j z, |deriv (φ j) z| ≤ b j) :
    let P := physicalLaw (pinRoundedTrial D shortDyadicMesh n)
    variance (fun sample => ∫ z,w z*(∏ j,φ j (roundedPlanted D n (q j z) sample)) ∂χ) P ≤
      ∫ sample, (4*(Fintype.card J:ℝ))*(∫ z,
        ∑ j,(b j*(∏ k ∈ Finset.univ.erase j,φ k (roundedPlanted D n (q k z) sample)))^2*
          roundedInnovation D n (q j z) sample ∂χ) ∂P := by
  classical
  let R := pinRoundedTrial D shortDyadicMesh n
  let P : Measure (Sample R) := physicalLaw R
  let G := shortDyadicGrid D ht n
  let I := Fin (vectorDyadicIndex n+3)
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨by simp⟩
  let κ := shortDyadicIndex n
  let l (z : T) (j : J) := κ (q j z)
  have hκ : Measurable κ := shortDyadicIndex_measurable n
  have hl : Measurable l := Measurable.of_eval fun j => hκ.comp (hq j)
  let m := labelMass χ l
  let ŵ := labelCoefficient χ l w
  let c (i : I) := expectedSelfOverlap D (G.level i)
  let F := pinProductTest ŵ φ
  let E := pinProductEnergy m φ b
  have hwm k : |ŵ k| ≤ m k := labelCoefficient_le χ l hw hW k
  have hm k : 0 ≤ m k := measureReal_nonneg
  have hM (j : J) (i : I) : (∑ k : J→I, if k j=i then m k else 0) ≤ G.freeMass i := by
    unfold m
    rw [labelMass_slot χ hl j i,shortDyadicGrid_mass hMark hN ht n i]
    let S := κ ⁻¹' {i}
    have hS : MeasurableSet S := hκ (measurableSet_singleton i)
    let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
    change χ.real ((q j) ⁻¹' S) ≤ (freeMeasure D).real S
    rw [← map_measureReal_apply (hq j) hS]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hDom j S)
  have hZ x i (hi : G.freeMass i = 0) : E x i = 0 := by
    unfold E pinProductEnergy
    apply Finset.sum_eq_zero
    intro p _
    split <;> rename_i he
    · have h (k : J→I) : 0 ≤ if k p.2=i then m k else 0 :=
        ite_nonneg (hm _) le_rfl
      have h' := Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ p.1)
      rw [ite_eq_left he] at h'
      have hz := le_antisymm (h'.trans (hi ▸ hM p.2 i)) (hm p.1)
      rw [hz,zero_mul]
    · rw [zero_mul]
  have hG := physical_dyadic_functional_variance hFin hMark D hN ht n c
    (pinProductTest_smooth hφ (w:=ŵ))
    (fun i => pinProductEnergy_continuous (fun j => (hφ j).continuous) b i)
    (fun x i => pinProductEnergy_nonneg hm φ b x i) hZ
    (Nat.cast_nonneg (Fintype.card J)) (pinProduct_partial_sq hwm hM hφ hb)
  let X (z : Sample R) (i : I) := 2 * spinScore R (G.level i) z-c i
  let A (z : Sample R) (i : I) := rawInnovation R (G.level i) z
  have hX (p : Level) (z : Sample R) : X z (κ p) = roundedPlanted D n p z := by
    unfold X c roundedPlanted
    rw [shortDyadicGrid_round ht n p]
  have hA (p : Level) (z : Sample R) : A z (κ p) = roundedInnovation D n p z := by
    unfold A roundedInnovation
    rw [shortDyadicGrid_round ht n p]
  have hWi : Integrable w χ := Integrable.of_bound hw.aestronglyMeasurable 1
    (.of_forall fun z => hW z)
  have hRead (sample : Sample R) :
      F (X sample) = ∫ z,w z*(∏ j,φ j (roundedPlanted D n (q j z) sample)) ∂χ := by
    have hh := labelIntegral χ hl hWi (fun k => ∏ j,φ j (X sample (k j)))
    change (∫ z,w z*(∏ j,φ j (X sample (κ (q j z)))) ∂χ) = _ at hh
    simp only [hX] at hh
    exact hh.symm
  have hE (sample : Sample R) :
      (∑ i,E (X sample) i*A sample i) = ∫ z,∑ j,(b j*(∏ k ∈ Finset.univ.erase j,φ k
        (roundedPlanted D n (q k z) sample)))^2*roundedInnovation D n (q j z) sample ∂χ := by
    have hh := labelIntegral χ hl (integrable_const (1:ℝ)) (fun u =>
      ∑ j,(b j*(∏ k ∈ Finset.univ.erase j,φ k (X sample (u k))))^2*A sample (u j))
    change (∫ z,1*(∑ j,(b j*(∏ k ∈ Finset.univ.erase j,φ k (X sample (κ (q k z)))))^2*
      A sample (κ (q j z))) ∂χ) = _ at hh
    simp only [one_mul,hX,hA,labelCoefficient,integral_const,smul_eq_mul,mul_one,
      measureReal_restrict_apply_univ] at hh
    exact (pinProductEnergy_read m φ b (X sample) (A sample)).trans hh.symm
  change variance (fun z => F (X z)) P ≤ ∫ z,(4*(Fintype.card J:ℝ))*(∑ i,E (X z) i*A z i) ∂P at hG
  simp_rw [hRead,hE] at hG
  exact hG

end
end SKSharp.UpperFlank
