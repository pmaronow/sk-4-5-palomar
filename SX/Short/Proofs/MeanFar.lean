module
public import SX.Short.Statements.MeanHigh
import HeatCubicArmSum

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal
open SKSharp.Moving

private theorem const_nonneg {Z : Type} [MeasurableSpace Z] {χ : Measure Z} {F : Z → ℝ}
    {C : ℝ} (h : Majorant χ F C) : 0 ≤ C := by
  obtain ⟨g, -, hint, hae⟩ := h
  have hnn : 0 ≤ ∫ z, g z ∂χ := integral_nonneg_of_ae (hae.mono fun z hz => hz.1)
  linarith

private theorem sum_const_majorant {Z : Type} [MeasurableSpace Z] {ι : Type} (χ : Measure Z)
    (A : Finset ι) (F : ι → Z → ℝ) (C : ℝ) (hC : 0 ≤ C) (hA : (A.card : ℝ) ≤ 9)
    (h : ∀ i ∈ A, Majorant χ (F i) C) :
    Majorant χ (fun z => ∑ i ∈ A, F i z) (9 * C) := by
  refine (SKSharp.Heat.Cubic.sum_majorant χ A F (fun _ => C) h).enlarge ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hA hC

public theorem MeanFar : SKSharp.Mean.FarStatement := by
  intro prune s n x f core a c R mixed geom i loc k hk j hj σ hσ
  obtain ⟨hB, hpt, -, -, -⟩ := core
  obtain ⟨-, hatom, hbase⟩ := hB
  obtain ⟨-, -, hlen, hgeo⟩ := geom
  obtain ⟨hi, hslot⟩ := loc
  obtain ⟨hRmem, hlive, -⟩ := mixed
  have hcj : c.charged R j := by
    unfold SKSharp.Mean.charged at hj
    exact (Finset.mem_filter.mp hj).2
  have : IsFiniteMeasure x.η₀ := x.finiteBase
  have hN : 2 ≤ x.D.N := by
    have := f.size
    have := f.hm
    omega

  have hfarr : ∀ r : Level, Majorant x.η₀
      (fun z => x.W^2 * SKSharp.Heat.Spine.farEnvelope x.D f.ht.1 x.W 2 2 z z
        (σ (SKSharp.Mean.slot R j)) (σ r))
      ((k:ℝ) * (x.star^2 * replicaVariance x.D (σ (SKSharp.Mean.slot R j)) + x.r^12)) := by
    intro r
    have hmap : x.η₀.map id ≤ x.η₀ := Measure.map_id.le
    have hae : ∀ᵐ z ∂x.η₀, |((id z : Level) : ℝ) - ((id z : Level) : ℝ)| ≤ Real.sqrt x.r :=
      Filter.Eventually.of_forall fun z => by simp
    exact (hk x.η₀ id measurable_id hmap 0 (Nat.zero_le _) 2 le_rfl even_two (by norm_num)
      (σ (SKSharp.Mean.slot R j)) (σ r) id hae).2 rfl
  have hC0 : 0 ≤ (k:ℝ) * (x.star^2 * replicaVariance x.D (σ (SKSharp.Mean.slot R j)) + x.r^12) :=
    const_nonneg (hfarr 0)
  have hcard : (((0 :: R.freeSlots).toFinset.card : ℕ) : ℝ) ≤ 9 := by
    have h1 := List.toFinset_card_le (0 :: R.freeSlots)
    have h2 : (0 :: R.freeSlots).length ≤ 9 := by
      simp only [List.length_cons]
      omega
    exact_mod_cast h1.trans h2
  have hsum := sum_const_majorant x.η₀ (0 :: R.freeSlots).toFinset
    (fun r z => x.W^2 * SKSharp.Heat.Spine.farEnvelope x.D f.ht.1 x.W 2 2 z z
      (σ (SKSharp.Mean.slot R j)) (σ r))
    _ hC0 hcard (fun r _ => hfarr r)

  have hpoint : ∀ z : Level, z ∈ SKSharp.Mean.carrier x → (∀ y ∈ R.freeSlots, σ y ≠ z) →
      x.W^2 * c.taggedCross f R (SKSharp.Mean.chart z) σ i j 2 ≤
        ∑ r ∈ (0 :: R.freeSlots).toFinset,
          x.W^2 * SKSharp.Heat.Spine.farEnvelope x.D f.ht.1 x.W 2 2 z z
            (σ (SKSharp.Mean.slot R j)) (σ r) := by
    intro z hz hne
    have hnn : ∀ r ∈ (0 :: R.freeSlots).toFinset,
        0 ≤ x.W^2 * SKSharp.Heat.Spine.farEnvelope x.D f.ht.1 x.W 2 2 z z
          (σ (SKSharp.Mean.slot R j)) (σ r) := fun r _ =>
      mul_nonneg (sq_nonneg _)
        (SKSharp.Heat.Spine.farEnvelope_nonneg x.D hN f.ht.1 x.W 2 2 z z
          (σ (SKSharp.Mean.slot R j)) (σ r))
    by_cases hleg : c.legal R (SKSharp.Mean.chart z) σ
    · obtain ⟨⟨-, hdom, -⟩, -⟩ := hpt z hz
      have hclean : ∀ y ∈ R.freeSlots,
          σ y ∉ List.ofFn (SKSharp.Mean.chart z).1 ++ [(SKSharp.Mean.chart z).2] := by
        intro y hy
        simpa [SKSharp.Mean.chart] using hne y hy
      have hT := (hgeo z hz σ).2 hleg
      have hsh := (hT.2.2 i hi).2
      simp only [hslot, ↓reduceIte] at hsh
      obtain ⟨p', r', ⟨hp', hr'⟩, hle⟩ :=
        (prune f c R hRmem hlive j hcj 2 le_rfl (SKSharp.Mean.chart z) hdom σ hσ hclean).2
          i hi hslot
      dsimp only at hle hp' hr'
      rw [hsh] at hle
      have hp'z : p' = z := by simpa [SKSharp.Mean.chart] using hp'
      rw [hp'z] at hle
      have hmem : r' ∈ (0 :: R.freeSlots).toFinset := List.mem_toFinset.mpr hr'
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans
        (Finset.single_le_sum
          (f := fun r => x.W^2 * SKSharp.Heat.Spine.farEnvelope x.D f.ht.1 x.W 2 2 z z
            (σ (SKSharp.Mean.slot R j)) (σ r)) hnn hmem)
    · have h0 : c.taggedCross f R (SKSharp.Mean.chart z) σ i j 2 = 0 := by
        simp [SKSharp.ShortPanel.taggedCross, hleg]
      rw [h0, mul_zero]
      exact Finset.sum_nonneg hnn

  have hall : ∀ᵐ z ∂x.η₀, z ∈ SKSharp.Mean.carrier x ∧ ∀ y ∈ R.freeSlots, σ y ≠ z := by
    refine (hbase.mono fun z hz => hz.1).and ?_
    refine (Filter.eventually_all_finite (List.finite_toSet R.freeSlots)).2 fun y _ => ?_
    have hc : ∀ᵐ z ∂x.η₀, z ∈ ({σ y}ᶜ : Set Level) := compl_mem_ae_iff.mpr (hatom (σ y))
    filter_upwards [hc] with z hz
    exact fun h => hz (Set.mem_singleton_iff.mpr h.symm)
  have hmain : ∀ᵐ z ∂x.η₀,
      x.W^2 * c.taggedCross f R (SKSharp.Mean.chart z) σ i j 2 ≤
        ∑ r ∈ (0 :: R.freeSlots).toFinset,
          x.W^2 * SKSharp.Heat.Spine.farEnvelope x.D f.ht.1 x.W 2 2 z z
            (σ (SKSharp.Mean.slot R j)) (σ r) :=
    hall.mono fun z hz => hpoint z hz.1 hz.2
  refine Majorant.enlarge (Majorant.mono hsum ?_) (le_of_eq (by ring))
  exact hmain

end SKSharp.Short.Proofs
