module
public import SKUpper.Marked.ContinuationDensityLimit

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace SKUpper

open QuantitativePaper

def retainedEdgeGrid (a b : Level) (n j : ℕ) : Level :=
  projIcc 0 1 zero_le_one
    ((b : ℝ) + (1-(b : ℝ))*(1-((min j n : ℕ) : ℝ)/(n : ℝ)) -
      ((b : ℝ)-(a : ℝ))*((min (j-n) n : ℕ) : ℝ)/(n : ℝ))

theorem retainedEdgeGrid_antitone (a b : Level) (hab : a ≤ b) (n : ℕ) :
    Antitone (retainedEdgeGrid a b n) := by
  intro j k hjk
  apply monotone_projIcc zero_le_one
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ 1-(b : ℝ) := sub_nonneg.mpr b.property.2
  have hab' : 0 ≤ (b : ℝ)-(a : ℝ) := sub_nonneg.mpr hab
  have hj₁ : ((min j n : ℕ) : ℝ) ≤ ((min k n : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right n hjk
  have hj₂ : ((min (j-n) n : ℕ) : ℝ) ≤ ((min (k-n) n : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right n (Nat.sub_le_sub_right hjk n)
  exact sub_le_sub
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right hj₁ hn) 1) hb) _)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj₂ hab') hn)

@[simp] theorem retainedEdgeGrid_zero (a b : Level) (n : ℕ) :
    retainedEdgeGrid a b n 0 = 1 := by
  have hb : (b : ℝ) + (1-(b : ℝ))*(1-((min 0 n : ℕ) : ℝ)/(n : ℝ)) -
      ((b : ℝ)-(a : ℝ))*((min (0-n) n : ℕ) : ℝ)/(n : ℝ) = 1 := by
    simp
  unfold retainedEdgeGrid
  rw [hb, projIcc_of_mem _ (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)]
  rfl

theorem retainedEdgeGrid_middle (a b : Level) {n : ℕ} (hn : 0 < n) :
    retainedEdgeGrid a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold retainedEdgeGrid
  have hb : (b : ℝ) + (1-(b : ℝ))*(1-((min n n : ℕ) : ℝ)/(n : ℝ)) -
      ((b : ℝ)-(a : ℝ))*((min (n-n) n : ℕ) : ℝ)/(n : ℝ) = b := by
    simp [hn']
  rw [hb, projIcc_of_mem _ b.property]

theorem retainedEdgeGrid_end (a b : Level) {n : ℕ} (hn : 0 < n) :
    retainedEdgeGrid a b n (2*n) = a := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold retainedEdgeGrid
  have hj : 2*n-n = n := by omega
  have hle : n ≤ 2*n := by omega
  have ha : (b : ℝ) + (1-(b : ℝ))*(1-((min (2*n) n : ℕ) : ℝ)/(n : ℝ)) -
      ((b : ℝ)-(a : ℝ))*((min (2*n-n) n : ℕ) : ℝ)/(n : ℝ) = a := by
    rw [min_eq_right hle, hj, min_self]
    field_simp
    ring
  rw [ha, projIcc_of_mem _ a.property]

def retainedDyadicEdgeDensity {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (l : ℕ) : VectorBrownianSample m → ℝ :=
  rowMeshDensity R g (retainedEdgeGrid a b (2^l)) (2*(2^l)) (2^l) x

def RetainedDyadicDensityConvergenceStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (g : Couplings m) (a b : Level) (x : Fin m → ℝ), a < b →
    ∀ᵐ w ∂vectorBrownianMeasure m,
      Tendsto (fun l => retainedDyadicEdgeDensity R g a b x l w) atTop
        (𝓝 (rowEdgeDensity R (g,a,b,x) w).toReal)

def RetainedDyadicDensityEnvelopeStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (g : Couplings m) (a b : Level) (x : Fin m → ℝ), a < b →
    ∃ B : VectorBrownianSample m → ℝ, Integrable B (vectorBrownianMeasure m) ∧
      ∀ l, ∀ᵐ w ∂vectorBrownianMeasure m, ‖retainedDyadicEdgeDensity R g a b x l w‖ ≤ B w

theorem freshEdgeMeshLimit_of_retainedDyadic
    (hconv : RetainedDyadicDensityConvergenceStatement)
    (hbound : RetainedDyadicDensityEnvelopeStatement) : FreshEdgeMeshLimitStatement := by
  intro m R hR g a b x hab
  refine ⟨fun l => retainedEdgeGrid a b (2^l), fun l => 2*(2^l), fun l => 2^l,
    ?_, hconv m R hR g a b x hab, hbound m R hR g a b x hab⟩
  intro l
  dsimp only
  have hp : 0 < (2 : ℕ)^l := Nat.pow_pos (by norm_num)
  have hj : 2*(2^l)-2^l = (2 : ℕ)^l := by omega
  exact ⟨retainedEdgeGrid_antitone a b hab.le _, retainedEdgeGrid_zero a b _,
    retainedEdgeGrid_end a b hp, by rw [hj, retainedEdgeGrid_middle a b hp], by omega⟩

end SKUpper
