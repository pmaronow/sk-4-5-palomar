module
public import EnergyWeightedResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def gridWidth (j : ℕ) : ℝ := 1/(vectorDyadicIndex j+1:ℕ)

def gridReal (j i : ℕ) : ℝ := (i:ℝ)/(vectorDyadicIndex j+1:ℕ)

def gridLevel (j i : ℕ) : Paper.Overlap := projIcc 0 1 zero_le_one (gridReal j i)

def gridIndex (j : ℕ) (q : Paper.Overlap) : ℕ := Paper.parisiGridIndex (vectorDyadicIndex j) q

theorem gridIndex_le (j : ℕ) (q : Paper.Overlap) : gridIndex j q ≤ vectorDyadicIndex j+1 := by
  have h := (Paper.parisiGridIndex (vectorDyadicIndex j) q).isLt
  unfold gridIndex
  omega

theorem gridIndex_mono (j : ℕ) : Monotone (gridIndex j) := by
  intro p q hpq
  change Nat.ceil (((vectorDyadicIndex j+1:ℕ):ℝ)*(p:ℝ)) ≤
    Nat.ceil (((vectorDyadicIndex j+1:ℕ):ℝ)*(q:ℝ))
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg _))

theorem gridReal_monotone (j : ℕ) : Monotone (gridReal j) := fun _ _ h => by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem gridReal_nonneg (j i : ℕ) : 0 ≤ gridReal j i := by unfold gridReal; positivity

theorem gridReal_le_one (j i : ℕ) (hi : i ≤ vectorDyadicIndex j+1) : gridReal j i ≤ 1 := by
  unfold gridReal
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hi)

theorem gridLevel_coe (j i : ℕ) (hi : i ≤ vectorDyadicIndex j+1) :
    (gridLevel j i : ℝ) = gridReal j i := by
  unfold gridLevel
  rw [projIcc_of_mem _ ⟨gridReal_nonneg _ _,gridReal_le_one _ _ hi⟩]

theorem gridLevel_gridIndex (j : ℕ) (q : Paper.Overlap) : gridLevel j (gridIndex j q) = roundLevel j q := by
  apply Subtype.ext
  rw [gridLevel_coe j _ (gridIndex_le j q)]
  rfl

theorem gridIndex_gridLevel (j i : ℕ) (hi : i ≤ vectorDyadicIndex j+1) : gridIndex j (gridLevel j i) = i := by
  change Nat.ceil (((vectorDyadicIndex j+1:ℕ):ℝ)*(gridLevel j i:ℝ)) = i
  have he : (((vectorDyadicIndex j+1:ℕ):ℝ)*gridReal j i) = (i:ℝ) := by
    unfold gridReal
    field_simp
  rw [gridLevel_coe j i hi,he,Nat.ceil_natCast]

theorem gridReal_succ_sub (j i : ℕ) : gridReal j (i+1)-gridReal j i = gridWidth j := by
  simp only [gridReal,gridWidth,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]

theorem gridReal_node (μ : Paper.ParisiMeasure) (j i : ℕ) (hi : i ≤ vectorDyadicIndex j+1) :
    (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q (i+1) = gridReal j i := by
  change ((min (i+1-1) (vectorDyadicIndex j+1):ℕ):ℝ)/(vectorDyadicIndex j+1:ℕ) = _
  rw [Nat.add_sub_cancel,min_eq_left hi]
  rfl

theorem roundLevel_eq_right (j i : ℕ) (hi : i < vectorDyadicIndex j+1)
    {x : ℝ} (hx : x ∈ Ioc (gridReal j i) (gridReal j (i+1))) :
    roundLevel j (projIcc 0 1 zero_le_one x) = gridLevel j (i+1) := by
  have hi' : i+1 ≤ vectorDyadicIndex j+1 := by omega
  have hI : x ∈ Icc (0:ℝ) 1 := ⟨(gridReal_nonneg j i).trans hx.1.le,hx.2.trans (gridReal_le_one _ _ hi')⟩
  rw [← gridLevel_gridIndex]
  congr 1
  change Nat.ceil (((vectorDyadicIndex j+1:ℕ):ℝ)*((projIcc _ _ _ x : Paper.Overlap):ℝ)) = i+1
  rw [projIcc_of_mem _ hI,Nat.ceil_eq_iff (by omega)]
  change (i:ℝ) < ((vectorDyadicIndex j+1:ℕ):ℝ)*x ∧
    ((vectorDyadicIndex j+1:ℕ):ℝ)*x ≤ (↑(i+1:ℕ):ℝ)
  exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hx.1,
    by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hx.2⟩

theorem intervalIntegrable_of_global_bound {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
  exact Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)

theorem integral_gridRight (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ vectorDyadicIndex j+1)
    (f : Paper.Overlap → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ q, ‖f q‖ ≤ B) :
    (∫ x in gridReal j a..gridReal j b, f (roundLevel j (projIcc 0 1 zero_le_one x))) =
      ∑ i ∈ Finset.Ico a b, gridWidth j * f (gridLevel j (i+1)) := by
  let F := fun x : ℝ => f (roundLevel j (projIcc 0 1 zero_le_one x))
  have hF : Measurable F := hf.comp ((Paper.measurable_parisiGridRound _).comp continuous_projIcc.measurable)
  have hInt (a b : ℝ) : IntervalIntegrable F volume a b :=
    intervalIntegrable_of_global_bound hF (fun x => hB _) a b
  change (∫ x in gridReal j a..gridReal j b, F x) = _
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hab (fun i _ => hInt _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < vectorDyadicIndex j+1 := (Finset.mem_Ico.mp hi).2.trans_le hb
  have hmono := gridReal_monotone j i.le_succ
  calc
    _ = ∫ x in gridReal j i..gridReal j (i+1), f (gridLevel j (i+1)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hmono
      intro x hx
      exact congrArg f (roundLevel_eq_right j i hi' ⟨hx.1,hx.2.le⟩)
    _ = _ := by rw [intervalIntegral.integral_const,gridReal_succ_sub,smul_eq_mul]

end
end SKSharp.Energy
