module
public import SidesBand

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

omit [IsFiniteMeasure χ] in
theorem finite_cover {ι : Type*} [Fintype ι] {f : T → ℝ} {E : ι → Set T}
    (hm : ∀ i, MeasurableSet (E i))
    (h : ∀ i, Majorant (χ.restrict (E i)) f B)
    (hs : ∀ᵐ z ∂χ, ∃ i, z ∈ E i) :
    Majorant χ f (Fintype.card ι * B) := by
  classical
  choose g hi hc hd using h
  let u i := (E i).indicator (g i)
  have hu (i) : Integrable (u i) χ := (integrable_indicator_iff (hm i)).mpr (hi i)
  refine ⟨fun z => ∑ i, u i z,integrable_finsetSum _ (fun i _ => hu i),?_,?_⟩
  · rw [integral_finsetSum _ (fun i _ => hu i)]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun i => ∫ z, u i z ∂χ) (g := fun _ => B)
        fun i _ => (integral_indicator (hm i) (f := g i)).trans_le (hc i))
  have hd' (i) := (ae_restrict_iff' (hm i)).mp (hd i)
  filter_upwards [hs,ae_all_iff.mpr hd'] with z hz hz'
  obtain ⟨j,hj⟩ := hz
  have h₀ (i) (_ : i ∈ Finset.univ) : 0 ≤ u i z :=
    by
      by_cases he : z ∈ E i
      · exact (hz' i he).1.trans_eq (Set.indicator_of_mem he (g i)).symm
      exact le_of_eq (Set.indicator_of_notMem he (g i)).symm
  refine ⟨Finset.sum_nonneg h₀,?_⟩
  refine (hz' j hj).2.trans ?_
  rw [← Set.indicator_of_mem hj (g j)]
  exact Finset.single_le_sum h₀ (Finset.mem_univ j)

def bin (w : ℝ) (i : ℕ) := Ico ((i:ℝ)*w) ((i+1:ℝ)*w)

lemma mem_bin (hw : 0 < w) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin (⌊1/w⌋₊+1), x ∈ bin w i.val := by
  have h := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hw.le)
  refine ⟨⟨⌊x/w⌋₊,Nat.lt_succ_of_le h⟩,?_,?_⟩
  · exact (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hx.1 hw.le))
  exact (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (x/w))

lemma bin_diam {i : ℕ} {x y : ℝ} (hx : x ∈ bin w i) (hy : y ∈ bin w i) : |x-y| ≤ w := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

lemma bin_card (hw : 0 < w) (hw' : w ≤ 1) :
    (Fintype.card (Fin (⌊1/w⌋₊+1)):ℝ) ≤ 2/w := by
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have ha := Nat.floor_le (div_nonneg zero_le_one hw.le)
  have hb := (one_le_div hw).mpr hw'
  exact (add_le_add ha hb).trans_eq (by ring)

end
end SKSharp.Sides
