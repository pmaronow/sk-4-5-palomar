module
public import SidesFinite

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {I Ω : Type*} [Nonempty I] {m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : I → Ω → ℝ} {n : ℕ} {B C : ℝ}
open Flank
open scoped Topology

theorem envelope (hf : ∀ i, Measurable (F i)) (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C)
    (hp : ∀ (t : Finset I) (ht : t.Nonempty), MomentBound P n (t.sup' ht F) B) :
    ∃ U, MomentBound P n U B ∧ (∀ ω, U ω ∈ Icc (0:ℝ) C) ∧
      ∀ i, F i ≤ᵐ[P] U := by
  classical
  obtain ⟨s,hs,hm,hle⟩ := approximate (P := P) hf hb
  let f j := (s j).sup' (hs j) F
  let g ω := ⨆ j, f j ω
  have hfm (j) : Measurable (f j) := Finset.measurable_sup' _ fun i _ => hf i
  have hg : Measurable g := Measurable.iSup hfm
  have hfr (j) (ω) : f j ω ∈ Icc (0:ℝ) C := sup_range hb (hs j) ω
  have hbd (ω) : BddAbove (range fun j => f j ω) :=
    ⟨C,forall_mem_range.mpr fun j => (hfr j ω).2⟩
  have hr (ω) : g ω ∈ Icc (0:ℝ) C :=
    ⟨(hfr 0 ω).1.trans (le_ciSup (hbd ω) 0),ciSup_le fun j => (hfr j ω).2⟩
  have hgb : MemLp g ⊤ P := MemLp.of_bound hg.aestronglyMeasurable C
    (.of_forall fun ω => (Real.norm_of_nonneg (hr ω).1).trans_le (hr ω).2)
  have ht (ω) : Tendsto (fun j => f j ω) atTop (𝓝 (g ω)) :=
    tendsto_atTop_ciSup (fun j k hjk => Finset.sup'_mono F (hm hjk) (hs j) ω) (hbd ω)
  refine ⟨g,⟨hgb,(hp _ (hs 0)).nonneg,?_⟩,hr,?_⟩
  · have hl := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun j ω => |f j ω|^n) (f := fun ω => |g ω|^n) (fun _ => C^n)
      (fun j => ((hfm j).abs.pow_const n).aestronglyMeasurable) (integrable_const _)
      (fun j => .of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity),abs_of_nonneg (hfr j ω).1]
        exact pow_le_pow_left₀ (hfr j ω).1 (hfr j ω).2 _)
      (.of_forall fun ω => (ht ω).abs.pow n)
    exact le_of_tendsto' hl fun j => (hp _ (hs j)).bound
  intro i
  have hi : Integrable (F i) P := Integrable.of_bound (hf i).aestronglyMeasurable C
    (.of_forall fun ω => (Real.norm_of_nonneg (hb i ω).1).trans_le (hb i ω).2)
  have hgi := hgb.integrable le_top
  have hl := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun j ω => max (F i ω) (f j ω)) (f := fun ω => max (F i ω) (g ω)) (fun _ => C)
    (fun j => ((hf i).max (hfm j)).aestronglyMeasurable) (integrable_const _)
    (fun j => .of_forall fun ω => by
      rw [Real.norm_of_nonneg ((hb i ω).1.trans (le_max_left _ _))]
      exact max_le (hb i ω).2 (hfr j ω).2)
    (.of_forall fun ω => tendsto_const_nhds.max (ht ω))
  have huv : (∫ ω, max (F i ω) (g ω) ∂P) ≤ ∫ ω, g ω ∂P := by
    refine le_of_tendsto' hl fun j => ?_
    have h := hle (insert i (s j)) (Finset.insert_nonempty _ _)
    rw [Finset.sup'_insert (hs j)] at h
    exact h
  have hsub := (hi.sup hgi).sub hgi
  have hz := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (F i ⊔ g) - g from fun ω => sub_nonneg.mpr (le_max_right _ _)) hsub).mp
  have he : (∫ ω, ((F i ⊔ g) - g) ω ∂P) = 0 := by
    apply le_antisymm _ (integral_nonneg fun ω => sub_nonneg.mpr (le_max_right _ _))
    exact (integral_sub' (hi.sup hgi) hgi).trans_le (sub_nonpos.mpr huv)
  filter_upwards [hz he] with ω hω
  exact le_trans (le_max_left _ _) (sub_eq_zero.mp hω).le

theorem maximal_ae [LinearOrder I] {m : I → MeasurableSpace Ω} {G : Ω → ℝ}
    (hm : Monotone m) (h₀ : ∀ i, m i ≤ m₀) (hf : ∀ i, Measurable[m i] (F i))
    (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C) (hg : MomentBound P (n+2) G B)
    (hd : ∀ i, Tested P (m i) (F i) G) :
    ∃ U, MomentBound P (n+2) U (2*B) ∧ (∀ ω, U ω ∈ Icc (0:ℝ) C) ∧
      ∀ i, F i ≤ᵐ[P] U :=
  envelope (fun i => (hf i).mono (h₀ i) le_rfl) hb (Flank.finite hm h₀ hf hb hg hd)

end
end SKSharp.Sides
