module
public import Mathlib

@[expose] public section

open Filter Set
open scoped Topology

namespace SKSharp.Heat

theorem hasDerivAt_moving {E : Type*} [PseudoMetricSpace E] {U : Set ℝ}
    {f : ℝ → E → ℝ} {A : ℝ × E → ℝ} {y : ℝ → E} {s B : ℝ}
    (hU : IsOpen U) (hs : s ∈ U) (hy : ContinuousAt y s)
    (hpart : ∀ t ∈ U, ∀ z, HasDerivAt (fun q => f q z) (A (t,z)) t)
    (hc : ContinuousAt A (s,y s)) (hfrozen : HasDerivAt (fun t => f s (y t)) B s) :
    HasDerivAt (fun t => f t (y t)) (A (s,y s)+B) s := by
  let g := fun t => f t (y t)-f s (y t)
  have hg : HasDerivAt g (A (s,y s)) s := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hnear⟩ := Metric.tendsto_nhds_nhds.mp hc.tendsto ε hε
    obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hs)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s hR),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ),
      nhdsWithin_le_nhds (hy.tendsto (Metric.ball_mem_nhds (y s) hδ)),
      self_mem_nhdsWithin] with t htR htδ hyt ht
    have htne : t ≠ s := ht
    have hdist (c : ℝ) (hct : c ∈ uIcc s t) : dist c s ≤ dist t s := by
      rw [dist_comm c s, dist_comm t s]
      exact Real.dist_left_le_of_mem_uIcc hct
    have hinc : uIcc s t ⊆ U := fun c hct => hRU ((hdist c hct).trans_lt htR)
    have heq : ∃ c ∈ uIcc s t, A (c,y t) = slope g s t := by
      have he : slope g s t = slope (fun q => f q (y t)) s t := by
        simp [g,slope_def_field]
      rw [he]
      rcases lt_or_gt_of_ne htne with ht'|ht'
      · rw [uIcc_of_ge ht'.le] at hinc ⊢
        have hfc : ContinuousOn (fun q => f q (y t)) (Icc t s) :=
          fun q hq => (hpart q (hinc hq) (y t)).continuousAt.continuousWithinAt
        obtain ⟨c,hct,hc'⟩ := exists_hasDerivAt_eq_slope (fun q => f q (y t))
          (fun q => A (q,y t)) ht' hfc
          (fun q hq => hpart q (hinc (Ioo_subset_Icc_self hq)) (y t))
        rw [slope_comm]
        exact ⟨c,Ioo_subset_Icc_self hct,hc'.trans (slope_def_field (fun q => f q (y t)) t s).symm⟩
      · rw [uIcc_of_le ht'.le] at hinc ⊢
        have hfc : ContinuousOn (fun q => f q (y t)) (Icc s t) :=
          fun q hq => (hpart q (hinc hq) (y t)).continuousAt.continuousWithinAt
        obtain ⟨c,hct,hc'⟩ := exists_hasDerivAt_eq_slope (fun q => f q (y t))
          (fun q => A (q,y t)) ht' hfc
          (fun q hq => hpart q (hinc (Ioo_subset_Icc_self hq)) (y t))
        exact ⟨c,Ioo_subset_Icc_self hct,hc'.trans (slope_def_field (fun q => f q (y t)) s t).symm⟩
    obtain ⟨c,hct,hce⟩ := heq
    rw [← hce]
    apply hnear
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(hdist c hct).trans_lt htδ,hyt⟩
  convert hg.add hfrozen using 1
  funext t
  exact (sub_add_cancel (f t (y t)) (f s (y t))).symm

theorem hasDerivAt_finset_shifts {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (F : E → ℝ) (K : ι → E) (dF : ι → E → ℝ)
    (b b' : ι → ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hline : ∀ i z q, HasDerivAt (fun x : ℝ => F (z+x • K i)) (dF i (z+q • K i)) q)
    (hc : ∀ i, Continuous (dF i)) (hb : ∀ i q, q ∈ U → HasDerivAt (b i) (b' i q) q)
    (hbc : ∀ i, ContinuousOn (b' i) U) (H : E) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun q => F (H + ∑ i ∈ s, b i q • K i))
      (∑ i ∈ s, b' i t * dF i (H + ∑ j ∈ s, b j t • K j)) t := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => simpa only [Finset.sum_empty, add_zero] using hasDerivAt_const t (F H)
  | insert a s ha ih =>
    let y := fun q => H + ∑ i ∈ s, b i q • K i
    let f := fun q (z : E) => F (z + b a q • K a)
    let A := fun p : ℝ × E => b' a p.1 * dF a (p.2+b a p.1 • K a)
    have hy : ContinuousAt y t := by
      apply continuousAt_const.add
      exact tendsto_finsetSum _ fun i _ => ((hb i t ht).continuousAt.smul continuousAt_const).tendsto
    have hpart (q : ℝ) (hq : q ∈ U) (z : E) : HasDerivAt (fun x => f x z) (A (q,z)) q := by
      simpa only [f,A, Function.comp_def,mul_comm] using
        (hline a z (b a q)).comp q (hb a q hq)
    have hAc : ContinuousAt A (t,y t) := by
      have h₁ : ContinuousAt (fun p : ℝ × E => b' a p.1) (t,y t) :=
        ((hbc a).continuousAt (hU.mem_nhds ht)).comp continuous_fst.continuousAt
      have h₂ : ContinuousAt (fun p : ℝ × E => b a p.1) (t,y t) :=
        (hb a t ht).continuousAt.comp continuous_fst.continuousAt
      exact h₁.mul ((hc a).continuousAt.comp
        (continuous_snd.continuousAt.add (h₂.smul continuousAt_const)))
    have hfrozen : HasDerivAt (fun q => f t (y q))
        (∑ i ∈ s, b' i t * dF i (y t + b a t • K a)) t := by
      have hshift (q : ℝ) : H + b a t • K a + ∑ i ∈ s, b i q • K i = y q + b a t • K a := by
        dsimp only [y]
        abel
      simpa only [hshift, f] using ih (H+b a t • K a)
    simp only [Finset.sum_insert ha]
    have hsump (q : ℝ) : H + (b a q • K a + ∑ i ∈ s, b i q • K i) = y q + b a q • K a := by
      dsimp only [y]
      abel
    simpa only [hsump,f,A] using hasDerivAt_moving hU ht hy hpart hAc hfrozen

end SKSharp.Heat
