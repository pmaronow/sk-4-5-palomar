module
public import FlankMax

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

theorem approximate (hf : ∀ i, Measurable (F i)) (hb : ∀ i ω, F i ω ∈ Icc (0:ℝ) C) :
    ∃ (s : ℕ → Finset I) (hs : ∀ n, (s n).Nonempty),
    Monotone s ∧ ∀ (t : Finset I) (ht : t.Nonempty),
      (∫ ω, t.sup' ht F ω ∂P) ≤ ∫ ω, ⨆ n, (s n).sup' (hs n) F ω ∂P := by
  classical
  let S := {r : ℝ | ∃ (t : Finset I) (ht : t.Nonempty), (∫ ω, t.sup' ht F ω ∂P) = r}
  have hne : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_,{i},Finset.singleton_nonempty i,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    refine (integral_mono ((sup_bounded hf hb ht).integrable le_top) (integrable_const C)
      (fun ω => (sup_range hb ht ω).2)).trans_eq ?_
    simp
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sSup hne hbd
  choose t ht he using hs
  let s (n : ℕ) := (Finset.range (n+1)).biUnion t
  have hsub (n) : t n ⊆ s n :=
    fun _ ha => Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),ha⟩
  have hpos (n) := (ht n).mono (hsub n)
  have hmon : Monotone s := by
    intro n j hnj i hi
    obtain ⟨k,hk,hi⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨k,Finset.range_mono (Nat.succ_le_succ hnj) hk,hi⟩
  let f n := (s n).sup' (hpos n) F
  let g ω := ⨆ n, f n ω
  have hg : Measurable g :=
    Measurable.iSup fun n => Finset.measurable_sup' (hpos n) fun i _ => hf i
  have hge (n) (ω) : f n ω ≤ g ω := le_ciSup
    (f := fun j => f j ω) ⟨C,forall_mem_range.mpr fun j => (sup_range hb (hpos j) ω).2⟩ n
  have hgb : MemLp g ⊤ P := by
    refine MemLp.of_bound hg.aestronglyMeasurable C (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg ((sup_range hb (hpos 0) ω).1.trans (hge 0 ω))]
    exact ciSup_le fun j => (sup_range hb (hpos j) ω).2
  refine ⟨s,hpos,hmon,fun v hv => (le_csSup hbd ⟨v,hv,rfl⟩).trans ?_⟩
  exact le_of_tendsto' hu fun n => (he n).symm.trans_le
    (integral_mono ((sup_bounded hf hb (ht n)).integrable le_top) (hgb.integrable le_top)
      fun ω => ((Finset.sup'_mono F (hsub n) (ht n)) ω).trans (hge n ω))

end
end SKSharp.Sides
