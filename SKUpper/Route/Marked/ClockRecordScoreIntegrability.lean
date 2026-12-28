module
public import SKUpper.Route.Marked.ClockNativeRecordScore
import all SKUpper.Route.Marked.ClockProductVertexJets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked
open scoped ContDiff Classical

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private list_map_sum_fin from SKUpper.Route.Marked.ClockProductVertexJets

private def BoundedMeasurable {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C

private theorem BoundedMeasurable.const {Ω : Type} [MeasurableSpace Ω] (c : ℝ) :
    BoundedMeasurable (fun _ : Ω => c) :=
  ⟨measurable_const,‖c‖,norm_nonneg _,fun _ => le_rfl⟩

private theorem BoundedMeasurable.mul {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun z => f z*g z) := by
  rcases hf with ⟨hf,C,hC,hb⟩
  rcases hg with ⟨hg,D,hD,hd⟩
  refine ⟨hf.mul hg,C*D,mul_nonneg hC hD,fun z => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hb z) (hd z) (norm_nonneg _) hC

private theorem BoundedMeasurable.sub {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun z => f z-g z) := by
  rcases hf with ⟨hf,C,hC,hb⟩
  rcases hg with ⟨hg,D,hD,hd⟩
  refine ⟨hf.sub hg,C+D,add_nonneg hC hD,fun z => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hb z) (hd z))

private theorem BoundedMeasurable.sum {Ω J : Type} [MeasurableSpace Ω] (s : Finset J)
    (f : J → Ω → ℝ) (h : ∀ j, BoundedMeasurable (f j)) :
    BoundedMeasurable (fun z => ∑ j ∈ s, f j z) := by
  choose C hC hb using fun j => (h j).2
  refine ⟨Finset.measurable_fun_sum s (fun j _ => (h j).1),∑ j ∈ s, C j,
    Finset.sum_nonneg (fun j _ => hC j),fun z => ?_⟩
  exact (norm_sum_le s (fun j => f j z)).trans (Finset.sum_le_sum fun j _ => hb j z)

private theorem clockRecordCofactor_boundedMeasurable {Ω : Type} [MeasurableSpace Ω]
    (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) (Q : ℕ → ℝ)
    (S : ObservationLeaf T → Ω → ℝ) (M : FiniteCascadeRecordVertex T → Ω → ℝ)
    (F : FiniteCascadeRecordVertex T → ℕ → Ω → ℝ)
    (hS : ∀ i, BoundedMeasurable (S i)) (hM : ∀ v, BoundedMeasurable (M v))
    (hF : ∀ v p, BoundedMeasurable (F v p)) :
    BoundedMeasurable (fun z => clockRecordCofactor a s T Q (fun i => S i z) (fun v => M v z) (fun v p => F v p z)) := by
  let leaves := observationLeaves T
  let charges := finiteCascadeVertexCharges a s T
  let X := Fin leaves.length ⊕ Fin charges.length
  let v : X → FiniteCascadeRecordVertex T := Sum.elim
    (fun p => observationLeafVertex T leaves[p.val]) (fun p => charges[p.val].2)
  let f : X → Ω → ℝ := Sum.elim
    (fun p => S leaves[p.val]) (fun p z => -charges[p.val].1 * M charges[p.val].2 z)
  let future (w : FiniteCascadeRecordVertex T) (z : Ω) := ∑ p ∈ Finset.range w.depth,
    (a p-a (p+1)) * F w p z * (Q (p+1)-Q d)
  let contact (w : FiniteCascadeRecordVertex T) (z : Ω) := (Q w.depth-Q d) * a w.depth * (M w z)^2
  have hf (j : X) : BoundedMeasurable (f j) := by
    cases j with
    | inl j => exact hS _
    | inr j => exact (BoundedMeasurable.const _).mul (hM _)
  have hfi (w : FiniteCascadeRecordVertex T) : BoundedMeasurable (future w) :=
    BoundedMeasurable.sum _ _ (fun p => ((BoundedMeasurable.const _).mul (hF w p)).mul (BoundedMeasurable.const _))
  have hco (w : FiniteCascadeRecordVertex T) : BoundedMeasurable (contact w) := by
    simp only [contact,pow_two]
    exact (BoundedMeasurable.const _).mul ((hM w).mul (hM w))
  have h1 : BoundedMeasurable (fun z => ∑ p : X, ∑ l : X,
      f p z * f l z * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) :=
    BoundedMeasurable.sum _ _ (fun p => BoundedMeasurable.sum _ _ (fun l =>
      ((hf p).mul (hf l)).mul (BoundedMeasurable.const _)))
  have h2 : BoundedMeasurable (fun z => ∑ w : Fin charges.length,
      charges[w.val].1*(Q 0-Q d-future charges[w.val].2 z-contact charges[w.val].2 z)) :=
    BoundedMeasurable.sum _ _ (fun w => (BoundedMeasurable.const _).mul
      (((BoundedMeasurable.const _).sub (hfi charges[w.val].2)).sub (hco charges[w.val].2)))
  have he : (fun z => clockRecordCofactor a s T Q (fun i => S i z) (fun v => M v z) (fun v p => F v p z)) =
      fun z => (∑ p : X, ∑ l : X, f p z * f l z * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) -
        ∑ w : Fin charges.length, charges[w.val].1*(Q 0-Q d-future charges[w.val].2 z-contact charges[w.val].2 z) := by
    funext z
    let fz : X → ℝ := Sum.elim (fun p => S leaves[p.val] z)
      (fun p => -charges[p.val].1 * M charges[p.val].2 z)
    have hfz (p : X) : fz p = f p z := by cases p <;> rfl
    change (∑ p : X, ∑ l : X, fz p * fz l * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) -
      (charges.map (fun w => w.1*(Q 0-Q d-future w.2 z-contact w.2 z))).sum = _
    rw [list_map_sum_fin]
    simp_rw [hfz]
  rw [he]
  exact h1.sub h2

theorem clockFiniteRecordCofactor_control {S I : Type} [Fintype S] [Fintype I] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (K : FiniteStateField S) (Q : ℕ → ℝ) :
    Measurable (clockFiniteRecordCofactor V a s T L K Q) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖clockFiniteRecordCofactor V a s T L K Q z‖ ≤ C := by
  apply clockRecordCofactor_boundedMeasurable a s T Q
  · intro i
    refine ⟨(measurable_of_finite (fun σ : S => K σ)).comp
      ((measurable_observationLeafSpin T i).comp measurable_snd),‖K‖,norm_nonneg _,?_⟩
    intro z
    exact PiLp.norm_apply_le K _
  · intro v
    have hV : Measurable (fun z : FiniteStateField S × Records (FiniteStateField S) S T => v.field z.1 z.2) :=
      v.measurable_field
    have hu := ((contDiff_one_finiteStateGaussianTerminalCascade V a ha L v.depth).continuous_fderiv
      (by norm_num)).clm_apply (continuous_const (y := K))
    refine ⟨hu.measurable.comp hV,‖K‖,norm_nonneg _,fun z => ?_⟩
    simpa only [Real.norm_eq_abs] using finiteStateCascadeFirst_abs_le V a ha L v.depth (v.field z.1 z.2) K
  · intro v p
    have hV : Measurable (fun z : FiniteStateField S × Records (FiniteStateField S) S T => v.field z.1 z.2) :=
      v.measurable_field
    refine ⟨(finiteStateCascadePairMoment_measurable V a ha L (p+1) (v.depth-(p+1)) K K).comp hV,
      ‖K‖*‖K‖,by positivity,fun z => ?_⟩
    simpa only [Real.norm_eq_abs] using finiteStateCascadePairMoment_abs_le V a ha L (p+1) (v.depth-(p+1))
      (v.field z.1 z.2) K K

end SKUpper.Route.MarkedHeat
