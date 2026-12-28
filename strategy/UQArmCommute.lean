module
public import PlacementCount
public import KCompactRunIntegrate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open SKSharp.Heat CompactShape Placement
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

variable {X : Type}

def TwoArmTestMeasurable (F : CompactTree X → CompactTree X → ℝ) : Prop :=
  ∀ S T : CompactShape X,
    Measurable (fun z : clocks S × clocks T => F (CompactShape.realize S z.1) (CompactShape.realize T z.2))

namespace TwoArmTestMeasurable

theorem flip {F : CompactTree X → CompactTree X → ℝ} (hF : TwoArmTestMeasurable F) :
    TwoArmTestMeasurable (fun T S => F S T) :=
  fun S T => (hF T S).comp measurable_swap

theorem fixed_left {F : CompactTree X → CompactTree X → ℝ} (hF : TwoArmTestMeasurable F)
    (S : CompactTree X) : TreeTestMeasurable (fun (_ : Unit) T => F S T) := by
  intro T
  have h : Measurable (fun z : Unit × clocks T => ((shapeOf S).2,z.2)) :=
    measurable_const.prodMk measurable_snd
  simpa only [Function.comp_def,realize_shapeOf] using (hF (shapeOf S).1 T).comp h

theorem run_right {F : CompactTree X → CompactTree X → ℝ} (hF : TwoArmTestMeasurable F)
    (w : CompactWeights) [IsFiniteMeasure w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (q : ClockLevel) (xs : List X) (T : CompactTree X) :
    TreeTestMeasurable (fun (_ : Unit) S => T.run w q xs (F S)) := by
  intro S
  let g (s : clocks S) (V : CompactTree X) := F (CompactShape.realize S s) V
  have hg : TreeTestMeasurable g := hF S
  exact ((hg.run_each w hL hR q xs).eval T).comp measurable_snd

end TwoArmTestMeasurable

private theorem treeTest_integrateSlots {f : Times → CompactTree X → ℝ}
    (hf : TreeTestMeasurable f) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : List ClockLevel) :
    TreeTestMeasurable (fun σ T => integrateSlots ν (fun τ => f τ T) s σ) := by
  induction s with
  | nil => exact hf
  | cons u s ih =>
    intro T
    have hv : Measurable (fun z : (Times × clocks T) × ClockLevel =>
        (Function.update z.1.1 u z.2,z.1.2)) := by
      exact (((measurable_update' (a := u)).comp (measurable_fst.fst.prodMk measurable_snd))).prodMk
        measurable_fst.snd
    exact (((ih T).comp hv).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

private theorem integrateSlots_bound_const (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (s : List ClockLevel) (f : Times → ℝ) {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ τ, ‖f τ‖ ≤ C) (σ : Times) :
    ‖integrateSlots ν f s σ‖ ≤ C*(ν.real univ)^s.length := by
  induction s generalizing σ with
  | nil => simpa only [integrateSlots,List.length_nil,pow_zero,mul_one] using hf σ
  | cons u s ih =>
    rw [integrateSlots]
    exact (norm_integral_le_of_norm_le_const (.of_forall fun r => ih (Function.update σ u r))).trans_eq
      (by simp [List.length_cons,pow_succ,mul_assoc])

private theorem run_integrateSlots (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right) (q : ClockLevel) (xs : List X) (T : CompactTree X)
    {F : Times → CompactTree X → ℝ} (hF : TreeTestMeasurable F) (hFb : ∀ σ T, ‖F σ T‖ ≤ C)
    (s : List ClockLevel) (σ : Times) :
    T.run w q xs (fun U => integrateSlots ν (fun τ => F τ U) s σ) =
      integrateSlots ν (fun τ => T.run w q xs (F τ)) s σ := by
  induction s generalizing σ with
  | nil => rfl
  | cons u s ih =>
    let K (r : ClockLevel) (U : CompactTree X) :=
      integrateSlots ν (fun τ => F τ U) s (Function.update σ u r)
    have hK : TreeTestMeasurable K := by
      intro A
      exact (treeTest_integrateSlots hF ν s A).comp (((measurable_update σ (a := u)).comp measurable_fst).prodMk measurable_snd)
    have hk (r : ClockLevel) (U : CompactTree X) : ‖K r U‖ ≤ C*(ν.real univ)^s.length :=
      integrateSlots_bound_const ν s (fun τ => F τ U) hC (fun τ => hFb τ U) _
    change T.run w q xs (fun U => ∫ r, K r U ∂ν) =
      ∫ r, integrateSlots ν (fun τ => T.run w q xs (F τ)) s (Function.update σ u r) ∂ν
    rw [T.run_integral_bounded ν w hw (by positivity : 0 ≤ C*(ν.real univ)^s.length) hL hR q xs K hK hk]
    exact integral_congr_ae (.of_forall fun r => ih (Function.update σ u r))

private theorem finite_run_add (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m A B : ℝ} (hw : w.Bounded b m) (hA : 0 ≤ A)
    (hL : Measurable w.left) (hR : Measurable w.right) (q : ClockLevel) (xs : List X) (T : CompactTree X)
    {f g : CompactTree X → ℝ} (hf : TreeTestMeasurable (fun (_ : Unit) => f))
    (hg : TreeTestMeasurable (fun (_ : Unit) => g)) (hfB : ∀ U, ‖f U‖ ≤ A) (hgB : ∀ U, ‖g U‖ ≤ B) :
    T.run w q xs (fun U => f U + g U) = T.run w q xs f+T.run w q xs g := by
  have hN : TreeTestMeasurable (fun (_ : Unit) U => -g U) := fun V => (hg V).neg
  have hNB (U : CompactTree X) : ‖-g U‖ ≤ B := by simpa only [norm_neg] using hgB U
  have h := T.run_static_sub w hw hA hL hR q xs f (fun U => -g U) hf hN hfB hNB
  have hNeg : T.run w q xs (fun U => -g U) = -T.run w q xs g := by
    simpa only [neg_one_mul] using T.run_mulConst w q xs g (-1)
  rwa [hNeg,sub_neg_eq_add,show (fun U => f U- -g U) = (fun U => f U+g U) by
    funext U
    rw [sub_neg_eq_add]] at h

private theorem finite_run_list_sum {I : Type} (l : List I) (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (q : ClockLevel) (xs : List X) (T : CompactTree X) (f : I → CompactTree X → ℝ)
    (hf : ∀ j∈l, TreeTestMeasurable (fun (_ : Unit) => f j))
    (hb : ∀ j∈l, ∃ C : ℝ,0 ≤ C ∧ ∀ U, ‖f j U‖ ≤ C) :
    T.run w q xs (fun U => (l.map (fun j => f j U)).sum) =
      (l.map (fun j => T.run w q xs (f j))).sum := by
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil,zero_mul] using T.run_mulConst w q xs (fun _ => 0) 0
  | cons j l ih =>
    let g (U : CompactTree X) := (l.map (fun i => f i U)).sum
    have hLocal (l' : List I) (hl : l' ⊆ l) (A : CompactShape X) :
        Measurable (fun z : Unit × clocks A => (l'.map (fun i => f i (CompactShape.realize A z.2))).sum) := by
      induction l' with
      | nil => exact measurable_const
      | cons i l' ih =>
        exact (hf i (List.mem_cons_of_mem _ (hl (List.mem_cons_self ..))) A).add
          (ih (fun k hk => hl (List.mem_cons_of_mem _ hk)))
    have hG : TreeTestMeasurable (fun (_ : Unit) => g) := fun A => hLocal l (by intro i hi; exact hi) A
    have hBound (l' : List I) (hl : l' ⊆ l) : ∃ C : ℝ, 0 ≤ C ∧
        ∀ U, ‖(l'.map (fun i => f i U)).sum‖ ≤ C := by
      induction l' with
      | nil => exact ⟨0,le_rfl,fun _ => by simp⟩
      | cons i l' ih =>
        obtain ⟨a,ha,hA⟩ := hb i (List.mem_cons_of_mem _ (hl (List.mem_cons_self ..)))
        obtain ⟨c,hc,hC⟩ := ih (fun k hk => hl (List.mem_cons_of_mem _ hk))
        exact ⟨a+c,add_nonneg ha hc,fun U => (norm_add_le _ _).trans (add_le_add (hA U) (hC U))⟩
    obtain ⟨A,hA,hAb⟩ := hb j (List.mem_cons_self ..)
    obtain ⟨B,_,hBb⟩ := hBound l (by intro i hi; exact hi)
    rw [List.map_cons,List.sum_cons,show (fun U => ((j::l).map (fun i => f i U)).sum) =
      (fun U => f j U+g U) by rfl]
    rw [finite_run_add w hw hA hL hR q xs T (hf _ (List.mem_cons_self ..)) hG hAb hBb]
    exact congrArg (_+·) (ih (fun i hi => hf i (List.mem_cons_of_mem _ hi))
      (fun i hi => hb i (List.mem_cons_of_mem _ hi)))

private theorem route_factor_measurable (w : CompactWeights)
    (hL : Measurable w.left) (hR : Measurable w.right) (R : Route X) :
    Measurable (R.factor w) := by
  unfold Route.factor
  induction R.draws with
  | nil => exact measurable_const
  | cons d ds ih => exact (d.measurable_gate hL hR).mul ih

private theorem twoArmRoute_test (w : CompactWeights) (hL : Measurable w.left)
    (hR : Measurable w.right) {F : CompactTree X → CompactTree X → ℝ}
    (hF : TwoArmTestMeasurable F) (R : Route X) :
    TreeTestMeasurable (fun σ V => R.factor w σ * F (R.tree.retimeClocks σ) V) := by
  intro T
  have hm : Measurable (fun σ : Times => mapClocks σ (shapeOf R.tree).1 (shapeOf R.tree).2) :=
    times_measurable _ _
  have h := (hF (shapeOf R.tree).1 T).comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have h' : Measurable (fun z : Times × clocks T =>
      F (R.tree.retimeClocks z.1) (CompactShape.realize T z.2)) := by
    simpa only [Function.comp_def,realize_mapClocks_retime,realize_shapeOf] using h
  exact ((route_factor_measurable w hL hR R).comp measurable_fst).mul h'

set_option maxHeartbeats 1800000 in

theorem independent_child_runs_commute (w W : CompactWeights)
    [IsFiniteMeasure w.free] [IsFiniteMeasure W.free] {b m B M C : ℝ}
    (hw : w.Bounded b m) (hW : W.Bounded B M)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (hL' : Measurable W.left) (hR' : Measurable W.right)
    (a q : ClockLevel) (S T : CompactTree X) (xs : List (X × ClockLevel)) (ys : List X)
    (hUnused : Unused a S xs) (σ : Times)
    {F : CompactTree X → CompactTree X → ℝ} (hF : TwoArmTestMeasurable F)
    (hC : 0 ≤ C) (hB : ∀ U V, ‖F U V‖ ≤ C) :
    (S.retimeClocks σ).run w (σ a) (xs.map Prod.fst) (fun U => T.run W q ys (F U)) =
       T.run W q ys (fun V => (S.retimeClocks σ).run w (σ a) (xs.map Prod.fst) (fun U => F U V)) := by
  let R := routes a xs S
  let G (P : Route X) (τ : Times) (V : CompactTree X) := P.factor w τ*F (P.tree.retimeClocks τ) V
  let J (P : Route X) (V : CompactTree X) := integrateSlots w.free (fun τ => G P τ V) P.freeSlots σ
  let C' := compactRunEnvelope (1+B+M) C ys.length T.size
  let D' := (1+(1+((S.size+2*xs.length:ℕ):ℝ))*b)^xs.length*C
  have hC' : 0 ≤ C' :=
    compactRunEnvelope_nonneg (by have := hW.b_nonneg; have := hW.m_nonneg; positivity) hC _ _
  have hD' : 0 ≤ D' := by have := hw.b_nonneg; unfold D'; positivity
  have hFb (P : Route X) (hP : P∈R) (τ : Times) (V : CompactTree X) : ‖G P τ V‖ ≤ D' := by
    unfold G D'
    rw [norm_mul,P.factor_eq]
    split
    · exact mul_le_mul (route_coeff_bound hw hP τ) (hB _ _) (norm_nonneg _) (by
        have := hw.b_nonneg
        positivity)
    · rw [norm_zero,zero_mul]
      exact hD'
  have hFm (P : Route X) : TreeTestMeasurable (G P) := twoArmRoute_test w hL hR hF P
  have hJm (P : Route X) : TreeTestMeasurable (fun (_ : Unit) => J P) := by
    intro A
    exact (treeTest_integrateSlots (hFm P) w.free P.freeSlots A).comp
      (measurable_const (a := σ) |>.prodMk (measurable_snd (α := Unit)))
  have hJb (P : Route X) (hP : P∈R) : ∃ D, 0 ≤ D ∧ ∀ V, ‖J P V‖ ≤ D := by
    refine ⟨D'*(w.free.real univ)^P.freeSlots.length,by positivity,fun V => ?_⟩
    exact integrateSlots_bound_const w.free P.freeSlots (fun τ => G P τ V) hD' (fun τ => hFb P hP τ V) σ
  have hGroup (P : Route X) (hP : P∈R) :
      integrateSlots w.free (P.panel w (fun U => T.run W q ys (F U))) P.freeSlots σ =
        T.run W q ys (J P) := by
    rw [show P.panel w (fun U => T.run W q ys (F U)) =
      (fun τ => T.run W q ys (G P τ)) by
        funext τ
        unfold Route.panel G
        rw [CompactTree.run_mulConst]]
    exact (run_integrateSlots w.free W hW hD' hL' hR' q ys T (hFm P)
      (hFb P hP) P.freeSlots σ).symm
  rw [run_panels hw hL hR (hF.run_right W hL' hR' q ys T) hC'
    (fun U => T.run_bound W hW hC q ys (F U) (hB U) T.size le_rfl) hUnused σ]
  calc
    _ = (R.map (fun P => T.run W q ys (J P))).sum :=
      congrArg List.sum (List.map_congr_left hGroup)
    _ = T.run W q ys (fun V => (R.map (fun P => J P V)).sum) :=
      (finite_run_list_sum R W hW hL' hR' q ys T J (fun P _ => hJm P) hJb).symm
    _ = _ := by
      congr 1
      funext V
      exact (run_panels hw hL hR (hF.flip.fixed_left V) hC (fun U => hB U V) hUnused σ).symm

end
end SKSharp.UpperFlank
