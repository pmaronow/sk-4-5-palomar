module
public import SKUpper.Marked.SubdivisionObservedTransport

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace SKUpper.Subdivision

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

private theorem treeContinuation_advance_at {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d)
    (g : Couplings m) (x : Fin m → ℝ) (a b : Level)
    (ha : q (d + 1) = a) (hb : q d = b)
    (h : Measurable (fun w : VectorBrownianSample m => (g, edgeField R a x w b))) :
    treeContinuation R g q (.advance T) x =
      (freshEdge R g a b x) ⊗ₘ
        (rowRecordKernel R q (rowScheduleKernel R q) T).comap
          (fun w => (g, edgeField R a x w b)) h := by
  subst a
  subst b
  exact treeContinuation_advance_compProd R hR q hq T g x h

private theorem prependObservedPaths_split {m : ℕ} {I : Type} (R : CascadeRow m)
    (a b c : Level) (hbc : b ≤ c) (x : Fin m → ℝ) (u v : VectorBrownianSample m)
    (child : I → Configuration m × (Level → Fin m → ℝ)) :
    prependObservedPaths b (observedSegment R a b x u)
        (prependObservedPaths c (observedSegment R b c (edgeField R a x u b) v) child) =
      prependObservedPaths c (splitObservedSegment R a b c x (u,v)) child := by
  funext i
  unfold prependObservedPaths
  refine Prod.ext rfl ?_
  funext r
  by_cases hr : r ≤ b
  · simp only [splitObservedSegment, ite_eq_left hr, ite_eq_left (hr.trans hbc)]
  · simp only [splitObservedSegment, ite_eq_right hr]

set_option maxHeartbeats 650000 in

theorem observePaths_doubleAdvance {m d : ℕ} {I : Type} (glue : RowPathCompositionStatement)
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (q p : ℕ → Level) (hq : Antitone q) (hp : Antitone p)
    (T : FiniteTerminalGenealogy d) (label : I → SpinAddress T) (x : Fin m → ℝ)
    (hbelow : ∀ j ≤ d, p j = q j) (htop : p (d + 2) = q (d + 1)) :
    (treeContinuation R g p (.advance (.advance T)) x).map
        (observePaths R p (.advance (.advance T)) label x) =
      (treeContinuation R g q (.advance T) x).map (observePaths R q (.advance T) label x) := by
  let W := VectorBrownianSample m
  let a := q (d + 1)
  let b := p (d + 1)
  let c := q d
  have hc : p d = c := hbelow d le_rfl
  have hab : a ≤ b := by
    change q (d + 1) ≤ p (d + 1)
    rw [← htop]
    exact hp (Nat.le_succ (d + 1))
  have hbc : b ≤ c := hc ▸ hp (Nat.le_succ d)
  let E : W → RowEntrance m := fun u => (g, edgeField R a x u b)
  have hE : Measurable E := measurable_const.prodMk
    ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id))
  let finalSingle : W → Fin m → ℝ := fun u => edgeField R a x u c
  let finalSplit : W × W → Fin m → ℝ :=
    fun uv => edgeField R b (E uv.1).2 uv.2 c
  have hsingle : Measurable finalSingle :=
    (measurable_edgeField_fixed R a c).comp (measurable_const.prodMk measurable_id)
  have hsplit : Measurable finalSplit :=
    (measurable_edgeField_fixed R b c).comp ((hE.snd.comp measurable_fst).prodMk measurable_snd)
  let κ : Kernel (Fin m → ℝ) (Records (VectorBrownianSample m) (Configuration m) T) :=
    (rowRecordKernel R q (rowScheduleKernel R q) T).comap (fun y => (g,y))
      (measurable_const.prodMk measurable_id)
  let K : Kernel W W := (rowScheduleKernel R p d).comap E hE
  have := rowRecordKernel_markov_admissible R hR p hp T
  have := rowRecordKernel_markov_admissible R hR q hq T
  have := rowScheduleKernel_markov_admissible R hR p hp d
  have : IsMarkovKernel K := by unfold K; infer_instance
  have : IsMarkovKernel κ := by unfold κ; infer_instance
  have : IsMarkovKernel (κ.comap finalSplit hsplit) := Kernel.IsMarkovKernel.comap _ _
  have hK (u : W) : K u = freshEdge R g b c (E u).2 := by
    unfold K
    rw [Kernel.comap_apply, rowScheduleKernel_apply_admissible R hR p d (E u), hc]
  have hchildren :
      (rowRecordKernel R p (rowScheduleKernel R p) (.advance T)).comap E hE =
      K ⊗ₖ κ.comap finalSplit hsplit := by
    apply Kernel.ext
    intro u
    rw [Kernel.comap_apply, rowRecordKernel_apply_admissible R hR p hp]
    change treeContinuation R g p (.advance T) (E u).2 = _
    have hV : Measurable (fun v : W => (g, edgeField R b (E u).2 v c)) := measurable_const.prodMk
      ((measurable_edgeField_fixed R b c).comp (measurable_const.prodMk measurable_id))
    rw [treeContinuation_advance_at R hR p hp T g (E u).2 b c rfl hc hV,
      Kernel.compProd_apply_eq_compProd_sectR, hK u]
    congr 1
    apply Kernel.ext
    intro v
    change rowRecordKernel R p (rowScheduleKernel R p) T (g,finalSplit (u,v)) =
      rowRecordKernel R q (rowScheduleKernel R q) T (g,finalSplit (u,v))
    rw [rowRecordKernel_apply_admissible R hR p hp,
      rowRecordKernel_apply_admissible R hR q hq]
    exact treeContinuation_congr_levels R g p q T hbelow _
  have hrawSplit : treeContinuation R g p (.advance (.advance T)) x =
      (((freshEdge R g a b x) ⊗ₘ K) ⊗ₘ κ.comap finalSplit hsplit).map
        MeasurableEquiv.prodAssoc := by
    rw [treeContinuation_advance_at R hR p hp (.advance T) g x a b htop rfl hE,
      hchildren, Measure.compProd_assoc']
  have hrawSingle : treeContinuation R g q (.advance T) x =
      (freshEdge R g a c x) ⊗ₘ κ.comap finalSingle hsingle := by
    rw [treeContinuation_advance_at R hR q hq T g x a c rfl rfl (measurable_const.prodMk hsingle)]
    rfl
  let F := observedSegment R a c x
  let G := splitObservedSegment R a b c x
  let render (s : (Level → Fin m → ℝ) × Records (VectorBrownianSample m) (Configuration m) T) :=
    prependObservedPaths c s.1 (observePaths R q T label (s.1 c) s.2)
  have hF : Measurable F :=
    Measurable.of_eval fun r => (measurable_edgeField_fixed R a _).comp
      (measurable_const.prodMk measurable_id)
  have hG : Measurable G := measurable_splitObservedSegment R a b c x
  have hRender : Measurable render := by
    have hstate : Measurable (fun s : (Level → Fin m → ℝ) ×
        Records (VectorBrownianSample m) (Configuration m) T => (s.1 c,s.2)) :=
      ((measurable_pi_apply c).comp measurable_fst).prodMk measurable_snd
    have hchild : Measurable (fun s : (Level → Fin m → ℝ) ×
        Records (VectorBrownianSample m) (Configuration m) T =>
        observePaths R q T label (s.1 c) s.2) :=
      (measurable_observePaths R q T label).comp hstate
    apply Measurable.of_eval
    intro i
    have hchildi := (measurable_pi_apply i).comp hchild
    refine hchildi.fst.prodMk (Measurable.of_eval ?_)
    intro r
    by_cases hr : r ≤ c
    · simp only [ite_eq_left hr]
      exact (measurable_pi_apply r).comp measurable_fst
    · simp only [ite_eq_right hr]
      exact (measurable_pi_apply r).comp hchildi.snd
  have hsingleObs : observePaths R q (.advance T) label x = render ∘ Prod.map F id := by
    funext z
    rw [show z = (z.1,z.2) from rfl, observePaths_advance]
    change prependObservedPaths c (F z.1) (observePaths R q T label (finalSingle z.1) z.2) =
      prependObservedPaths c (F z.1) (observePaths R q T label (F z.1 c) z.2)
    simp [F, finalSingle, observedSegment, max_eq_right (hab.trans hbc)]
  have hsplitObs :
      observePaths R p (.advance (.advance T)) label x ∘ MeasurableEquiv.prodAssoc =
        render ∘ Prod.map G id := by
    funext z
    obtain ⟨⟨u,v⟩,w⟩ := z
    change observePaths R p (.advance (.advance T)) label x (u,v,w) = _
    rw [observePaths_advance, observePaths_advance, htop, hc]
    change prependObservedPaths b (observedSegment R a b x u)
      (prependObservedPaths c (observedSegment R b c (E u).2 v)
        (observePaths R p T label (finalSplit (u,v)) w)) = _
    rw [observePaths_congr_levels R p q T hbelow, prependObservedPaths_split R a b c hbc]
    change prependObservedPaths c (G (u,v)) (observePaths R q T label (finalSplit (u,v)) w) =
      prependObservedPaths c (G (u,v)) (observePaths R q T label (G (u,v) c) w)
    have hEnd : G (u,v) c = finalSplit (u,v) := splitObservedSegment_final R hab hbc x (u,v)
    rw [hEnd]
  have hSplitMap : Measurable (observePaths R p (.advance (.advance T)) label x) :=
    (measurable_observePaths R p (.advance (.advance T)) label).comp (measurable_const.prodMk measurable_id)
  rw [hrawSingle, hrawSplit, Measure.map_map hSplitMap MeasurableEquiv.prodAssoc.measurable,
    hsingleObs, hsplitObs, ← Measure.map_map hRender (hF.prodMap measurable_id),
    ← Measure.map_map hRender (hG.prodMap measurable_id)]
  exact congrArg (fun μ => μ.map render)
    (rowPathComposition_attach glue R hR g a b c x hab hbc K hK κ hsingle hsplit).symm

end SKUpper.Subdivision
