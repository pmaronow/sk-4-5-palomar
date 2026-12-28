module
public import SKUpper.MarkedAdapters.AddressedLikelihoodRowV4
public import SKUpper.Route.Marked.ClockContactDegree
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace SKUpper.Route.MarkedHeat

open private Records SubtreeView actionPrimitive pathShare remainingFlow flow_advance flow_fork
  crossing_bounds cut_prefix_for_label edgeLabel exists_label_below labelPath ancestor_of_terminal_prefix
  ancestry_level ancestry_parent' levels_outside_crossing owner_unique
  view_advance view_left view_right primitive_charge_sum vertexCharge_nonnegative
  from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

@[reducible] def originalClockCharges (E : Trial) {k : ℕ} (H : HistoryTree k)
    (F : TreeAddress H.vertices → ℝ) :
    {d : ℕ} → FiniteTerminalGenealogy d → List FieldStep → ℝ
  | _, .leaf, _ => 0
  | _, @FiniteTerminalGenealogy.advance d T, p =>
    let r := p++[.advance]
    let i := (H.contraction.point r).1
    (∫ q in Ioc (H.original.level (d+1)) (H.original.level d), F (i,q) ∂freeMeasure E) +
      originalClockCharges E H F T r
  | d, .fork T U, p => cdf E (H.original.level d)*F (H.contraction.point p) +
    originalClockCharges E H F T (p++[.left]) + originalClockCharges E H F U (p++[.right])

private def clippedAction (E : Trial) {k : ℕ} (H : HistoryTree k) (F : TreeAddress H.vertices → ℝ)
    (i : Fin (H.vertices+1)) (q : Level) : ℝ :=
  actionPrimitive E (fun x => F (i,x))
    (max (H.skeleton.level (H.skeleton.parent i)) (min (H.skeleton.level i) q))

private theorem pathShare_eq_clippedAction (E : Trial) {k : ℕ} (H : HistoryTree k)
    (F : TreeAddress H.vertices → ℝ) {p : List FieldStep} {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d)
    (hlt : H.original.level (d+1) < H.original.level d) :
    let i := (H.contraction.point (p++[.advance])).1
    pathShare H p d (clippedAction E H F) =
      actionPrimitive E (fun x => F (i,x)) (H.original.level d) -
      actionPrimitive E (fun x => F (i,x)) (H.original.level (d+1)) := by
  intro i
  have h₁ : H.skeleton.level (H.skeleton.parent i) ≤ H.original.level (d+1) ∧
      H.original.level d ≤ H.skeleton.level i := crossing_bounds H hp hc hlt
  have hpre := cut_prefix_for_label H hp hc hlt (edgeLabel H.skeleton i) (exists_label_below _ i).choose_spec
  change p++[.advance] <+: labelPath H (edgeLabel H.skeleton i) at hpre
  unfold pathShare
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hpre]
    simp [clippedAction, min_eq_right h₁.2, min_eq_right (hlt.le.trans h₁.2),
      max_eq_right h₁.1, max_eq_right (h₁.1.trans hlt.le)]
  · intro j _ hji
    split
    next h =>
      have hj := ancestor_of_terminal_prefix H _ _ h
      by_cases hu : H.skeleton.level j ≤ H.original.level (d+1)
      · simp [clippedAction, min_eq_left hu, min_eq_left (hu.trans hlt.le)]
      by_cases hl : H.original.level d ≤ H.skeleton.level (H.skeleton.parent j)
      · have hp' := ancestry_level (ancestry_parent' H.skeleton j)
        simp [clippedAction, min_eq_right (hl.trans hp'), min_eq_right (hlt.le.trans (hl.trans hp')),
          max_eq_left hl, max_eq_left (hlt.le.trans hl)]
      · have hhigh := (levels_outside_crossing H d j).resolve_left hu
        exact (hji (owner_unique (exists_label_below H.skeleton j).choose_spec hj
          (lt_of_not_ge hl) hhigh (h₁.1.trans_lt hlt) h₁.2)).elim
    next => rfl
  · simp

private theorem edgeAction_eq_shares (E : Trial) {k : ℕ} (H : HistoryTree k)
    (F : TreeAddress H.vertices → ℝ) (hf : ∀ i, Integrable (fun t => F (i,t)) (freeMeasure E))
    (hpar : ∀ i, F (i,H.skeleton.level (H.skeleton.parent i)) =
      F (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i)))
    {p : List FieldStep} {d : ℕ} (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d) :
    let q := H.original.level
    let a := q (d+1)
    let b := q d
    let i := (H.contraction.point (p++[.advance])).1
    pathShare H p d (clippedAction E H F) =
      cdf E b*F (H.contraction.point (p++[.advance])) - cdf E a*F (H.contraction.point p) -
        ∫ t in Ioc a b, F (i,t) ∂freeMeasure E := by
  intro q a b i
  have ha := H.original.schedule.1 (Nat.le_succ d)
  change a ≤ b at ha
  rcases ha.eq_or_lt with h | h
  · have hpoint := H.contraction.edge p .advance _ _ hp hc
    change (if a=b then _ else _) at hpoint
    rw [ite_eq_left h] at hpoint
    simp [a,b,q] at h
    simp [pathShare,a,b,q,h,hpoint]
  rw [pathShare_eq_clippedAction E H F hp hc h]
  have hb' := (H.contraction.location _ _ hc).2
  have ha' := (H.contraction.location _ _ hp).2
  change (H.contraction.point (p++[.advance])).2 = b at hb'
  change (H.contraction.point p).2 = a at ha'
  have hb'' : F (i,b) = F (H.contraction.point (p++[.advance])) := by
    rw [← hb']
  have ha'' : F (i,a) = F (H.contraction.point p) := by
    have hseg := H.contraction.edge p .advance _ _ hp hc
    change (if a=b then _ else _) at hseg
    rw [ite_eq_right h.ne] at hseg
    rcases hseg.2 with hbranch | ⟨hvertex,_,hparent⟩
    · exact congrArg F (Prod.ext hbranch.symm ha'.symm)
    · have hi : H.skeleton.parent i = (H.contraction.point p).1 := hparent
      have hh : H.skeleton.level (H.skeleton.parent i) = a :=
        (congrArg H.skeleton.level hi).trans (hvertex.symm.trans ha')
      calc
        F (i,a) = F (i,H.skeleton.level (H.skeleton.parent i)) := by rw [hh]
        _ = F (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i)) := hpar i
        _ = F (H.contraction.point p) := congrArg F (Prod.ext hi ((congrArg H.skeleton.level hi).trans hvertex.symm))
  have hset : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic h.le
  have hD : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr fun _ ha hb => hb.1.not_ge ha
  have hi : (∫ t in Iic b, F (i,t) ∂freeMeasure E) =
      (∫ t in Iic a, F (i,t) ∂freeMeasure E) + ∫ t in Ioc a b, F (i,t) ∂freeMeasure E := by
    rw [← hset,setIntegral_union hD measurableSet_Ioc (hf i).integrableOn (hf i).integrableOn]
  change (cdf E b*F (i,b) - ∫ t in Iic b, F (i,t) ∂freeMeasure E) -
    (cdf E a*F (i,a) - ∫ t in Iic a, F (i,t) ∂freeMeasure E) = _
  rw [hi,hb'',ha'']
  ring

private theorem subtreeClockCharges_eq_flow {m k d : ℕ} (E : Trial) {H : HistoryTree k}
    {R : CascadeRow m} {z : RowRecord m k H}
    (F : TreeAddress H.vertices → ℝ) (hf : ∀ i, Integrable (fun t => F (i,t)) (freeMeasure E))
    (hpar : ∀ i, F (i,H.skeleton.level (H.skeleton.parent i)) =
      F (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i)))
    (T : FiniteTerminalGenealogy d) (x) (y : Records m T) (p : List FieldStep) (V : SubtreeView H R z T x y p) :
    originalClockCharges E H F T p =
      (∑ l : SpinAddress T, F (H.contraction.point (p++terminalNode T l))) -
        cdf E (H.original.level d)*F (H.contraction.point p) -
        remainingFlow H (clippedAction E H F) p (H.original.level d) := by
  induction T generalizing x p with
  | leaf =>
    have hm : cdf E (1 : ℝ) = 1 := Paper.parisiCDF_eq_one_of_one_le _ le_rfl
    simp [originalClockCharges,terminalNode,hm,remainingFlow,H.original.schedule.2.1]
  | @advance d T ih =>
    have hp := V.depth []
    have hc := V.depth [.advance]
    simp only [List.append_nil,fieldNodeDepth] at hp hc
    have h := edgeAction_eq_shares E H F hf hpar hp hc
    have hflow := flow_advance V (clippedAction E H F)
    simp only at h
    simp only [originalClockCharges,ih _ y.2 _ (view_advance V),terminalNode,List.append_assoc,List.cons_append,List.nil_append]
    linarith only [h,hflow]
  | @fork d T U ihT ihU =>
    have hp := V.depth []
    have hL := V.depth [.left]
    have hR := V.depth [.right]
    simp only [List.append_nil,fieldNodeDepth] at hp hL hR
    have hl := H.contraction.edge p .left _ _ hp hL
    have hr := H.contraction.edge p .right _ _ hp hR
    simp only [ite_true] at hl hr
    have hflow := flow_fork V (clippedAction E H F)
    rw [originalClockCharges,ihT x y.1 _ (view_left V),ihU x y.2 _ (view_right V),hl,hr]
    change _ = (∑ l : SpinAddress T ⊕ SpinAddress U, _) - _ - _
    simp only [Fintype.sum_sum_type,terminalNode,Sum.elim_inl,Sum.elim_inr,List.append_assoc,List.cons_append,List.nil_append]
    linarith only [hflow]

theorem originalClockCharges_eq_addressIntegral (E : Trial) {m k : ℕ} (H : HistoryTree k)
    (R : CascadeRow m) (z : RowRecord m k H)
    (F : TreeAddress H.vertices → ℝ) (hMeas : Measurable F)
    (hf : ∀ i, Integrable (fun t => F (i,t)) (freeMeasure E))
    (hpar : ∀ i, F (i,H.skeleton.level (H.skeleton.parent i)) =
      F (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i))) :
    originalClockCharges E H F H.original.tree [] +
      (cdf E 0-E.s)*F (0,0) = ∫ a, F a ∂addressMeasure E H.skeleton := by
  let T := H.skeleton
  let G := H.original
  let B := clippedAction E H F
  have hview : SubtreeView H R z G.tree 0 z.2 [] := by
    refine ⟨fun _ => rfl,fun l _ => ⟨G.labels l,rfl,fun _ _ => rfl⟩⟩
  have hcharge := subtreeClockCharges_eq_flow E F hf hpar G.tree 0 z.2 [] hview
  have hflow : remainingFlow H B [] (G.level G.depth) =
      ∑ i, (actionPrimitive E (fun t => F (i,t)) (T.level i) -
        actionPrimitive E (fun t => F (i,t)) (T.level (T.parent i))) := by
    unfold remainingFlow
    rw [G.schedule.2.2]
    apply Finset.sum_congr rfl
    intro i _
    have hp := ancestry_level (ancestry_parent' T i)
    have h0 : (0 : Level) ≤ T.level (T.parent i) := (T.level _).property.1
    have h1 : T.level i ≤ (1 : Level) := (T.level i).property.2
    simp only [List.nil_prefix,ite_true,B,clippedAction]
    change actionPrimitive E (fun t => F (i,t)) (max (T.level (T.parent i)) (min (T.level i) 1)) -
      actionPrimitive E (fun t => F (i,t)) (max (T.level (T.parent i)) (min (T.level i) 0)) = _
    rw [min_eq_left h1,min_eq_right (h0.trans hp),max_eq_left h0,max_eq_right hp]
  have ht (l : Fin k) : F (H.contraction.point ([]++terminalNode G.tree (G.labels l))) =
      F (T.terminal l,T.level (T.terminal l)) := by
    change F (H.contraction.point ([] ++ terminalNode H.original.tree (H.original.labels l))) = _
    rw [List.nil_append,H.contraction.terminals,T.ends]
  have hhTerm : (∑ l : SpinAddress G.tree, F (H.contraction.point ([]++terminalNode G.tree l))) =
      ∑ l : Fin k, F (T.terminal l,T.level (T.terminal l)) := by
    rw [← G.labels.sum_comp]
    exact Finset.sum_congr rfl fun l _ => ht l
  rw [hflow,hhTerm] at hcharge
  change originalClockCharges E H F H.original.tree [] = _ -
    cdf E (H.original.level H.original.depth)*F (H.contraction.point []) - _ at hcharge
  rw [H.original.schedule.2.2,H.contraction.root,show ((0:Level):ℝ)=0 from rfl] at hcharge
  have hi : (∫ a, F a ∂addressMeasure E T) =
      ∑ i, (vertexCharge E T i * F (i,T.level i) + ∫ r in Ioo (T.level (T.parent i))
        (T.level i), F (i,r) ∂freeMeasure E) := by
    let ν := fun i => (freeMeasure E).restrict (Ioo (T.level (T.parent i)) (T.level i))
    have hm (i) : Measurable (Prod.mk i : Level → TreeAddress H.vertices) :=
      measurable_const.prodMk measurable_id
    have he (i) : Integrable F ((ν i).map (Prod.mk i)) :=
      (integrable_map_measure hMeas.aestronglyMeasurable (hm i).aemeasurable).mpr (hf i).integrableOn
    have hd (i) : Integrable F (ENNReal.ofReal (vertexCharge E T i) • Measure.dirac (i,T.level i)) :=
      (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
    unfold addressMeasure
    rw [integral_finsetSum_measure (fun i _ => (hd i).add_measure (he i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add_measure (hd i) (he i),integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (vertexCharge_nonnegative E T i),smul_eq_mul,
      integral_map (hm i).aemeasurable hMeas.aestronglyMeasurable]
  have hh := primitive_charge_sum E T (fun i t => F (i,t)) hf hpar
  dsimp only at hh
  rw [T.rootLevel] at hh
  rw [hi]
  linarith only [hcharge,hh]

end SKUpper.Route.MarkedHeat
