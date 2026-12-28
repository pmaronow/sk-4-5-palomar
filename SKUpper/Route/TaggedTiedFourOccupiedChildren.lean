module
public import SKUpper.Route.TaggedTiedFourPairContinuation
public import SKUpper.Assemblies.VI.ReservedScalarPairCutV1
import all SKUpper.Assemblies.VI.ReservedScalarPaidIntervalV1
import all SKUpper.Route.TaggedTiedFourPairContinuation
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open Marked
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3
open private validAt_of_le_retainedDepths from SKUpper.Assemblies.VI.ReservedScalarPaidIntervalV1

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem tiedFour_scalarCut_eq_column (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    scalarCutTransition D 0 a b f x = scalarColumnTransition D a b f x := by
  let R := responseScalarRow D
  let Y := fun w => edgeField R a (fun _ => x) w b
  have hY : Measurable Y := (measurable_edgeField_fixed R a b).comp
    (measurable_const.prodMk measurable_id)
  change (∫ y : Fin 1 → ℝ, f (y 0) ∂(freshEdge R 0 a b (fun _ => x)).map Y) = _
  calc
    _ = tiedFourEdgeRead D a b f x :=
      integral_map (f := fun y : Fin 1 → ℝ => f (y 0)) hY.aemeasurable
        (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable
    _ = _ := tiedFourEdgeRead_eq_transition D clock a b hab f hf x

inductive TiedFourChildContacts
  | terminal (count : ℕ)
  | pair (split left right : ℕ)
  | triple (split deeper outer left right : ℕ)
  | tripleLeft (split deeper left right outer : ℕ)

namespace TiedFourChildContacts

def nativeTree : TiedFourChildContacts → ScalarOccupiedForkTree
  | .terminal m => .terminal m
  | .pair split l r => .fork split (.terminal l) (.terminal r)
  | .triple split deep s l r => .fork split (.terminal s) (.fork deep (.terminal l) (.terminal r))
  | .tripleLeft split deep l r s => .fork split (.fork deep (.terminal l) (.terminal r)) (.terminal s)

def terminalRead (D : Trial) (a : Level) (count : ℕ) (x : ℝ) :=
  if count % 2 = 0 then 1 else scalarColumnGradient D a x

def read (D : Trial) (Q : ℕ → Level) (a : Level) : TiedFourChildContacts → ℝ → ℝ
  | .terminal m => terminalRead D a m
  | .pair split l r =>
    scalarColumnTransition D a (Q split) (fun x =>
      terminalRead D (Q split) l x * terminalRead D (Q split) r x)
  | .triple split deep s l r =>
    scalarColumnTransition D a (Q split) (fun x =>
      terminalRead D (Q split) s x *
        scalarColumnTransition D (Q split) (Q deep) (fun y =>
          terminalRead D (Q deep) l y * terminalRead D (Q deep) r y) x)
  | .tripleLeft split deep l r s =>
    scalarColumnTransition D a (Q split) (fun x =>
      scalarColumnTransition D (Q split) (Q deep) (fun y =>
        terminalRead D (Q deep) l y * terminalRead D (Q deep) r y) x *
      terminalRead D (Q split) s x)

private theorem terminal_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (a : Level) (m : ℕ) (x : ℝ) :
    (ScalarOccupiedForkTree.terminal m).eval D 0 Q a x = terminalRead D a m x := by
  change scalarCutTransition D 0 a 1 (if m % 2 = 0 then fun _ => 1 else Real.tanh) x =
    if m % 2 = 0 then 1 else scalarColumnGradient D a x
  by_cases h : m % 2 = 0
  · rw [ite_eq_left h,ite_eq_left h]
    exact scalarCutTransition_const D (responseScalarRow_admissible D clock) 0 a 1 a.property.2 1 x
  · rw [ite_eq_right h,ite_eq_right h,
      tiedFour_scalarCut_eq_column D clock a 1 a.property.2 _ Paper.lipschitzWith_tanh.continuous.measurable]
    have hT : Real.tanh = scalarColumnGradient D 1 := funext fun y =>
      (Paper.parisiGradient_terminal (Real.sqrt (scalarSpeed D)) (imageProfile D) y).symm
    rw [hT]
    exact ((flow.2.2 D hN).2 (a : ℝ) 1 x a.property.1 a.property.2 le_rfl).2.1

theorem eval_eq_read (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (a : Level) (C : TiedFourChildContacts)
    (hC : C.nativeTree.ValidAt Q a) (x : ℝ) :
    C.nativeTree.eval D 0 Q a x = C.read D Q a x := by
  let hR := responseScalarRow_admissible D clock
  have hm (T : ScalarOccupiedForkTree) (b : Level) :
      Measurable (T.eval D 0 Q b) := T.measurable_eval D hR 0 Q b
  have he (s : ℕ) (b : Level) (hb : b ≤ Q s) (L R : ScalarOccupiedForkTree) (y : ℝ) :
      (ScalarOccupiedForkTree.fork s L R).eval D 0 Q b y =
        scalarColumnTransition D b (Q s) (fun z => L.eval D 0 Q (Q s) z * R.eval D 0 Q (Q s) z) y :=
    tiedFour_scalarCut_eq_column D clock b (Q s) hb _ ((hm L _).mul (hm R _)) y
  cases C with
  | terminal m =>
    exact terminal_eval D clock flow hN Q a m x
  | pair s l r =>
    change a ≤ Q s ∧ True ∧ True at hC
    change (ScalarOccupiedForkTree.fork s (.terminal l) (.terminal r)).eval D 0 Q a x = _
    rw [he s a hC.1]
    simp_rw [terminal_eval D clock flow hN Q]
    rfl
  | triple s t o l r =>
    change a ≤ Q s ∧ True ∧ (Q s ≤ Q t ∧ True ∧ True) at hC
    change (ScalarOccupiedForkTree.fork s (.terminal o)
      (.fork t (.terminal l) (.terminal r))).eval D 0 Q a x = _
    rw [he s a hC.1]
    simp_rw [he t (Q s) hC.2.2.1 (.terminal l) (.terminal r),terminal_eval D clock flow hN Q]
    rfl
  | tripleLeft s t l r o =>
    change a ≤ Q s ∧ (Q s ≤ Q t ∧ True ∧ True) ∧ True at hC
    change (ScalarOccupiedForkTree.fork s (.fork t (.terminal l) (.terminal r))
      (.terminal o)).eval D 0 Q a x = _
    rw [he s a hC.1]
    simp_rw [he t (Q s) hC.2.1.1 (.terminal l) (.terminal r),terminal_eval D clock flow hN Q]
    rfl

end TiedFourChildContacts

theorem tiedFour_nativeMoment_eq_childContactProduct {D : Trial}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (l r : Fin k)
    (seq : Finset (Fin 3)) (p : Level) (children : List TiedFourChildContacts)
    (hLower : ∀ i ∈ reservedScalarPairOccurrences X l r seq,
      ∀ j ∈ reservedScalarPairOccurrences X l r seq,
        p ≤ meetLevel X.history.original.level i j)
    (hChildren : let G := X.history.original
      let Q := varianceMap D ∘ G.level
      let T := scalarOccupiedForkTree G.tree (reservedScalarPairOccurrences X l r seq)
      T.simultaneousFactors (fun j => decide (Q j = varianceMap D p)) =
        children.map TiedFourChildContacts.nativeTree) :
    scalarPairMoment D X l r seq =
      scalarColumnTransition D 0 (varianceMap D p) (fun x => (children.map fun C =>
        C.read D (varianceMap D ∘ X.history.original.level) (varianceMap D p) x).prod) 0 := by
  let G := X.history.original
  let Q := varianceMap D ∘ G.level
  let a := varianceMap D p
  let L := reservedScalarPairOccurrences X l r seq
  let T := scalarOccupiedForkTree G.tree L
  let paid := fun j : ℕ => decide (Q j = a)
  let hR := responseScalarRow_admissible D clock
  have hMono := clock.1.2.2.2.2.1.monotone
  have hQ : Antitone Q := hMono.comp_antitone G.schedule.1
  have hPrefix : T.ValidAt Q (Q G.depth) := scalarOccupiedForkTree_validAt Q hQ G.tree L
  have hAt : T.ValidAt Q a := by
    apply validAt_of_le_retainedDepths hPrefix
    intro j hj
    obtain ⟨i,hi,k,hk,rfl⟩ := scalarOccupiedForkTree_depth_is_common G.tree L j hj
    exact hMono (hLower i hi k hk)
  have hTimes (j : ℕ) (_ : j ∈ T.depths) (hj : paid j = true) : Q j = a := of_decide_eq_true hj
  have hList : T.simultaneousFactors paid = children.map TiedFourChildContacts.nativeTree := hChildren
  have read (x : ℝ) : T.eval D 0 Q a x =
      (children.map fun C => C.read D Q a x).prod := by
    rw [T.eval_eq_simultaneousFactors D hR 0 Q paid a hTimes hAt x,hList,List.map_map]
    congr 1
    apply List.map_congr_left
    intro C hC
    have hFactor : C.nativeTree ∈ T.simultaneousFactors paid := by
      rw [hList]
      exact List.mem_map.mpr ⟨C,hC,rfl⟩
    have hValid := T.validAt_simultaneousFactors Q paid a hTimes hAt hFactor
    exact C.eval_eq_read D clock flow hN Q a hValid x
  rw [scalarPairMoment_eq_occupiedForkTree rows D clock.1 clock.2]
  change T.eval D 0 Q 0 0 =
    scalarColumnTransition D 0 a (fun x => (children.map fun C => C.read D Q a x).prod) 0
  have hz : (0 : Level) ≤ a := a.property.1
  have he := T.eval_prefix D hR 0 Q hz hAt 0
  rw [← he,tiedFour_scalarCut_eq_column D clock 0 a hz _ (T.measurable_eval D hR 0 Q a)]
  exact congrArg (fun f => scalarColumnTransition D 0 a f 0) (funext read)

end SKUpper.Route
