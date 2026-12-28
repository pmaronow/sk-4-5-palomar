module
public import SX.Short.Statements.Primitive

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Primitive UpperFlank BudgetScale

theorem primitiveFixed (sp : SplitStatement) (one : OneArmStatement)
    (change : LocalChangeStatement) (pair : PairBudgetStatement)
    (cost : ChargesStatement) (sum : PhysicalSumStatement) : FixedTreeStatement := by
  intro β r o Z _ T d R h σ
  exact sum T d R h σ (sp T d R h σ)
    (fun u => ⟨change h u, pair h u (one h u), cost u⟩)

theorem primitiveExpanded (ep : EndpointReadStatement) (raw : RawExpansionStatement)
    (mask : RouteMaskStatement) : ExpandedStatement := by
  intro β r o T x hx G hG
  rw [raw T (ep o) x hx G hG]
  have aux (l : List (RouteOn o)) (hl : ∀ R ∈ l, R ∈ T.choices) :
      (l.map fun R => T.masked R x G).sum =
        ((l.filter fun R => decide (allFree o R)).map fun R => T.integral R x G).sum := by
    induction l with
    | nil => rfl
    | cons R l ih =>
      rw [List.map_cons,List.sum_cons,mask T R (hl R List.mem_cons_self) x hx G hG,
        ih (fun S hs => hl S (List.mem_cons_of_mem _ hs))]
      simp only [List.filter_cons,decide_eq_true_eq]
      by_cases h : allFree o R
      · rw [ite_eq_left h,ite_eq_left h,List.map_cons,List.sum_cons]
      · rw [ite_eq_right h,ite_eq_right h,zero_add]
  exact congrArg (coeff o * ·) (aux T.choices (fun _ h => h))

theorem primitiveLimit (get : TemplateStatement) (exp : ExpandedStatement)
    (reg : PanelRegularStatement) (term : ContinuousTerminalStatement)
    (cont : ContinuousIntegralStatement) : LimitStatement := by
  intro β r o x hx G hG y hy ht
  obtain ⟨T⟩ := get o
  have aux (l : List (RouteOn o)) (hl : ∀ R ∈ l, R ∈ T.activeRoutes) :
      Continuous (fun v => (l.map fun R => T.integral R v G).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons R l ih =>
      have h := hl R List.mem_cons_self
      exact (cont T R h (reg T R h) (term T R h) G hG).add
        (ih (fun S hs => hl S (List.mem_cons_of_mem _ hs)))
  rw [exp T x hx G hG]
  have h := ((continuous_const (y := coeff o)).mul (aux T.activeRoutes (fun _ h => h)))
  refine (h.continuousAt.tendsto.comp ht).congr' (.of_forall fun i => ?_)
  exact (exp T (y i) ⟨(hy i).1.imp (fun lt => le_of_lt lt),(hy i).2⟩ G hG).symm

theorem primitiveStrict (get : TemplateStatement) (fw : FrameworkStatement)
    (exp : ExpandedStatement) (reg : PanelRegularStatement) (fix : FixedTreeStatement)
    (sq : TwoSquaresStatement) (scale : ScaleStatement) (coef : CoefficientStatement)
    (amp : PanelValueStatement) (far : FarStatement) (occ : OccupationStatement)
    (var : PanelVariationStatement) (slot : SlotPriceStatement) (val : RouteValueStatement)
    (fub : RouteVariationStatement) (count : CountStatement) (total : SumStatement) :
    StrictPriceStatement := by
  intro β hβ
  obtain ⟨k,hk⟩ := scale hβ
  obtain ⟨j,hj⟩ := count hβ k
  refine ⟨j,?_⟩
  intro r o
  obtain ⟨T⟩ := get o
  have point (R) (hR : R ∈ T.activeRoutes) := amp T R hR (sq o) k (hk T R hR)
  refine total T (exp T) k j (hj T)
    (fun R hR => val T R hR (reg T R hR) (slot T R hR) k (point R hR)) ?_
  intro Z _ d hd R hR
  have h := fw T d hd R hR
  have c := hk T R hR
  exact fub T d R h (reg T R hR) (slot T R hR) k
    (var T d R h (reg T R hR) (occ d) (fix T d R h) k (point R hR)
      (far T d R h (sq o) k c (coef T d R h k c)))

theorem primitiveFull (price : StrictPriceStatement) (lim : LimitStatement)
    (approx : ApproximationStatement) (transfer : WeakTransferStatement) : FullPriceStatement := by
  intro β hβ
  obtain ⟨k,h⟩ := price hβ
  refine ⟨k,?_⟩
  intro r o
  refine ⟨h o,?_⟩
  intro Z _ d
  exact transfer d (lim o) (approx d) k (h o)

theorem primitiveNorm (full : FullPriceStatement) (unclip : UnclipStatement)
    (count : CountingStatement) (partition : PartitionStatement) (jump : EndJumpsStatement)
    (pull : PullbackStatement) : PrimitiveBoundStatement := by
  intro β hβ
  obtain ⟨k,h⟩ := full hβ
  refine ⟨k,fun r => ?_⟩
  have hV : 0 ≤ r.V := integral_nonneg (replicaVariance_nonneg r.D)
  have hb : 0 ≤ cap r k := mul_nonneg (by positivity) hV
  exact pull r _ hb (fun a ha => jump _ _ hb
    (partition r a ha (unclip r a ha) count k (h (zeroOrder r a ha))))

end
end SKSharp
