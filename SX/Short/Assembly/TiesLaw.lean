module
public import SX.Short.Statements.TiesLaw
public import SX.Short.Assembly.TiesTrace
public import SX.Short.Assembly.TiesPair

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

theorem shortTieLaw_of_parts (growth : ShortTieGrowthStatement)
    (bound : ShortTieSecondBoundStatement) (borel : ShortTieBorelStatement)
    (integrate : ShortTieIntegrateStatement) (pay : ShortTiePaymentStatement) :
    ShortTieLawStatement := by
  intro d T ready χ _ η r A H W hH hW win pts
  have integrateAt (n : ℕ) (f : Level × Level → JointTimes (n+1) × JointTest (n+1) d.D.N)
      (h : ShortTieBorelInput d.D χ f) : Integrable (fun z => T.slope (n+1) (f z)) χ := by
    obtain ⟨_,_,cont,agree⟩ := growth d.D d.m d.hm d.ht d.hc T ready (n+1) (Nat.succ_pos n)
    exact integrate d χ (n+1) f _ h (ready n).1 cont agree (bound d _)
  obtain ⟨h₁,h₂,h₃⟩ := borel d H W hH hW χ
    (win.mono fun _ w => ⟨w.earlier,w.later,w.pair⟩)
  have ha : Integrable (fun z : Level × Level => shortTieLinearValue d.D T H z.2) χ :=
    integrateAt 0 _ h₁
  have hb : Integrable (shortTieSignedValue d.D T H W) χ :=
    (integrateAt 1 _ h₂).sub (integrateAt 1 _ h₃)
  refine ⟨ha,hb,pay d χ H W hH hW _ _ _ ha hb ?_⟩
  filter_upwards [win,pts] with z w h
  exact ⟨w.span,h.2.2.2.2.2.2.2⟩

theorem shortTiePair_of_parts (domain : ShortTieDomainStatement)
    (window : ShortTieWindowStatement) (seeds : ShortTieSeedsStatement)
    (nest : ShortTieNestStatement) (prim : ShortTiePrimitiveStatement)
    (average : ShortTieAverageStatement) (moments : ShortTieMomentsStatement)
    (retained : ShortTieRetainedStatement) (balance : ShortTieBalanceStatement)
    (bound : ShortTieSecondBoundStatement) (borel : ShortTieBorelStatement)
    (integrate : ShortTieIntegrateStatement) (pay : ShortTiePaymentStatement) :
    ShortTiePairStatement := by
  intro _norm ex _mv D m hm hN ht hc mass T ready η _ π S B r A depth hr hA hd H W χ a b J
    support geom history marks gaps
  let d : ShortTieData := ⟨D,m,hm,hN,ht,hc,mass⟩
  obtain ⟨finite,hH,hW,win⟩ :=
    window d η π S B r A depth hr hA hd support geom history marks gaps
  let _ : IsFiniteMeasure χ := finite
  have point := shortTiePoint_of_parts domain seeds nest prim average moments retained balance
    ex d T ready η r A H W hH hW
  have pts := win.mono point
  exact ⟨pts,shortTieLaw_of_parts (ShortTieReady.growth domain) bound borel integrate pay
    d T ready χ η r A H W hH hW win pts⟩

end
end SKSharp
