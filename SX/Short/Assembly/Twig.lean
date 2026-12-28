module
public import SX.Short.Assembly.TwigParts

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp
noncomputable section
open Twig UpperFlank BudgetScale

theorem twigOrderedRead (o : OrdEndStatement) : ShortTwigOrderedStatement := by
  intro β hβ K B top C Cw Q Cv htop hC hCw hQ hCv
  let f : Fixed := ⟨β,hβ,K,B,top,C,Cw,Q,Cv,htop,hC,hCw,hQ,hCv⟩
  obtain ⟨G,hG,h⟩ := o f
  refine ⟨16,G,le_rfl,zero_le_one.trans hG,?_⟩
  filter_upwards [h] with n hn
  intro ρ hρ half O node ordinary μ pen D A H Δ cdfCtrl widthCtrl _ upper poly
    i floor cap near U K₀ coarse geom row hr hN ht hc
  let b : Band f := ⟨n,ρ,hρ,half,O,node,ordinary,μ,pen,cdfCtrl,widthCtrl,upper,poly,i,
    floor,cap,near,U,coarse,geom,row,hr,hN,ht,hc⟩
  intro r A' H' W S η cells g _ π χ geo I J hIJ side swap ex ey
  exact hn b rfl π geo ⟨0,I,J,hIJ,side,swap,ex,ey⟩

theorem twigShiftRead (o : ShiftEndStatement) : ShortTwigShiftStatement := by
  intro Z _ β hβ K B a top C Cw Q Cv htop hC hCw hQ hCv
  let f : Fixed := ⟨β,hβ,K,B,top,C,Cw,Q,Cv,htop,hC,hCw,hQ,hCv⟩
  obtain ⟨G,k,hG,h⟩ := o Z f a
  refine ⟨16,G,k,le_rfl,zero_le_one.trans hG,?_⟩
  filter_upwards [h] with n hn
  intro ρ hρ half O node ordinary μ pen D A H Δ cdfCtrl widthCtrl _ upper poly
    i floor cap near U K₀ coarse geom row hr hN ht hc
  let b : Band f := ⟨n,ρ,hρ,half,O,node,ordinary,μ,pen,cdfCtrl,widthCtrl,upper,poly,i,
    floor,cap,near,U,coarse,geom,row,hr,hN,ht,hc⟩
  intro r A' W d v ζ finζ χ finχ dom x q j m l mx mq xdom qdom hj hm hl link u hu
    τ p p' δ span S Θ posS posΘ F mF test slot I J hIJ side swap ex ey
  let s : Shift b Z a := ⟨ζ,finζ,χ,finχ,dom,x,q,j,m,l,mx,mq,xdom,qdom,hj,hm,hl,link,u,hu,
    span,S,Θ,posS,posΘ,F,mF,test,⟨slot,I,J,hIJ,side,swap,ex,ey⟩⟩
  obtain ⟨sc,un⟩ := hn b rfl s
  exact ⟨un.1,sc.1,un.2,sc.2⟩

theorem shortTwigOrdered (h : ShortTwigInputs) : ShortTwigOrderedStatement :=
  twigOrderedRead (twigOrdParts (twigMoments h.trim h.therm h.shell h.predictor h.cube)
    (twigStencils h.side h.named) h.increment h.pruned h.borel h.slope h.control
    h.full h.disconnect h.clip h.replacement h.raw h.scalar h.physical)

theorem shortTwigShift (h : ShortTwigInputs) (growth : GrowthReady growthPair) :
    ShortTwigShiftStatement :=
  twigShiftRead (twigShiftParts (twigMoments h.trim h.therm h.shell h.predictor h.cube)
    (twigStencils h.side h.named) h.increment h.pruned h.borel h.slope h.control h.ready
    h.word h.rawScale h.scaled h.pair h.cost h.resolution h.axial h.drift h.remove h.trace
    h.residual h.direction h.unscaled growth)

end
end SKSharp
