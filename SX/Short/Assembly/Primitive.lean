module
public import SX.Short.Assembly.PrimitiveParts

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp
noncomputable section
open Primitive UpperFlank BudgetScale

theorem primitiveVariationRead (p : FullPriceStatement) : ShortFreshVariationStatement := by
  intro β hβ
  obtain ⟨k,h⟩ := p hβ
  refine ⟨k,?_⟩
  intro D hb clock mass n hn hN ht hc Z _ χ fin h₀ a ha b C e hpos hcap hC he
    x t lo hi G mx mt ml mh mG good occ
  let r : Row β := ⟨D,hb,clock,mass,n,hn,hN,ht,hc⟩
  let o : Primitive.Order r := ⟨h₀,a,ha,b,hpos,hcap,C,hC⟩
  let d : Family o Z := ⟨χ,fin,x,t,lo,hi,G,e,he,mx,mt,ml,mh,mG,good,occ⟩
  exact (h o).2 d

theorem primitiveRead (norm : PrimitiveBoundStatement) (rate : VarianceRateStatement) :
    ShortPrimitiveProbeStatement := by
  intro β hβ K B top C Cw Q Cv _ _ _ _ _
  obtain ⟨k,h⟩ := norm hβ
  obtain ⟨F,hF,hf⟩ := rate hβ
  refine ⟨16,15*(4*(2:ℝ)^k)*F,le_rfl,by positivity,?_⟩
  filter_upwards [hf] with n hn
  intro ρ hρ half O node ordinary μ pen D A H Δ _ _ _ _ _ i _ _ _ U K₀ _ geom m hm hN ht hc
  let r : Row β := ⟨D,node.2.1,geom.2.1,geom.2.2.1,m,hm,hN,ht,hc⟩
  obtain ⟨P,meas,bdd,tv,pay,read⟩ := h r
  refine ⟨P,meas,bdd,tv,pay.trans ?_,fun q hq => read q hq.1⟩
  have hv : r.V ≤ F*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) :=
    hn ρ hρ half O node ordinary μ pen
  calc
    15 * cap r k ≤ 15 * (4*(2:ℝ)^k*(F*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by norm_num)
    _ = _ := by ring

theorem primitivePrices (h : ShortPrimitiveInputs) : FullPriceStatement :=
  let e : ExpandedStatement := primitiveExpanded h.endpoint h.raw h.mask
  let f : FixedTreeStatement := primitiveFixed h.split h.oneArm h.localChange h.pair h.charges h.physical
  let s : StrictPriceStatement := primitiveStrict h.template h.framework e h.regular f h.squares h.scale h.coefficient
    h.panel h.far h.occupation h.panelVar h.slots h.route h.routeVar h.count h.total
  primitiveFull s (primitiveLimit h.template e h.regular h.terminal h.cont) h.approx h.transfer

theorem shortFreshVariation (h : ShortPrimitiveInputs) : ShortFreshVariationStatement :=
  primitiveVariationRead (primitivePrices h)

theorem shortPrimitive (h : ShortPrimitiveInputs) : ShortPrimitiveProbeStatement :=
  primitiveRead (primitiveNorm (primitivePrices h) h.unclip h.counting h.partition h.jumps
    h.pullback) h.rate

end
end SKSharp
