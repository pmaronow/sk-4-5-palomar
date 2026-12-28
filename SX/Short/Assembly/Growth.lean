module

public import SX.Short.Assembly.GrowthTransfer
public import SX.Short.Assembly.GrowthPartition

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section

theorem growth_of_parts (t : GrowthThermalStatement) (c : GrowthCutStatement)
    (a : GrowthPartitionStatement) (r : GrowthReplacementStatement) (s : GrowthTerminalStatement) :
    ShortGrowthStatement := by
  intro ex er T inst β hβ K B e P top C Cw Q Cv ht hC hw hQ hv
  let p : GrowthSetup := ⟨T,inst,β,hβ,K,B,e,P,top,C,Cw,Q,Cv,ht,hC,hw,hQ,hv⟩
  have all := growth_both t (growth_both (growth_both (c ex er) (a ex er))
    (growth_both (r ex er) (s ex er)))
  obtain ⟨k,hk⟩ := (all p).exists
  refine ⟨k,?_⟩
  filter_upwards [hk] with N h
  intro ρ hρ hHalf O hO ord μ pen D A H Δ cdf small floor early short i high low _ U _ _ geom
    r₀ A₀ W ζ ζfin sub χ χfin x q list m depth
  let R : GrowthRow p N := ⟨ρ,hρ,hHalf,O,hO,ord,μ,pen,cdf,small,floor,early,short,i,high,low,
    U,geom,ζ,ζfin,sub,χ,χfin,x,q,list,m,depth⟩
  obtain ⟨th,⟨cut,part⟩,rep,last⟩ := h R
  refine ⟨th,?_⟩
  intro seed clipped centered kind len u y active current start mix times domain
    n hn hN time hc v
  let w : GrowthInput R := ⟨seed,clipped,centered,kind,u,y,active,current,start,mix,domain,n,hn,hN,time,hc⟩
  exact ⟨cut w,part w,rep w,last w⟩

theorem growth_of_leaves
    (g01 : GrowthScalesStatement) (g02 : GrowthRanksStatement)
    (g03 : GrowthOrdersStatement) (g04 : GrowthMomentsStatement)
    (g05 : GrowthRankRatesStatement) (g06 : GrowthErrorRatesStatement)
    (g07 : GrowthTotalRatesStatement) (g08 : GrowthUnaryStatement)
    (g09 : GrowthPairStatement) (g10 : GrowthWordStatement)
    (g11 : GrowthExpansionStatement) (g12 : GrowthChartStatement)
    (g13 : GrowthInvariantStatement) (g14 : GrowthMarginalsStatement)
    (g15 : GrowthSlotMomentsStatement) (g16 : GrowthProductsStatement)
    (g17 : GrowthCoefficientsStatement) (g18 : GrowthRawCutStatement)
    (g19 : GrowthScreenStatement) (g20 : GrowthSiteMassStatement)
    (g21 : GrowthSiteNearStatement) (g22 : GrowthTruncationStatement)
    (g23 : GrowthFrameStatement) (g24 : GrowthConstantFifthStatement)
    (g25 : GrowthEighthNearStatement) (g26 : GrowthFifthNearStatement)
    (g27 : GrowthCutTraceStatement) (g28 : GrowthSlicesStatement)
    (g29 : GrowthMixedRankStatement) (g30 : GrowthMixedBudgetStatement)
    (g31 : GrowthSuffixStatement) (g32 : GrowthFirstUnaryStatement)
    (g33 : GrowthFirstMixedStatement) (g34 : GrowthLaterStatement)
    (g35 : GrowthSlotLossStatement) (g36 : GrowthTelescopingStatement)
    (g37 : GrowthReplacementRateStatement) (g38 : GrowthPruneChargeStatement)
    (g39 : GrowthStrictSlopeStatement) (g40 : GrowthTerminalTraceStatement) :
    ShortGrowthStatement := by
  have b := growth_base_of_parts g01 g02 g03 g04
  have d := growth_degree_of_parts g05 g06 g07
  have t := growth_thermal_of_parts b d g08 g09 g10
  have v := growth_blocks_of_parts b g11 g12 g13 g14 g15 g16 g17
  have a := growth_site_of_parts b v g18 g19 g20 g21
  have f := growth_fifth_of_parts b v g23 g22 g24 g25 g26
  have c := growth_cut_of_parts b v a f g27
  have p := growth_partition_of_parts b v g28 g29 g30 g31 g32 g33 g34
  have r := growth_replacement_of_parts b v g19 g08 g35 g36 g37
  have s := growth_terminal_of_parts b v g38 g39 g40
  exact growth_of_parts t c p r s

end
end SKSharp
