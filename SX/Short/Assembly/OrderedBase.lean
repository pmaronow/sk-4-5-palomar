module
public import SX.Short.Statements.OrderedBase

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

theorem shortOrderedInputs_of_parts (geo : ShortOrderedGeometryStatement)
    (thermal : ShortOrderedTailThermalStatement) (score : ShortOrderedTailScoreStatement)
    (bands : ShortOrderedTailBandsStatement) (replica : ShortOrderedReplicaStatement)
    (pull : ShortOrderedPullStatement) (trim : Twig.TrimStatement)
    (therm : Twig.ThermStatement) (shell : Twig.ShellStatement) (pred : Twig.PredictorStatement)
    (cube : Twig.CubeStatement) : ShortOrderedInputsStatement := by
  intro norm s
  let f := ShortOrderedData.scope s
  obtain ⟨C,hC,therm'⟩ := therm f
  obtain ⟨B,hB,shell'⟩ := shell f
  obtain ⟨K,hK,pred'⟩ := pred f B hB
  obtain ⟨G,hG,cube'⟩ := cube f C K hC hK
  filter_upwards [geo norm s,thermal s,score s,replica s,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop G)]
    with k geoK thermalK scoreK replicaK ck gk
  filter_upwards [geoK,thermalK,scoreK,replicaK,trim f,therm',shell',pred',cube']
    with n hg ht hs hr tr th sh pr cu
  intro d ha
  have geometry := hg d ha
  have t := tr d.band rfl
  have w := th d.band rfl
  have c := cu d.band rfl t w (pr d.band rfl t (sh d.band rfl))
  exact ⟨geometry, bands d k geometry (ht d ha geometry) (hs d ha geometry),
    pull d k geometry (hr d ha) t C G hC hG ck gk w c⟩

end
end SKSharp
