module
public import SX.Expand.Statements.Trace
public import SX.Expand.Assembly.Chart
public import SX.Expand.Assembly.Stamps
public import SX.Expand.Assembly.Endpoints
public import SX.Expand.Assembly.Gates
public import SX.Expand.Assembly.Terms

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Sites Heat.CompactRow Cavity

theorem expTraceUnique (dense : ExpDensityStatement) : ExpTraceUniqueStatement := by
  intro D hν j V U R S hR hS he
  refine he.of_subset_closure hR hS ?_ ?_
  · exact fun _ h => ⟨⟨h.1.1.imp (fun a => le_of_lt a),h.1.2⟩,h.2⟩
  · unfold U
    rw [closure_prod_eq,closure_univ]
    exact fun _ h => ⟨dense D hν j h.1,h.2⟩

set_option maxHeartbeats 600000 in
theorem expTraceMeasurable (physical : ExpNamedContinuityStatement) :
    ExpTraceMeasurableStatement := by
  intro D ht j V R hc Z hZ x G hx hG hv Y X r
  let Z' := (V ×ˢ (univ : Set (JointTest j D.N)))
  have hmap (F : Z → JointTest j D.N) (hf : Measurable F) :
      Measurable (fun z => (⟨(x z,F z),hv z,mem_univ _⟩ : Z')) :=
    (hx.prodMk hf).subtype_mk
  have hO : Measurable (fun z => timesOverlap (G z) (none,false) (none,true)) := by
    apply measurable_pi_iff.mpr
    intro w
    exact ((measurable_pi_apply w).comp hG).mul measurable_const
  have hE := (continuousOn_iff_continuous_domRestrict.mp (physical D ht j)).measurable
  have hy : Measurable Y := hE.comp (hmap G hG)
  have hX : Measurable X := hE.comp (hmap _ hO)
  have hr : Measurable r := (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp (hmap G hG)
  exact ⟨hy,hX,hr,hX.sub (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp hr))⟩

theorem expOrderedTrace (norm : PhysicalNormalizationStatement) (dense : ExpDensityStatement)
    (physical : ExpNamedContinuityStatement) (vec : ExpVectorTraceStatement) :
    OrderedTraceStatement := by
  intro D m hm hN ht hc mass j k pool _hk _hp V U Q
  have hν := (norm D m hm hN ht hc mass).2.2.1
  obtain ⟨R,hc',he⟩ := vec D ht.1 hν m Q j k pool
  exact ⟨dense D hν j,physical D ht.1 j,R,hc'.continuousOn,he⟩

theorem expTrace_of_parts (norm : PhysicalNormalizationStatement)
    (chart : ExpChartStatement) (dense : ExpDensityStatement)
    (labels : ExpPhysLabelsStatement) (data : ExpPhysJointDataStatement)
    (shape : expStrictShapeStatement)
    (merge : ExpMergeStatement) (bound : ExpPanelBoundStatement)
    (scalar : ExpScalarLimitStatement) (physical : ExpPhysicalLimitStatement) :
    ExpTraceStatement := by
  have named := expNamedContinuity chart labels data physical
  have stamps := expStampedLimit (expPanelLimit merge bound)
  have cont := expMarkedContinuous stamps (expChargeLimit scalar physical) expChargeBound expSequenceBound
  have gates := expGateTrace chart expSlots cont (expMarkedMatch shape expChargeBound)
  have prod := expProductTrace gates expProductGate
  have avg := expPoolTrace expTraceSum
  have vec := expVectorTrace
    (expPolynomialEntries (expTaylorTrace prod avg) expTraceSum)
    (expLinearEntries gates expOffGate prod avg) (expQuadraticEntries gates avg)
  exact ⟨named,stamps,gates,vec,expTraceUnique dense,expTraceMeasurable named,
    expOrderedTrace norm dense named vec⟩

end
end SKSharp
