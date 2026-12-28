module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

public theorem MeanDraw : SKSharp.Mean.DrawStatement := by
  unfold SKSharp.Mean.DrawStatement
  intro s n x p
  obtain ⟨hNO, -, -, -⟩ := x.time
  obtain ⟨hρ, -, -⟩ := x.penalty
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [hNO]
    exact x.size
  constructor
  · have hm : Measurable (fun z : SKUpper.Sample x.D => SKUpper.centeredSelf x.D p z ^ 2) :=
      ((QuantitativeFollowup.measurable_vectorSelfOverlap (n := x.D.N) x.D.profile.val x.D.β
        (SKUpper.oldTime x.D) (SKUpper.oldTimeBound x.D) p).sub_const
          (SKUpper.expectedSelfOverlap x.D p)).pow_const 2
    exact SKSharp.Energy.integral_measure_completion (SKUpper.physicalLaw x.D) _ hm
  · exact (MeasureTheory.integral_congr_ae (SKSharp.Energy.drawThermal_eq x.D hN hρ p).symm).trans
      (SKSharp.Energy.drawThermal_integral_eq x.D p)

end SKSharp.Short.Proofs
