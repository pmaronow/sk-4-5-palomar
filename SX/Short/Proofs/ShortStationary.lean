module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

public theorem ShortStationary : SKSharp.ShortStationaryStatement := by
  intro s n x Z _ u f w hB
  unfold SKSharp.ShortRun.Boundary at hB
  unfold SKSharp.ShortRun.Stationary
  intro b
  filter_upwards [hB b] with z hz
  obtain ⟨h0, h2⟩ := hz
  simp only [SKSharp.ShortRun.left, SKSharp.ShortRun.cubic, SKSharp.ShortRun.rest,
    SKSharp.ShortRun.correction, Fin.sum_univ_eight]
  linear_combination h0 + h2

end SKSharp.Short.Proofs
