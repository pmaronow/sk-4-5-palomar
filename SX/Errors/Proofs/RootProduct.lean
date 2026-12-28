module
public import SX.Errors.Statements.Pairing

namespace SKSharp.Errors.Proofs

open MeasureTheory

private lemma holder_two_two_one : ENNReal.HolderTriple 2 2 1 :=
  ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩

private lemma sqrt_memLp_two {X : Type} [MeasurableSpace X] {χ : Measure X} {g : X → ℝ}
    (hg : Integrable g χ) (hg0 : 0 ≤ᵐ[χ] g) :
    MemLp (fun z => Real.sqrt (g z)) 2 χ := by
  have hm : AEStronglyMeasurable (fun z => Real.sqrt (g z)) χ :=
    (hg.aestronglyMeasurable.aemeasurable.sqrt).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine hg.congr ?_
  filter_upwards [hg0] with z hz
  have hz' : 0 ≤ g z := hz
  exact (Real.sq_sqrt hz').symm

public theorem RootProduct : SKSharp.ErrRootProductStatement := by
  intro X _ χ g h hg hh hg0 hh0
  have := holder_two_two_one
  have ha := sqrt_memLp_two hg hg0
  have hb := sqrt_memLp_two hh hh0
  exact ha.integrable_mul hb

end SKSharp.Errors.Proofs
