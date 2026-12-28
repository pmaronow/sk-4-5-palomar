module
public import SX.Short.Statements.TiesPair

namespace SKSharp.Short.Proofs

private theorem shortTie_aux (f : ℝ → ℝ) {a b c Ob Oc Os K : ℝ}
    (hb : IntervalIntegrable f MeasureTheory.volume a b)
    (hc : IntervalIntegrable f MeasureTheory.volume a c)
    (eb : (∫ y in a..b, f y) = Ob - Os) (ec : (∫ y in a..c, f y) = Oc - Os) :
    Oc - Ob = (c - b) * K + ∫ y in b..c, (f y - K) := by
  have h1 : IntervalIntegrable f MeasureTheory.volume b c := hb.symm.trans hc
  have h2 : (∫ y in b..c, f y) = (∫ y in a..c, f y) - ∫ y in a..b, f y :=
    (intervalIntegral.integral_interval_sub_left hc hb).symm
  have h3 : (∫ y in b..c, (f y - K)) = (∫ y in b..c, f y) - ∫ _ in b..c, K :=
    intervalIntegral.integral_sub h1 intervalIntegrable_const
  have h4 : (∫ _ in b..c, K) = (c - b) * K := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [h3, h4, h2, eb, ec]
  ring

public theorem ShortTiePrimitive : SKSharp.ShortTiePrimitiveStatement := by
  intro d T j v G s p p' hp hp'
  simp only [SKSharp.ShortTieIntegral] at hp hp'
  obtain ⟨hpI, hpE⟩ := hp
  obtain ⟨hpI', hpE'⟩ := hp'
  simp only [SKSharp.shortTieVariation]
  exact shortTie_aux _ hpI hpI' hpE hpE'

end SKSharp.Short.Proofs
