module
public import SKUpper.Statements.I.OrdinaryContact
public import QuantitativeFollowup.FoundationMartingaleContact
public import QuantitativeFollowup.VectorSelfOverlapMoments

@[expose] public section
noncomputable section
open Set
namespace SKUpper

theorem ordinaryContact_of_deps : OrdinaryContactStatement := by
  intro D _ _ hρ hmin
  have ht : oldTime D ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr D.timeRange.2, sub_lt_self _ hρ⟩
  have h := QuantitativeFollowup.foundation_martingale_contact D.positiveSize D.β D.positiveBeta
    D.s D.floorRange (oldTime D) ht D.profile.val D.profile.property
  have hcontact := (h.contact (fun ν hν => hmin ⟨ν, hν⟩)).2
  constructor
  · intro q hq
    unfold expectedSelfOverlap
    rw [← QuantitativeFollowup.integral_vectorSelfOverlap_eq_mean D.positiveSize
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q]
    exact (hcontact q hq).2.1
  · intro hq
    have hlt := (hcontact (1 : Level) hq).1
    exact (lt_irrefl (1 : ℝ)) hlt

end SKUpper
