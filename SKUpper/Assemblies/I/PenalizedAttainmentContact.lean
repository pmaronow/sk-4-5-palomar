module
public import SKUpper.Statements.I.PenalizedAttainmentContact

@[expose] public section
namespace SKUpper

theorem penalizedAttainmentContact_of_deps :
    PenalizedAttainmentContactCompactCenterMinimumStatement →
    PenalizedAttainmentContactSelfConsistentUpdateStatement →
    PenalizedAttainmentContactStatement :=
  fun attainment update => ⟨attainment, fun D C h => (update D C h).2⟩

end SKUpper
