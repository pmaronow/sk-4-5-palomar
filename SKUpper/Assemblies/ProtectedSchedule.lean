module
public import SKUpper.Definitions.Response

public section

namespace SKUpper

theorem protectedSchedule_antitone_iff {p q : Level} :
    Antitone (protectedSchedule p q) ↔ q ≤ p := by
  constructor
  · intro h
    exact h (show 1 ≤ (2 : ℕ) by decide)
  · intro h
    apply antitone_nat_of_succ_le
    rintro (_ | _ | _ | n)
    · exact p.property.2
    · exact h
    · exact q.property.1
    · exact le_rfl

theorem protectedSchedule_max_left (p q : Level) :
    Antitone (protectedSchedule (max q p) q) ∧
      (q ≤ p → protectedSchedule (max q p) q = protectedSchedule p q) ∧
      (p < q → protectedSchedule (max q p) q = protectedSchedule q q) := by
  refine ⟨protectedSchedule_antitone_iff.mpr (le_max_left q p), ?_, ?_⟩
  · intro h
    rw [max_eq_right h]
  · intro h
    rw [max_eq_left h.le]

end SKUpper
