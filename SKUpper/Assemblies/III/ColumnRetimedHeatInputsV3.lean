module
public import SKUpper.Assemblies.III.ColumnMovingHeatV3

@[expose] public section
noncomputable section

open Set QuantitativeFollowup QuantitativePaper

namespace SKUpper.ColumnHeat

def retimedUnnormalizedMoment (D : Trial) (p q : Level) :
    Option SpinMoment → ℝ × Field D.N → ℝ
  | none => retimedNormalizer D
  | some test => fun z => retimedNormalizer D z * retimedMoment D p q test z

def RetimedUnnormalizedMomentJetsV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ p q : Level, orderedOriginals D p q →
    ∀ test : Option SpinMoment, ∃ l r, (0 : ℝ) ∈ Ioo l r ∧
      Nonempty (CavityMovingRowHeatData (retimedUnnormalizedMoment D p q test) l r)

def RetimedMomentBaselineV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ p q : Level, orderedOriginals D p q →
    ∃ l r, (0 : ℝ) ∈ Ioo l r ∧
      (∀ b ∈ Ioo l r, retimedMoment D p q .joint (b, 0) =
        retimedMoment D p q .active (b, 0) * retimedMoment D p q .prior (b, 0)) ∧
      fderiv ℝ (fun x => retimedNormalizer D (0, x)) 0 = 0 ∧
      fderiv ℝ (fun x => retimedMoment D p q .active (0, x)) 0 = 0

private def restrict_movingHeatData {n : ℕ} {F : ℝ × Field n → ℝ} {l r l' r' : ℝ}
    (h : CavityMovingRowHeatData F l r) (hSub : Ioo l' r' ⊆ Ioo l r) :
    CavityMovingRowHeatData F l' r' :=
  { smooth := fun b hb => h.smooth b (hSub hb)
    continuous := h.continuous.mono (fun _ hz => ⟨hSub hz.1, hz.2⟩)
    hessian_continuous := h.hessian_continuous.mono (fun _ hz => ⟨hSub hz.1, hz.2⟩)
    bound := h.bound
    rate := h.rate
    bound_nonneg := h.bound_nonneg
    rate_nonneg := h.rate_nonneg
    value := fun b hb => h.value b (hSub hb)
    first := fun b hb => h.first b (hSub hb)
    second := fun b hb => h.second b (hSub hb) }

theorem retimedMomentJetsV3_of_unnormalized_and_baseline
    (jets : RetimedUnnormalizedMomentJetsV3Statement) (baseline : RetimedMomentBaselineV3Statement) :
    RetimedMomentJetsV3Statement := by
  intro D K tag domain p q hpq
  obtain ⟨lb, rb, hb, hFactor, hZeroRoot, hZeroActive⟩ := baseline D K tag domain p q hpq
  have hJet := jets D K tag domain p q hpq
  obtain ⟨l₀, r₀, h₀, ⟨j₀⟩⟩ := hJet none
  obtain ⟨l₁, r₁, h₁, ⟨j₁⟩⟩ := hJet (some .active)
  obtain ⟨l₂, r₂, h₂, ⟨j₂⟩⟩ := hJet (some .prior)
  obtain ⟨l₃, r₃, h₃, ⟨j₃⟩⟩ := hJet (some .joint)
  let l := max lb (max l₀ (max l₁ (max l₂ l₃)))
  let r := min rb (min r₀ (min r₁ (min r₂ r₃)))
  have hzero : (0 : ℝ) ∈ Ioo l r := by
    exact ⟨max_lt hb.1 (max_lt h₀.1 (max_lt h₁.1 (max_lt h₂.1 h₃.1))),
      lt_min hb.2 (lt_min h₀.2 (lt_min h₁.2 (lt_min h₂.2 h₃.2)))⟩
  have hStrip {b : ℝ} (hh : b ∈ Ioo l r) :
      b ∈ Ioo lb rb ∧ b ∈ Ioo l₀ r₀ ∧ b ∈ Ioo l₁ r₁ ∧ b ∈ Ioo l₂ r₂ ∧ b ∈ Ioo l₃ r₃ := by
    have hLeft : lb < b ∧ l₀ < b ∧ l₁ < b ∧ l₂ < b ∧ l₃ < b := by
      simpa [l, max_lt_iff] using hh.1
    have hRight : b < rb ∧ b < r₀ ∧ b < r₁ ∧ b < r₂ ∧ b < r₃ := by
      simpa [r, lt_min_iff] using hh.2
    exact ⟨⟨hLeft.1, hRight.1⟩, ⟨hLeft.2.1, hRight.2.1⟩, ⟨hLeft.2.2.1, hRight.2.2.1⟩,
      ⟨hLeft.2.2.2.1, hRight.2.2.2.1⟩, ⟨hLeft.2.2.2.2, hRight.2.2.2.2⟩⟩
  refine ⟨l, r, hzero, ⟨restrict_movingHeatData j₀ (fun _ h => (hStrip h).2.1)⟩, ?_,
    fun b h => hFactor b (hStrip h).1, hZeroRoot, hZeroActive⟩
  intro test
  cases test
  · exact ⟨restrict_movingHeatData j₁ (fun _ h => (hStrip h).2.2.1)⟩
  · exact ⟨restrict_movingHeatData j₂ (fun _ h => (hStrip h).2.2.2.1)⟩
  · exact ⟨restrict_movingHeatData j₃ (fun _ h => (hStrip h).2.2.2.2)⟩

end SKUpper.ColumnHeat
