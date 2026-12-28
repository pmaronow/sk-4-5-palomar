module
public import HeatTwoInactiveMotion
public import HeatTwoCombPrice
public import HeatTwoRoutePrice

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

variable {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {g : Z → (O → Configuration D.N) → ℝ} {t : Z → Level} {γ : Z × Times → Times}
    {q : Level} {l₀ : List (Name O × ClockLevel)} {C K : ℝ}

variable {Ξ : Z → Times}

variable [Fintype O] {bs : Observations (Name O)} {I : Labels}

variable {U : Finset O}

variable {H : Z → Point D → ℝ} {J E P ε : ℝ} {B : Set Level}

theorem pairMovement_zero_price
    (ht₀ : 0<D.ρ) (Q : CompactRow n)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (ho : OffPair R.tree p {i,j}) (hi : ¬∃ r s, TwoUsed T markLeft markRight i j r s)
    (hγ : ∀ᵐ x ∂χ, Ξ x p≤t x ∧ PriorTest a₀ b₀ U (g x))
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C) (hgm : ∀ z, Measurable (fun x => g x z))
    (htm : Measurable t) (hΞ : Measurable Ξ) (σ : Times) :
    (∫ x, |integrateSlots (freeMeasure D)
      (pairMovement D ht₀ Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots
        (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ)| ∂χ) ≤ 0 := by
  let A := historyTree a₀ b₀ p bs
  apply pairMovement_root_price D ht₀ Q a₀ b₀ hC hg hgm H₀.fresh hR (H₀.route_top hR) i j p
    htm hΞ (L:=[]) List.nodup_nil (List.nil_subset _) σ
  intro τ
  apply Majorant.of_zero _ le_rfl
  filter_upwards [hγ] with x hx
  have he : rootPanelAt q A (Ξ x) τ p = Ξ x p := panelAt_of_mem _ _ _ history_pivot
  rw [integrateSlots,pairMovement_inactive D ht₀ Q (H₀.route_labels hR) hf history_pivot
    (he.trans_le hx.1) (hx.2.side D (H₀.exterior D hf hx.2 _)) ho hi,abs_zero]

end
end SKSharp.Heat.Sites
