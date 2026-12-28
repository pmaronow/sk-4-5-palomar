module
public import HeatTwoZeroPrice
public import HeatTwoCap
public import HeatTwoAssignments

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

variable {lo hi : Z → Level} {δ : ℝ}

def EarlierCase (S : Spine (Name O)) (T : Fin k → CompactTree (Name O)) (i j : ℕ) :=
  ∃ r s, r≠s ∧ ((∃ x, OutsideOne S T i r x ∧ Inside T j s) ∨
    (∃ y, Inside T i r ∧ OutsideOne S T j s y) ∨ (∃ x y, OutsideOne S T i r x ∧ OutsideOne S T j s y))

def pairCost (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O) (χ : Measure Z)
    (g : Z → (O → Configuration D.N) → ℝ) (R : Route (Name O)) (i j : ℕ)
    (p : Level) (t : Z → Level) (γ : Z → Times) :=
  ∫ x, |integrateSlots (freeMeasure D)
      (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (γ x)| ∂χ

theorem pairCost_of_earlier
    (hN : 2≤D.N) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (hab : a₀≠b₀)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j})
    (hm : ShiftMotion q p (historyTree a₀ b₀ p bs) χ Ξ t lo hi δ)
    (h : Weight (law D) χ H J E) (hχ : χ.real univ ≤ 1) (hP : 1≤P) (hε : 0<ε)
    (ht : Endpoint χ t P) (hγ : ∀ᵐ x ∂χ, (∀ q, t x≤q → q∈B) ∧ PriorTest a₀ b₀ U (g x) ∧
      StronglyMeasurable[past D (Ξ x p)] (H x) ∧
      (∀ᵐ ω ∂law D, |rawPrefixRead D ((comb bs).retimeClocks (Ξ x)) (g x) ω| ≤ H x ω))
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C) (hgm : ∀ z, Measurable (fun x => g x z))
    (hK : 0≤K) (hL : 192 * routePairCap (CompactRow.ofTrial D hn hρ clock)
      ((historyTree a₀ b₀ p bs).size+2*l₀.length) l₀.length ({i,j}:Labels).card *
      |payment J E P (∫ q in B, scoreRate D q ∂freeMeasure D) ε| ≤ K)
    (hR : R∈routes q l₀ (historyTree a₀ b₀ p bs)) (ho : OffPair R.tree p {i,j})
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (σ : Times)
    (he : EarlierCase S T i j →
      pairCost D hρ.1 (CompactRow.ofTrial D hn hρ clock) a₀ b₀ χ g R i j p t
        (fun x => rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ) ≤ K) :
    pairCost D hρ.1 (CompactRow.ofTrial D hn hρ clock) a₀ b₀ χ g R i j p t
      (fun x => rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ) ≤ K := by
  let Q := CompactRow.ofTrial D hn hρ clock
  by_cases hu : ∃ r s, TwoUsed T markLeft markRight i j r s
  · obtain ⟨r,s,hu⟩ := hu
    rcases pair_slots_classify (H₀.route_labels hR) ho hf hu with hi|hea
    · have hlate := pairMovement_later_price D hN hn hρ clock mass hab H₀ hR hf hi h hχ hP hε ht
        ((hm.valid.and hγ).mono fun _ hx => ⟨hx.1.forward,hx.2⟩)
        hC hg hgm hm.target_measurable hm.measurable σ
      refine hlate.trans (le_trans ?_ hL)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by norm_num)
        (panelCap_nonneg Q {i,j} R (T r) (T s)))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (panelCap_le Q _ hR hf _ _) (by norm_num))
          (abs_nonneg _))
    exact he ⟨r,s,hu.diff,hea⟩
  exact (pairMovement_zero_price D hρ.1 Q H₀ hR hf ho hu
    ((hm.valid.and hγ).mono fun _ hx => ⟨hx.1.forward,hx.2.2.1⟩)
      hC hg hgm hm.target_measurable hm.measurable σ).trans hK

end
end SKSharp.Heat.Sites
