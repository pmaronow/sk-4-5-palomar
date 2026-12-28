module
public import HeatTwoCasePrice
public import HeatTwoSum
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

variable {lo hi : Z → Level} {δ : ℝ}

theorem offResponse_price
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
    (ht' : ∀ᵐ x ∂χ, t x<1) (σ : Times) {K₀ : ℝ} (hK₀ : 0≤K₀)
    (hRes : ∀ R∈routes q l₀ (historyTree a₀ b₀ p bs), OffPair R.tree p {i,j} →
      (∫ x, |integrateSlots (freeMeasure D)
        (routeResidual D hρ.1 (CompactRow.ofTrial D hn hρ clock) a₀ b₀ (g x) R i j p (t x)) R.freeSlots
        (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ)| ∂χ) ≤ K₀)
    (hEarly : ∀ R∈routes q l₀ (historyTree a₀ b₀ p bs), OffPair R.tree p {i,j} →
      ∀ {k : ℕ} {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)},
      Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T → EarlierCase S T i j →
      pairCost D hρ.1 (CompactRow.ofTrial D hn hρ clock) a₀ b₀ χ g R i j p t
        (fun x => rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ) ≤ K) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let A := historyTree a₀ b₀ p bs
    let γ (x : Z) := rootPanelAt q A (Ξ x) σ
    let φ (x : Z) := Function.update (γ x) p (t x)
    Majorant χ (fun x => |offResponse D hρ.1 Q a₀ b₀ (g x) i j (φ x p) (A.retimeClocks (φ x))-
      offResponse D hρ.1 Q a₀ b₀ (g x) i j (γ x p) (A.retimeClocks (γ x))|)
      (((2*(A.size+2*l₀.length))^l₀.length : ℕ)*(K₀+K)) := by
  intro Q A γ φ
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D clock).2.1 mass
  have hmγ := measurable_motion hm σ
  have hmφ : Measurable φ := (measurable_update' (a:=p)).comp (hmγ.prodMk hm.target_measurable)
  apply offResponse_shift D hρ.1 Q hν H₀ (add_nonneg hK₀ hK) hC hg hgm hmγ hmφ (assigned_motion hm ht' σ)
  intro R hR ho S k T hf
  apply pairRoute_le D hρ.1 Q a₀ b₀ hC hg hgm i j H₀.fresh hR hm.pivot hm.target_measurable hmγ (hRes R hR ho)
  exact pairCost_of_earlier D hN hn hρ clock mass hab H₀ hm h hχ hP hε ht hγ hC hg hgm
    hK hL hR ho hf σ (hEarly R hR ho hf)

end
end SKSharp.Heat.Sites
