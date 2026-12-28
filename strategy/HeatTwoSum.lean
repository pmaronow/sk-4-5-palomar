module
public import HeatTwoRouteBound
public import MovingMajorantSum
public import PlacementSlotsOrder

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

variable {Ψ : Z → Times}

theorem pairRoute_price (ht : 0<D.ρ) (Q : CompactRow n)
    (H : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hK : 0≤K)
    (hC : 0≤C) (hg : ∀ x z, |g x z|≤C) (hgm : ∀ z, Measurable (fun x => g x z))
    (hΞ : Measurable Ξ) (hΨ : Measurable Ψ)
    (ha : ∀ᵐ x ∂χ, Assigned a₀ b₀ p q bs (Ξ x) ∧ Assigned a₀ b₀ p q bs (Ψ x))
    (hR : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hB : ∀ {S : Spine (Name O)} {k : ℕ} {T : Fin k → CompactTree (Name O)},
      Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T →
      (∫ x, |pairRoute D ht Q a₀ b₀ (g x) i j R (Ψ x)-pairRoute D ht Q a₀ b₀ (g x) i j R (Ξ x)| ∂χ) ≤ K) :
    Majorant χ (fun x => |pairRoute D ht Q a₀ b₀ (g x) i j R (Ψ x)-
      pairRoute D ht Q a₀ b₀ (g x) i j R (Ξ x)|) K := by
  by_cases hh : ∃ τ : Times, StrictAt (τ q) (R.tree.retimeClocks τ)
  · obtain ⟨τ,hτ⟩ := hh
    obtain ⟨S,k,T,hf⟩ := H.frame hR hτ
    exact .of_abs ((pairRoute_integrable D ht Q a₀ b₀ hC hg hgm i j hR hΨ).sub
      (pairRoute_integrable D ht Q a₀ b₀ hC hg hgm i j hR hΞ)) (hB hf)
  refine .of_zero ?_ hK
  filter_upwards [ha] with x hx
  unfold pairRoute
  dsimp only
  rw [no_order_zero _ H.fresh hR _ hx.2.orders hh,no_order_zero _ H.fresh hR _ hx.1.orders hh,
    sub_self,abs_zero]

theorem offResponse_shift (ht : 0<D.ρ) (Q : CompactRow n) (hν : ∀ q,freeMeasure D {q}=0)
    (H : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hK : 0≤K)
    (hC : 0≤C) (hg : ∀ x z, |g x z|≤C) (hgm : ∀ z, Measurable (fun x => g x z))
    (hΞ : Measurable Ξ) (hΨ : Measurable Ψ)
    (ha : ∀ᵐ x ∂χ, Assigned a₀ b₀ p q bs (Ξ x) ∧ Assigned a₀ b₀ p q bs (Ψ x))
    (hB : ∀ R∈routes q l₀ (historyTree a₀ b₀ p bs), OffPair R.tree p {i,j} →
      ∀ {S : Spine (Name O)} {k : ℕ} {T : Fin k → CompactTree (Name O)},
      Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T →
      (∫ x, |pairRoute D ht Q a₀ b₀ (g x) i j R (Ψ x)-pairRoute D ht Q a₀ b₀ (g x) i j R (Ξ x)| ∂χ) ≤ K) :
    let A := historyTree a₀ b₀ p bs
    Majorant χ (fun x => |offResponse D ht Q a₀ b₀ (g x) i j (Ψ x p) (A.retimeClocks (Ψ x))-
      offResponse D ht Q a₀ b₀ (g x) i j (Ξ x p) (A.retimeClocks (Ξ x))|)
      (((2*(A.size+2*l₀.length))^l₀.length : ℕ)*K) := by
  intro A
  let L := routes q l₀ A
  let W (γ : Z → Times) (R : Route (Name O)) (x : Z) :=
    if OffPair R.tree p {i,j} then pairRoute D ht Q a₀ b₀ (g x) i j R (γ x) else 0
  have hP (R) (hR : R∈L) : Majorant χ (fun x => |W Ψ R x-W Ξ R x|) K := by
    by_cases ho : OffPair R.tree p {i,j}
    · simp only [W,ho,ite_true]
      exact pairRoute_price D ht Q H hK hC hg hgm hΞ hΨ ha hR (hB R hR ho)
    exact .of_zero (.of_forall fun _ => by simp [W,ho]) hK
  have hM := Majorant.map_diff L (W Ψ) (W Ξ) hP
  refine (hM.enlarge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (route_count q l₀ A)) hK)).mono ?_
  filter_upwards [ha] with x hx
  rw [offResponse_routes D ht Q hν H hx.1,offResponse_routes D ht Q hν H hx.2]

end
end SKSharp.Heat.Sites
