module
public import HeatTwoCombInner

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

theorem pairMovement_increasing_price (hN : 2≤D.N) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (hab : a₀≠b₀)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hi : BothInside T i j r s) (hr : r<s)
    (h : Weight (law D) χ H J E) (hχ : χ.real univ ≤ 1) (hP : 1≤P) (hε : 0<ε)
    (ht : Endpoint χ t P)
    (hγ : ∀ᵐ x ∂χ, Ξ x p ≤ t x ∧ (∀ q, t x≤q → q∈B) ∧ PriorTest a₀ b₀ U (g x) ∧
      StronglyMeasurable[past D (Ξ x p)] (H x) ∧
      (∀ᵐ ω ∂law D, |rawPrefixRead D ((comb bs).retimeClocks (Ξ x)) (g x) ω| ≤ H x ω))
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C) (hgm : ∀ z, Measurable (fun x => g x z))
    (htm : Measurable t) (hΞ : Measurable Ξ) (σ : Times) :
    let Q := CompactRow.ofTrial D hn hρ clock
    (∫ x, |integrateSlots (freeMeasure D)
      (pairMovement D hρ.1 Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots
        (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ)| ∂χ) ≤
      192 * panelCap Q {i,j} R (T r) (T s) * payment J E P (∫ q in B, scoreRate D q ∂freeMeasure D) ε := by

  intro Q
  let u := internalTime (T r) i
  let v := internalTime (T s) j
  have hu := frame_slot hf hi.left
  have hv := frame_slot hf hi.right
  have hvu : v≠u := by
    obtain ⟨_,_,_,_,hs⟩ := hf.separate hr hu hv
    exact fun e => hs.tv (show v∈(T r).forkNodes from e.symm ▸ (show u∈_ from hu))
  have hL : [v,u].Nodup := by simp [hvu]
  have hsub : [v,u] ⊆ R.freeSlots := by
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact hf.slot hR hv
    exact hf.slot hR hu
  exact pairMovement_root_price D hρ.1 Q a₀ b₀ hC hg hgm H₀.fresh hR (H₀.route_top hR) i j p
    htm hΞ hL hsub σ (pairMovement_inner_comb D hN hn hρ clock mass hab H₀ hR hf hi hr h hχ hP hε ht hγ)

omit [Fintype O] in
theorem panelCap_comm (Q : CompactRow n) (I : Labels) (R : Route (Name O))
    (Y V : CompactTree (Name O)) : panelCap Q I R Y V = panelCap Q I R V Y := by
  have h (x y) : scalarArmRectangleCap x y = scalarArmRectangleCap y x := by
    unfold scalarArmRectangleCap
    rw [mul_comm x y,max_left_comm x y]
  dsimp only [panelCap]
  rw [h _ _]

omit [Fintype O] in
theorem pairMovement_comm (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O) (G : (O → Configuration D.N) → ℝ)
    (R : Route (Name O)) (i j : ℕ) :
    pairMovement D ht Q a₀ b₀ G R i j=pairMovement D ht Q a₀ b₀ G R j i := by
  unfold pairMovement
  rw [Finset.pair_comm i j]

theorem pairMovement_later_price (hN : 2≤D.N) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (hab : a₀≠b₀)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hi : BothInside T i j r s)
    (h : Weight (law D) χ H J E) (hχ : χ.real univ ≤ 1) (hP : 1≤P) (hε : 0<ε)
    (ht : Endpoint χ t P)
    (hγ : ∀ᵐ x ∂χ, Ξ x p ≤ t x ∧ (∀ q, t x≤q → q∈B) ∧ PriorTest a₀ b₀ U (g x) ∧
      StronglyMeasurable[past D (Ξ x p)] (H x) ∧
      (∀ᵐ ω ∂law D, |rawPrefixRead D ((comb bs).retimeClocks (Ξ x)) (g x) ω| ≤ H x ω))
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C) (hgm : ∀ z, Measurable (fun x => g x z))
    (htm : Measurable t) (hΞ : Measurable Ξ) (σ : Times) :
    let Q := CompactRow.ofTrial D hn hρ clock
    (∫ x, |integrateSlots (freeMeasure D)
      (pairMovement D hρ.1 Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots
        (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ)| ∂χ) ≤
      192 * panelCap Q {i,j} R (T r) (T s) * payment J E P (∫ q in B, scoreRate D q ∂freeMeasure D) ε := by

  intro Q
  rcases lt_or_gt_of_ne hi.diff with hr|hr
  · exact pairMovement_increasing_price D hN hn hρ clock mass hab H₀ hR hf hi hr h hχ hP hε ht hγ
      hC hg hgm htm hΞ σ
  have H₁ : CombPanel a₀ b₀ p q bs l₀ {j,i} := by rw [Finset.pair_comm]; exact H₀
  simp_rw [pairMovement_comm D hρ.1 Q a₀ b₀ _ R i j, Finset.pair_comm i j,
    panelCap_comm Q {j,i} R (T r) (T s)]
  exact pairMovement_increasing_price D hN hn hρ clock mass hab H₁ hR hf hi.swap hr h hχ hP hε ht hγ
    hC hg hgm htm hΞ σ

end
end SKSharp.Heat.Sites
