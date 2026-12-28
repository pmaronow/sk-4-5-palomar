module
public import SX.Short.Statements.TiesTrace

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper

private theorem split_last {α : Type} {n : ℕ} (R : α → α → Prop) (P : α → Prop)
    (f : Fin (n+1) → α) (t : α)
    (hpw : (List.ofFn f ++ [t]).Pairwise R) (hP : ∀ p ∈ List.ofFn f ++ [t], P p) :
    (List.ofFn f).Pairwise R ∧ (∀ p ∈ List.ofFn f, P p) ∧ R (f (Fin.last n)) t := by
  have hpw' := List.pairwise_append.mp hpw
  refine ⟨hpw'.1, fun p hp => hP p (List.mem_append.mpr (Or.inl hp)), ?_⟩
  have hl : f (Fin.last n) ∈ List.ofFn f := List.mem_ofFn.mpr ⟨Fin.last n, rfl⟩
  exact hpw'.2.2 _ hl t (by simp)

public theorem ShortTieDomain : SKSharp.ShortTieDomainStatement := by
  unfold SKSharp.ShortTieDomainStatement
  intro D n
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [jointDomain, jointContinuation, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := split_last _ _ x.1 x.2 hx.1 hx.2
    have h4 : x.2 < 1 := (hx.2 x.2 (by simp)).1.2
    exact ⟨h1, h2, h3, h4⟩
  · intro x hx
    simp only [jointDomain, jointContinuation, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := split_last _ _ x.1 x.2 hx.1 hx.2
    have h3' : x.1 (Fin.last _) < x.2 := h3
    have h4 : x.2 < 1 := (hx.2 x.2 (by simp)).1.2
    exact ⟨⟨h1, h2, h3'.le, h4⟩, h3'⟩

end SKSharp.Short.Proofs
