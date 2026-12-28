module
public import MovingLeaf

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {b : Budget} {p t q r : Level} {F G : Point D → ℝ}

def eligible (b : Budget) (t p q : Level) :=
  q = p ∨ q ∈ Icc (level ((t:ℝ)-b.h)) (level ((t:ℝ)+b.h))

def Readout (D : Trial) (b : Budget) (t p : Level) (G : Point D → ℝ) : Prop :=
  G =ᵐ[law D] oneLeaf D t b.w (b.j+1) ∨
  ∃ q, eligible b t p q ∧ G =ᵐ[law D] (law D)[oneLeaf D t b.w (b.j+1) | past D q]

lemma eligible.self (h : 0 ≤ b.h) : eligible b t p t :=
  Or.inr ⟨(level_mono (sub_le_self _ h)).trans_eq (level_self _),
    (level_self t).symm.trans_le (level_mono (le_add_of_nonneg_right h))⟩

lemma eligible.min (h : eligible b t p q) (hr : eligible b t p r) :
    eligible b t p (min q r) := by
  rcases min_choice q r with he|he
  · rwa [he]
  rwa [he]

lemma Readout.atCut (h : Readout D b t p G) : AtCut D b t p G := by
  rcases h with h|⟨q,hq,h⟩
  · exact Or.inl h
  rcases hq with rfl|hq
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨past D q,pastMono D hq.1,pastMono D hq.2,h⟩)

lemma tower (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    (law D)[(law D)[F | past D q] | past D r] =ᵐ[law D] (law D)[F | past D (min q r)] := by
  rcases le_total q r with h|h
  · rw [min_eq_left h]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (pastLe hN ht r)
      (stronglyMeasurable_condExp.mono (pastMono D h)) integrable_condExp)
  rw [min_eq_right h]
  exact condExp_condExp_of_le (pastMono D h) (pastLe hN ht q)

theorem Readout.project (h : Readout D b t p G) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hr : eligible b t p r) : Readout D b t p ((law D)[G | past D r]) := by
  rcases h with h|⟨q,hq,h⟩
  · exact Or.inr ⟨r,hr,condExp_congr_ae h⟩
  exact Or.inr ⟨_,hq.min hr,(condExp_congr_ae h).trans (tower hN ht)⟩

theorem Readout.both (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hh : 0 ≤ b.h) :
    Readout D b t p (sidePair D t b.w (b.j+1)) :=
  Or.inr ⟨t,eligible.self hh,sidePair_cond hN ht t b.w (b.j+1)⟩

end
end SKSharp.Moving
