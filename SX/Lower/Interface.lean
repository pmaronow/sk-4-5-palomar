module
public import HistoryLower

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

def LowerCavityStatement : Prop :=
  ∀ β : ℝ, 1 < β → LowerCavity β

def LowerRowsAt (β : ℝ)
    (rows : ∀ {m : ℕ}, Trial → (Fin m → ℝ) → ℝ → ℝ → Finset (Fin m) →
      (Fin m → ℝ) → (History.Word → ℝ → ℝ) → ℕ → ℕ → Prop) : Prop :=
  ∀ (J : Core β) (A : ℝ), 0 < A →
    ∃ (η : ℝ) (C : ℕ), 0 < η ∧ 4096*η < J.c-J.a ∧
      ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      let m := countTiles J L
      let t := tileLeft J L
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
        ∀ v : Fin m → Bool, Formula D.profile (J.spreadCDF D.s R) t L (1/b^11) v →
        defect D ≤ A*R^2 →
        ∀ d : ℕ, 1/(2:ℝ)^(d^3) ≤ r^10 → (∀ i < d, r^10 < 1/(2:ℝ)^(i^3)) →
          2*LowerFork.shift r d ≤ η →
          ∃ a Z, rows D t L r (retainedSet D J t L r η) a Z C d

def LowerRowsStatement : Prop :=
  ∀ β : ℝ, 1 < β → LowerRowsAt β (@History.Rows)

structure LowerSplitRows {m : ℕ} (D : Trial) (t : Fin m → ℝ) (L r : ℝ)
    (S : Finset (Fin m)) (a : Fin m → ℝ) (Z : History.Word → ℝ → ℝ) (C d : ℕ) : Prop where
  regular : ∀ s : History.Word, s.length ≤ d → History.OnCells t L S (Z s)
  mean_int : ∀ i ∈ S, IntegrableOn (fun x => clockError D x - a i - blend D*r*Z [] x)
    (Ioc (t i) (t i+L))
  mean : (∑ i ∈ S, cellAbs (t i) L (fun x => clockError D x - a i - blend D*r*Z [] x)) ≤ 2^C*r^3
  compare : ∀ j < d, ∀ s : History.Word, s.length = j →
    ∃ (A : Bool → ℝ → ℝ) (P Q : ℝ),
      History.Paid t L S (History.increment (History.balance D r Z j s A)) P ∧
      History.Paid t L S (History.moving D r Z j s A) Q ∧
      P+Q ≤ r*(2^(C*(j+1)^2)*(r^2+slopeCost D t L S))
  last : ∀ s : History.Word, s.length = d → History.Paid t L S (Z s) (2^(C*(d+1)^2))

def LowerSplitRowsStatement : Prop :=
  ∀ β : ℝ, 1 < β → LowerRowsAt β (@LowerSplitRows)

theorem LowerSplitRows.toRows {m C d : ℕ} {D : Trial} {t : Fin m → ℝ} {L r : ℝ}
    {S : Finset (Fin m)} {a : Fin m → ℝ} {Z : History.Word → ℝ → ℝ}
    (h : LowerSplitRows D t L r S a Z C d) (hL : 0 ≤ L) :
    History.Rows D t L r S a Z C d := by
  refine ⟨h.regular, h.mean_int, h.mean, ?_, h.last⟩
  intro j hj s hs
  obtain ⟨A, P, Q, h₁, h₂, hsum⟩ := h.compare j hj s hs
  have paid := History.single_paid hL h₁ h₂
  exact ⟨paid.regular, paid.bound.trans hsum⟩

theorem lowerRows_of_splitRows (h : LowerSplitRowsStatement) : LowerRowsStatement := by
  intro β hβ J A hA
  obtain ⟨η, C, hη, hJ, he⟩ := h β hβ J A hA
  refine ⟨η, C, hη, hJ, ?_⟩
  filter_upwards [he] with b hb
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  intro r L R m t D hN hB hρ hs v hf hd d htail hmin hshift
  obtain ⟨a, Z, hz⟩ := hn D hN hB hρ hs v hf hd d htail hmin hshift
  have hr : 0 ≤ r := (radius_pos hn₀).le
  exact ⟨a, Z, hz.toRows (mul_nonneg hr (by positivity))⟩

theorem lowerCavity_of_rows (h : LowerRowsStatement) : LowerCavityStatement :=
  fun β hβ => History.lower_of_rows hβ (h β hβ)

theorem lowerCavity_of_splitRows (h : LowerSplitRowsStatement) : LowerCavityStatement :=
  lowerCavity_of_rows (lowerRows_of_splitRows h)

end
end SKSharp
