module
public import HistoryCells

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.History
noncomputable section

open SKUpper LowerFork
variable {m n j C : ℕ} {t : Fin m → ℝ} {L r P Q : ℝ} {S : Finset (Fin m)}
  {D : Trial} {a : Fin m → ℝ} {Z : Word → ℝ → ℝ} {f g : ℝ → ℝ}

def increment (A : Bool → ℝ → ℝ) := A true - A false

def moving (D : Trial) (r : ℝ) (Z : Word → ℝ → ℝ) (j : ℕ)
    (s : Word) (A : Bool → ℝ → ℝ) (x : ℝ) :=
  increment A x - spacing D r j x * Z s x

def balance (D : Trial) (r : ℝ) (Z : Word → ℝ → ℝ) (j : ℕ)
    (s : Word) (A : Bool → ℝ → ℝ) (b : Bool) (x : ℝ) :=
  A b x + blend D * LowerFork.width r j * Z (b::s) x

theorem single_eq (D : Trial) (r : ℝ) (Z : Word → ℝ → ℝ) (j : ℕ)
    (s : Word) (A : Bool → ℝ → ℝ) :
    single D r Z j s = increment (balance D r Z j s A) - moving D r Z j s A := by
  funext x
  simp only [single,increment,balance,moving,split,Pi.sub_apply]
  ring

theorem single_paid (hL : 0 ≤ L) {s : Word} {A : Bool → ℝ → ℝ}
    (h₁ : Paid t L S (increment (balance D r Z j s A)) P)
    (h₂ : Paid t L S (moving D r Z j s A) Q) :
    Paid t L S (single D r Z j s) (P+Q) := by
  rw [single_eq D r Z j s A]
  exact h₁.sub hL h₂

theorem lower_of_rows {β : ℝ} (hβ : 1 < β)
    (h : ∀ (J : Core β) (A : ℝ), 0 < A →
      ∃ (η : ℝ) (C : ℕ), 0 < η ∧ 4096*η < J.c-J.a ∧
        ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
        let r := radius n
        let L := r*b^4
        let R := r/b^3
        let m := countTiles J L
        let f := tileLeft J L
        ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
          ∀ v : Fin m → Bool, Formula D.profile (J.spreadCDF D.s R) f L (1/b^11) v →
          defect D ≤ A*R^2 →
          ∀ j : ℕ, 1/(2:ℝ)^(j^3) ≤ r^10 → (∀ i < j, r^10 < 1/(2:ℝ)^(i^3)) →
            2*shift r j ≤ η →
            ∃ a Y, Rows D f L r (retainedSet D J f L r η) a Y C j) :
    LowerCavity β := by
  apply LowerFork.cavity_of_comparisons hβ
  intro J A hA
  obtain ⟨η,C,hη,hJ,h₁⟩ := h J A hA
  refine ⟨η,C+1,hη,hJ,?_⟩
  filter_upwards [h₁] with b hb
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with n hn hn₀
  intro r L R m f D hN hB hρ hs v hf hd j hj hmin hshift
  obtain ⟨a,Z,hz⟩ := hn D hN hB hρ hs v hf hd j hj hmin hshift
  have hr : 0 ≤ r := (radius_pos hn₀).le
  exact ⟨a,fun k => combine k Z,hz.estimates (mul_nonneg hr (by positivity)) hr⟩

end
end SKSharp.History
