module
public import Iteration

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.History
noncomputable section

abbrev Word := List Bool

def split {E : Type*} [Sub E] (Z : Word → E) (h : Word) :=
  Z (true :: h) - Z (false :: h)

def combine {E : Type*} [Sub E] : ℕ → (Word → E) → E
  | 0, Z => Z []
  | j+1, Z => combine j (split Z)

variable {E : Type*} [Sub E] {Z : Word → E} {P : ℝ} {j : ℕ}

theorem preserve {Q : E → Prop}
    (hs : ∀ x y, Q x → Q y → Q (x-y)) (h : ∀ s : Word, s.length = j → Q (Z s)) :
    Q (combine j Z) := by
  induction j generalizing Z with
  | zero => exact h [] rfl
  | succ j ih =>
    exact ih fun s he => hs _ _ (h (true::s) (by simp [he])) (h (false::s) (by simp [he]))

theorem price {Q : E → ℝ → Prop}
    (hs : ∀ x y a b, Q x a → Q y b → Q (x-y) (a+b))
    (h : ∀ s : Word, s.length = j → Q (Z s) P) :
    Q (combine j Z) (2^j*P) := by
  induction j generalizing Z P with
  | zero => simpa only [combine,pow_zero,one_mul] using h [] rfl
  | succ j ih =>
    rw [combine,show (2:ℝ)^(j+1)*P = 2^j*(P+P) by ring]
    exact ih fun s he => hs _ _ _ _ (h (true::s) (by simp [he])) (h (false::s) (by simp [he]))

theorem row {X : Type*} (j : ℕ) (Z : Word → X → ℝ) (a b : X → ℝ) :
    combine j (fun s x => a x * Z s x + b x * split Z s x) =
      fun x => a x * combine j Z x + b x * combine (j+1) Z x := by
  induction j generalizing Z with
  | zero => rfl
  | succ j ih =>
    change combine j (split (fun s x => a x * Z s x + b x * split Z s x)) =
      fun x => a x * combine j (split Z) x + b x * combine (j+1) (split Z) x
    rw [← ih (split Z)]
    congr 1
    funext s x
    simp only [split,Pi.sub_apply]
    ring

theorem absorb (j C : ℕ) :
    (2:ℝ)^j * 2^(C*(j+1)^2) ≤ 2^((C+1)*(j+1)^2) := by
  rw [← pow_add,add_mul,one_mul,add_comm j]
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left (by nlinarith) _)

end
end SKSharp.History
