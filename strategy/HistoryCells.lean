module
public import History
public import Secants

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.History
noncomputable section

open SKUpper LowerFork
variable {m n j C : ℕ} {t : Fin m → ℝ} {L r P Q : ℝ} {S : Finset (Fin m)}
  {D : Trial} {a : Fin m → ℝ} {Z : Word → ℝ → ℝ} {f g : ℝ → ℝ}

def OnCells (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m)) (f : ℝ → ℝ) : Prop :=
  ∀ i ∈ S, IntegrableOn f (Ioc (t i) (t i+L))

def cost (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m)) (f : ℝ → ℝ) :=
  ∑ i ∈ S, cellAbs (t i) L f

structure Paid (t : Fin m → ℝ) (L : ℝ) (S : Finset (Fin m)) (f : ℝ → ℝ) (P : ℝ) : Prop where
  regular : OnCells t L S f
  bound : cost t L S f ≤ P

theorem OnCells.sub (hf : OnCells t L S f) (hg : OnCells t L S g) : OnCells t L S (f-g) :=
  fun i hi => (hf i hi).sub (hg i hi)

theorem OnCells.sum (h : ∀ s : Word, s.length = j → OnCells t L S (Z s)) :
    OnCells t L S (combine j Z) :=
  preserve (fun _ _ hf hg => hf.sub hg) h

theorem Paid.sub (hL : 0 ≤ L) (hf : Paid t L S f P) (hg : Paid t L S g Q) :
    Paid t L S (f-g) (P+Q) := by
  refine ⟨hf.regular.sub hg.regular,le_trans ?_ (add_le_add hf.bound hg.bound)⟩
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := le_add_of_nonneg_right (a := t i) hL
  have h₁ := hf.regular i hi
  have h₂ := hg.regular i hi
  simp only [cellAbs,intervalIntegral.integral_of_le h,Pi.sub_apply]
  rw [← integral_add h₁.abs h₂.abs]
  exact integral_mono (h₁.sub h₂).abs (h₁.abs.add h₂.abs) fun x => abs_sub _ _

theorem Paid.sum (hL : 0 ≤ L) (h : ∀ s : Word, s.length = j → Paid t L S (Z s) P) :
    Paid t L S (combine j Z) (2^j*P) :=
  price (fun _ _ _ _ hf hg => sub hL hf hg) h

def single (D : Trial) (r : ℝ) (Z : Word → ℝ → ℝ) (j : ℕ) (s : Word) (x : ℝ) :=
  spacing D r j x * Z s x + blend D * LowerFork.width r j * split Z s x

lemma difference_eq (D : Trial) (r : ℝ) (Z : Word → ℝ → ℝ) (j : ℕ) :
    difference D r (fun m => combine m Z) j = combine j (single D r Z j) :=
  (row j Z (spacing D r j) (fun _ => blend D * LowerFork.width r j)).symm

structure Rows (D : Trial) (t : Fin m → ℝ) (L r : ℝ) (S : Finset (Fin m))
    (a : Fin m → ℝ) (Z : Word → ℝ → ℝ) (C n : ℕ) : Prop where
  regular : ∀ s : Word, s.length ≤ n → OnCells t L S (Z s)
  mean_int : ∀ i ∈ S, IntegrableOn (fun x => clockError D x - a i - blend D*r*Z [] x)
    (Ioc (t i) (t i+L))
  mean : (∑ i ∈ S, cellAbs (t i) L (fun x => clockError D x - a i - blend D*r*Z [] x)) ≤ 2^C*r^3
  compare : ∀ j < n, ∀ s : Word, s.length = j → Paid t L S (single D r Z j s)
    (r*(2^(C*(j+1)^2)*(r^2+slopeCost D t L S)))
  last : ∀ s : Word, s.length = n → Paid t L S (Z s) (2^(C*(n+1)^2))

theorem Rows.estimates (hL : 0 ≤ L) (hr : 0 ≤ r) (h : Rows D t L r S a Z C n) :
    Estimates D t L r S a (fun j => combine j Z) (C+1) n := by
  have hp : 0 ≤ r^2+slopeCost D t L S :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => cellAbs_nonneg hL _)
  refine ⟨by omega,fun j hj => OnCells.sum (fun s hs => h.regular s (hs.trans_le hj)),
    h.mean_int,h.mean.trans ?_,?_,?_,(Paid.sum hL h.last).bound.trans (absorb n C)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (by positivity)
  · intro j hj
    rw [difference_eq]
    exact (Paid.sum hL (h.compare j hj)).regular
  intro j hj
  rw [difference_eq]
  refine (Paid.sum hL (h.compare j hj)).bound.trans ?_
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (absorb j C) hp) hr
  exact le_trans (le_of_eq (by ring)) he

end
end SKSharp.History
