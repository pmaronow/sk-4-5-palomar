module
public import RowParity

@[expose] public section

open Multiset
namespace SKSharp.Signed
noncomputable section

variable {T X : Type}

lemma FiniteSum.sub {L : SumFn T} (h : FiniteSum L) (f g : T → ℝ) :
    L (fun t => f t - g t) = L f - L g := by
  induction h <;> simp_all only [mul_sub]
  ring

def Positive (L : SumFn T) := ∀ f, (∀ u, 0 ≤ f u) → 0 ≤ L f

lemma finite_many (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l : List X) (A : Tree X n) :
    FiniteSum (many a n w l A) := by
  induction l generalizing A with
  | nil => exact .point A
  | cons x l ih => exact (finite_choose a x n w A).compose ih

lemma Positive.mono {L : SumFn T} (pos : Positive L) (fin : FiniteSum L)
    {p : T → Prop} (hp : Supported L p) {f g : T → ℝ} (h : ∀ t, p t → f t ≤ g t) :
    L f ≤ L g := by
  classical
  have hn : 0 ≤ L (fun t => if p t then g t - f t else 0) :=
    pos _ fun t => by split <;> first | exact le_rfl | exact sub_nonneg.mpr (h t ‹_›)
  rw [hp _ (fun t => g t - f t) (fun _ ht => ite_eq_left ht),fin.sub] at hn
  exact sub_nonneg.mp hn

lemma supported_turn (p : T → ℝ) (t : T) {L : SumFn T} {q : T → Prop} (h : Supported L q) :
    Supported (turn p t L) q :=
  fun _ _ he => congrArg (_ * ·) (h _ _ fun u hu => congrArg (_ * ·) (he u hu))

lemma bound_turn (p : T → ℝ) (hp : ∀ t, |p t| = 1) {L : SumFn T} {t : T}
    (hL : FiniteSum L) (h : Positive (turn p t L)) {q : T → Prop} (hq : Supported L q)
    {f g : T → ℝ} (hfg : ∀ u, q u → |f u| ≤ g u) : |L f| ≤ turn p t L g := by
  let v := fun u => p u * f u
  have he : turn p t L v = p t * L f := by
    have e : (fun u => p u * v u) = f := by
      funext u
      have he : p u * p u = 1 := by
        rw [← sq,← sq_abs,hp,one_pow]
      rw [show p u * v u = p u * p u * f u from (mul_assoc ..).symm,he,one_mul]
    unfold turn
    rw [e]
  have hm : ∀ u, q u → |v u| ≤ g u := by
    intro u hu
    simpa only [v,abs_mul,hp,one_mul] using hfg u hu
  have hf := finite_turn p t hL
  have hs := supported_turn p t hq
  rw [show |L f| = |turn p t L v| by rw [he,abs_mul,hp,one_mul]]
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    have hw := h.mono hf hs (f := fun u => -1 * v u) (g := g) fun u hu => by
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (hm u hu)
    rwa [hf.mul,neg_one_mul] at hw
  · exact h.mono hf hs fun u hu => (le_abs_self _).trans (hm u hu)

def Reach (n : ℕ) : List X → Tree X n → Tree X n → Prop
  | [], A, B => B = A
  | x :: l, A, B => ∃ C, Placed x n A C ∧ Reach n l C B

variable {n : ℕ} {a : ℕ → ℝ} {w : ℝ} {A B : Tree X n} {l : List X}

lemma many_supported (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l : List X) (A : Tree X n) :
    Supported (many a n w l A) (Reach n l A) := by
  induction l generalizing A with
  | nil => exact fun _ _ he => he _ rfl
  | cons x l ih =>
    intro f g he
    apply choose_supported
    intro B hB
    exact ih B _ _ fun u hu => he u ⟨B,hB,hu⟩

lemma Reach.live (h : Reach n l A B) (ha : Live n A) : Live n B := by
  induction l generalizing A with
  | nil => rw [Reach] at h; exact h.symm ▸ ha
  | cons x l ih =>
    obtain ⟨C,hC,hB⟩ := h
    exact ih hB (hC.live ha)

lemma Reach.leaves_le (h : Reach n l A B) : leaves n B ≤ leaves n A + l.length := by
  induction l generalizing A with
  | nil => rw [Reach] at h; simp [h]
  | cons x l ih =>
    obtain ⟨C,hC,hB⟩ := h
    rw [List.length_cons]
    have := hC.leaves_le
    have := ih hB
    omega

lemma Reach.forget (h : Reach n l A B) (keep : X → Prop)
    (hk : ∀ x ∈ l, ¬keep x) : prune keep n B = prune keep n A := by
  induction l generalizing A with
  | nil => rw [Reach] at h; rw [h]
  | cons x l ih =>
    obtain ⟨C,hC,hB⟩ := h
    exact (ih hB (fun y hy => hk y (List.mem_cons_of_mem _ hy))).trans
      (hC.forget keep (hk x List.mem_cons_self))

def variationSum (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l : List X) (A : Tree X n) :=
  turn (parity n) A (many a n w l A)

lemma finite_variationSum (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l : List X) (A : Tree X n) :
    FiniteSum (variationSum a n w l A) :=
  finite_turn _ _ (finite_many ..)

lemma variation_perm {l m : List X} (h : l.Perm m) (a : ℕ → ℝ) (n : ℕ) (w : ℝ)
    (A : Tree X n) (f : Tree X n → ℝ) :
    variationSum a n w l A f = variationSum a n w m A f :=
  congrArg (_ * ·) (permute a n w h A _)

@[simp] lemma variation_nil (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (A : Tree X n) (f : Tree X n → ℝ) :
    variationSum a n w [] A f = f A := by
  simp only [variationSum,turn,many,← mul_assoc,parity_sq,one_mul]

lemma variation_append (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (l m : List X) (A : Tree X n)
    (f : Tree X n → ℝ) :
    variationSum a n w (l ++ m) A f =
      variationSum a n w l A (fun B => variationSum a n w m B f) := by
  unfold variationSum turn
  have hh (B : Tree X n) :
      many a n w (l ++ m) B (fun t => parity n t * f t) =
      many a n w l B (fun u => many a n w m u (fun t => parity n t * f t)) := by
    induction l generalizing B with
    | nil => rfl
    | cons x l ih =>
      simp only [List.cons_append,many]
      exact congrArg _ (funext ih)
  rw [hh]
  simp_rw [← mul_assoc, parity_sq,one_mul]

lemma variation_cons (a : ℕ → ℝ) (n : ℕ) (w : ℝ) (x : X) (l : List X) (A : Tree X n)
    (f : Tree X n → ℝ) :
    variationSum a n w (x :: l) A f =
      turn (parity n) A (choose a x n w A) (fun B => variationSum a n w l B f) :=
  variation_append a n w [x] l A f

structure Grid (a : ℕ → ℝ) (n : ℕ) (w : ℝ) : Prop extends Masses a where
  hw : w ≤ a (n-1)
  h₀ : n = 0 → w = 1
  hw' : 0 ≤ w

namespace Grid

variable (h : Grid a n w)
include h

lemma nonneg (l : List X) (ha : Live n A) : Positive (variationSum a n w l A) := by
  induction l generalizing A with
  | nil => intro f hf; simpa using hf A
  | cons x l ih =>
    intro f hf
    rw [variation_cons]
    let L := turn (parity n) A (choose a x n w A)
    have hp : Positive L := (variation a h.toMasses x n w h.hw h.h₀ A ha).1
    have hs : Supported L (Placed x n A) := supported_turn _ _ (choose_supported a x n w A)
    have hfL : FiniteSum L := finite_turn _ _ (finite_choose ..)
    rw [← hfL.zero]
    exact hp.mono hfL hs fun B hb => ih (hb.live ha) _ hf

lemma mass (l : List X) (ha : Live n A) {R : ℝ}
    (hr : 2 * (leaves n A + (l.length:ℝ)) ≤ R) :
    variationSum a n w l A (fun _ => 1) ≤ R^l.length := by
  have hr₀ : 0 ≤ R := le_trans (by positivity) hr
  induction l generalizing A with
  | nil => simp
  | cons x l ih =>
    rw [variation_cons,List.length_cons,pow_succ]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hr
    let L := turn (parity n) A (choose a x n w A)
    obtain ⟨hp,hm⟩ := variation a h.toMasses x n w h.hw h.h₀ A ha
    change Positive L at hp
    change L (fun _ => 1) = _ at hm
    have hs : Supported L (Placed x n A) := supported_turn _ _ (choose_supported a x n w A)
    have hfL : FiniteSum L := finite_turn _ _ (finite_choose ..)
    have hb : L (fun B => variationSum a n w l B (fun _ => 1)) ≤
        L (fun _ => R^l.length * 1) := by
      refine hp.mono hfL hs fun B hb => ?_
      have he : (leaves n B:ℝ) ≤ leaves n A + 1 := by exact_mod_cast hb.leaves_le
      rw [mul_one]
      apply ih (hb.live ha)
      · linarith
    rw [hfL.mul,hm] at hb
    apply hb.trans
    exact mul_le_mul_of_nonneg_left (by linarith [h.hw',Nat.cast_nonneg (α := ℝ) l.length])
      (pow_nonneg hr₀ _)

theorem dominate (ha : Live n A) {f g : Tree X n → ℝ}
    (hfg : ∀ B, Reach n l A B → |f B| ≤ g B) :
    |many a n w l A f| ≤ variationSum a n w l A g :=
  bound_turn (parity n) (abs_parity n) (finite_many ..) (h.nonneg l ha)
    (many_supported a n w l A) hfg

lemma uniform {b R : ℝ} (ha : Live n A) (hb : 0 ≤ b)
    (hr : 2 * (leaves n A + (l.length:ℝ)) ≤ R)
    {f : Tree X n → ℝ} (hf : ∀ B, Reach n l A B → |f B| ≤ b) :
    |many a n w l A f| ≤ b * R^l.length := by
  have hdom := h.dominate (l := l) (g := fun _ => b * 1) ha
    (fun t ht => (hf t ht).trans_eq (mul_one _).symm)
  rw [(finite_variationSum ..).mul] at hdom
  exact hdom.trans (mul_le_mul_of_nonneg_left (h.mass l ha hr) hb)

end Grid

end
end SKSharp.Signed
