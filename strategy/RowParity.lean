module
public import RowSupport

@[expose] public section

open Multiset
namespace SKSharp.Signed
noncomputable section

variable {X T : Type}

structure Masses (a : ℕ → ℝ) : Prop where
  terminal : a 0 = 1
  positive : ∀ j, 0 ≤ a j
  smaller : ∀ j, a (j+1) ≤ a j

def Live : (n : ℕ) → Tree X n → Prop
  | 0, _ => True
  | n+1, A => A ≠ 0 ∧ ∀ t ∈ A, Live n t

def leaves : (n : ℕ) → Tree X n → ℕ
  | 0, _ => 1
  | n+1, A => (A.map (leaves n)).sum

def parity (n : ℕ) (t : Tree X n) := (-1 : ℝ) ^ leaves n t

lemma parity_sq (n : ℕ) (t : Tree X n) : parity n t * parity n t = 1 := by
  simp [parity, ← mul_pow]

@[simp] lemma abs_parity (n : ℕ) (t : Tree X n) : |parity n t| = 1 := by
  simp [parity,abs_pow]

lemma twig_live (x : X) (n : ℕ) : Live n (twig x n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [twig,Live]
    exact ⟨cons_ne_zero,fun t ht => (show t = twig x n by simpa using ht) ▸ ih⟩

@[simp] lemma twig_leaves (x : X) (n : ℕ) : leaves n (twig x n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [twig,leaves,map_cons,sum_cons,map_zero,sum_zero,add_zero,ih]

lemma Placed.live {x : X} {n : ℕ} {A B : Tree X n}
    (h : Placed x n A B) (ha : Live n A) : Live n B := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Placed] at h
    rw [Live] at ha ⊢
    cases h with
    | fresh t =>
      refine ⟨cons_ne_zero,fun a h => ?_⟩
      rcases mem_cons.mp h with rfl | h
      · exact twig_live x n
      · exact ha.2 _ h
    | child a b t hab =>
      refine ⟨cons_ne_zero,fun c h => ?_⟩
      rcases mem_cons.mp h with rfl | h
      · exact ih hab (ha.2 _ (mem_cons_self ..))
      · exact ha.2 _ (mem_cons_of_mem h)

lemma Placed.leaves_le {x : X} {n : ℕ} {A B : Tree X n} (h : Placed x n A B) :
    leaves n B ≤ leaves n A + 1 := by
  induction n with
  | zero => exact Nat.le_succ _
  | succ n ih =>
    rw [Placed] at h
    cases h with
    | fresh t =>
      simp only [leaves,map_cons,sum_cons,twig_leaves]
      omega
    | child a b t hab =>
      simp only [leaves,map_cons,sum_cons]
      have := ih hab
      omega

def turn (p : T → ℝ) (t : T) (L : SumFn T) : SumFn T :=
  fun f => p t * L (fun u => p u * f u)

lemma finite_turn (p : T → ℝ) (t : T) {L : SumFn T} (h : FiniteSum L) :
    FiniteSum (turn p t L) := by
  apply FiniteSum.scale
  induction h with
  | point t => exact .scale (p t) (.point t)
  | scale r _ ih => exact .scale r ih
  | plus _ _ ih ik => exact .plus ih ik

def signNode (l : T → ℕ) (A : Multiset T) := (-1 : ℝ) ^ (A.map l).sum

lemma signNode_cons (l : T → ℕ) (b : T) (A : Multiset T) :
    signNode l (b ::ₘ A) = (-1 : ℝ)^l b * signNode l A := by
  simp [signNode,pow_add]

lemma signNode_sq (l : T → ℕ) (A : Multiset T) : signNode l A * signNode l A = 1 := by
  simp [signNode,← mul_pow]

lemma turn_cons (D : T → SumFn T) (s : T) (l : T → ℕ)
    (hD : ∀ t, FiniteSum (D t)) (v w : ℝ) (b : T) (A : Multiset T)
    (f : Multiset T → ℝ) :
    turn (signNode l) (b ::ₘ A) (branch D s v (b ::ₘ A) w) f =
      turn (fun t => (-1 : ℝ)^l t) b (D b) (fun c => f (c ::ₘ A)) +
      turn (signNode l) A (branch D s v A (w-v)) (fun B => f (b ::ₘ B)) := by
  have hd (c : T) : signNode l (c ::ₘ A) * f (c ::ₘ A) =
      signNode l A * ((-1 : ℝ)^l c * f (c ::ₘ A)) := by rw [signNode_cons]; ring
  have he (B : Multiset T) : signNode l (b ::ₘ B) * f (b ::ₘ B) =
      (-1 : ℝ)^l b * (signNode l B * f (b ::ₘ B)) := by rw [signNode_cons,mul_assoc]
  have hb := finite_branch D s v A (w-v) hD
  have hm : (-1:ℝ)^l b * (-1)^l b = 1 := by simp [← mul_pow]
  unfold turn
  rw [signNode_cons,branch_cons]
  simp_rw [hd,he]
  rw [(hD b).mul,hb.mul]
  linear_combination ((-1:ℝ)^l b * D b (fun c => (-1:ℝ)^l c * f (c ::ₘ A))) *
    signNode_sq l A +
    (signNode l A * branch D s v A (w-v) (fun B => signNode l B * f (b ::ₘ B))) * hm

lemma turn_branch (D : T → SumFn T) (s : T) (l : T → ℕ)
    (hs : l s = 1) (hD : ∀ t, FiniteSum (D t)) (v w : ℝ) (A : Multiset T)
    (hw : w ≤ A.card * v)
    (h : ∀ b ∈ A, let H := turn (fun t => (-1 : ℝ)^l t) b (D b)
      (∀ f, (∀ y, 0 ≤ f y) → 0 ≤ H f) ∧ H (fun _ => 1) = 2 * l b - v) :
    let H := turn (signNode l) A (branch D s v A w)
    (∀ f, (∀ B, 0 ≤ f B) → 0 ≤ H f) ∧ H (fun _ => 1) = 2 * ((A.map l).sum : ℝ) - w := by
  induction A using Multiset.induction_on generalizing w with
  | empty =>
    simp only [card_zero,Nat.cast_zero,zero_mul] at hw
    simp only [turn,branch_zero,signNode,map_zero,sum_zero,pow_zero,one_mul,map_cons,sum_cons,
      hs,add_zero,pow_one,Nat.cast_zero]
    constructor
    · intro f hf
      exact mul_nonneg_of_nonpos_of_nonpos hw (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hf _))
    · ring
  | cons b A ih =>
    have hw' : w-v ≤ A.card * v := by
      rw [card_cons,Nat.cast_add,Nat.cast_one] at hw
      linarith
    have hc := h b (mem_cons_self ..)
    have hr := ih (w-v) hw' (fun t ht => h t (mem_cons_of_mem ht))
    constructor
    · intro f hf
      rw [turn_cons D s l hD]
      exact add_nonneg (hc.1 _ (fun _ => hf _)) (hr.1 _ (fun _ => hf _))
    · rw [turn_cons D s l hD,hc.2,hr.2,map_cons,sum_cons,Nat.cast_add]
      ring

theorem variation (a : ℕ → ℝ) (ha : Masses a) (x : X) (n : ℕ) (w : ℝ)
    (hw : w ≤ a (n-1)) (hw₀ : n = 0 → w = 1) (A : Tree X n) (hA : Live n A) :
    let H := turn (parity n) A (choose a x n w A)
    (∀ f, (∀ B, 0 ≤ f B) → 0 ≤ H f) ∧ H (fun _ => 1) = 2 * leaves n A - w := by
  induction n generalizing w with
  | zero =>
    simp only [turn,choose,parity,leaves,pow_one,hw₀ rfl,one_mul]
    constructor
    · intro f hf
      simpa using hf (x ::ₘ A)
    · norm_num
  | succ n ih =>
    rw [Live] at hA
    rw [Nat.succ_sub_one] at hw
    have hw' : w ≤ (A.card : ℝ) * a n := by
      have h1 : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr hA.1
      exact hw.trans (le_mul_of_one_le_left (ha.positive n) h1)
    apply turn_branch (choose a x n (a n)) (twig x n) (leaves n) (twig_leaves x n)
      (finite_choose a x n _) (a n) w A hw'
    intro b hb
    exact ih _ (by cases n with
      | zero => exact le_rfl
      | succ n => exact ha.smaller n)
      (fun h => h ▸ ha.terminal) b (hA.2 b hb)

end
end SKSharp.Signed
