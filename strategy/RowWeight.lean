module
public import RowVariation

@[expose] public section

open Multiset
namespace SKSharp.Signed
noncomputable section

variable {X T : Type}

def charge (f : ℕ → ℝ) : (n : ℕ) → Tree X n → ℝ
  | 0, _ => 0
  | n+1, A => (A.card - (1:ℝ)) * f n + (A.map (charge f n)).sum

def gridIntegral (a f : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, w => (a n - w) * f n + gridIntegral a f n (a n)

variable (f : ℕ → ℝ) {n : ℕ} {A : Tree X n}

@[simp] lemma charge_twig (x : X) (n : ℕ) : charge f n (twig x n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [charge,twig,ih]

lemma Live.leaves_pos (ha : Live n A) : 1 ≤ leaves n A := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Live] at ha
    rw [leaves]
    obtain ⟨b,hb⟩ := exists_mem_of_ne_zero ha.1
    have hu : leaves n b ∈ A.map (leaves n) := mem_map_of_mem _ hb
    obtain ⟨t,he⟩ := exists_cons_of_mem hu
    rw [he,sum_cons]
    exact le_add_right (ih (ha.2 b hb))

lemma charge_nonneg (hf : ∀ j, 0 ≤ f j) (ha : Live n A) : 0 ≤ charge f n A := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Live] at ha
    rw [charge]
    have h : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha.1
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr h) (hf n)) (sum_nonneg ?_)
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    exact ih (ha.2 b hb)

lemma gridIntegral_nonneg {a : ℕ → ℝ} {w : ℝ} (h : Grid a n w) (hf : ∀ j, 0 ≤ f j) :
    0 ≤ gridIntegral a f n w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gridIntegral]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr h.hw) (hf n)) (ih ?_)
    exact ⟨h.toMasses,by cases n with
      | zero => exact le_rfl
      | succ n => exact h.smaller n,fun e => e ▸ h.terminal,h.positive n⟩

private def inc (q : T → ℝ) (y : ℝ) (A B : Multiset T) :=
  ((B.card : ℝ) - A.card) * y + ((B.map q).sum - (A.map q).sum)

private lemma inc_child (q : T → ℝ) (y : ℝ) (A : Multiset T) (b c : T) :
    inc q y (b ::ₘ A) (c ::ₘ A) = q c - q b := by
  simp only [inc,card_cons,map_cons,sum_cons]
  ring

private lemma inc_keep (q : T → ℝ) (y : ℝ) (A B : Multiset T) (b : T) :
    inc q y (b ::ₘ A) (b ::ₘ B) = inc q y A B := by
  simp only [inc,card_cons,map_cons,sum_cons,Nat.cast_add]
  ring

private lemma turn_increment (D : T → SumFn T) (s : T) (l : T → ℕ)
    (hs : l s = 1) (hD : ∀ t, FiniteSum (D t)) (v w : ℝ) (A : Multiset T)
    (q : T → ℝ) (y : ℝ) (hq : q s = 0) :
    turn (signNode l) A (branch D s v A w) (inc q y A) =
      (A.card * v - w) * y + (A.map (fun t =>
        turn (fun u => (-1:ℝ)^l u) t (D t) (fun u => q u - q t))).sum := by
  induction A using Multiset.induction_on generalizing w with
  | empty =>
    simp [turn,signNode,branch_zero,inc,hs,hq]
  | cons b A ih =>
    rw [turn_cons D s l hD]
    simp_rw [inc_child,inc_keep]
    rw [ih,card_cons,map_cons,sum_cons,Nat.cast_add,Nat.cast_one]
    ring

lemma Grid.charge_gain {a : ℕ → ℝ} {w : ℝ} (h : Grid a n w) (hf : ∀ j, 0 ≤ f j)
    (x : X) (ha : Live n A) :
    turn (parity n) A (choose a x n w A) (fun B => charge f n B - charge f n A) ≤
      charge f n A + leaves n A * gridIntegral a f n w := by
  induction n generalizing w with
  | zero => simp [turn,choose,charge,gridIntegral]
  | succ n ih =>
    have hd : Grid a n (a n) :=
      ⟨h.toMasses,by cases n with
        | zero => exact le_rfl
        | succ n => exact h.smaller n,fun e => e ▸ h.terminal,h.positive n⟩
    have hn : w ≤ a n := h.hw
    have hL : (1:ℝ) ≤ leaves (n+1) A := by exact_mod_cast ha.leaves_pos
    rw [Live] at ha
    have ha1 : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha.1
    have hu : a n ≤ 1 := by
      have h' : Antitone a := antitone_nat_of_succ_le h.smaller
      exact (h' (Nat.zero_le n)).trans_eq h.terminal
    have h0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha1)) (hf n)
    have h1 := le_mul_of_one_le_left (mul_nonneg (sub_nonneg.mpr hn) (hf n)) hL
    have he (B : Tree X (n+1)) :
        charge f (n+1) B - charge f (n+1) A = inc (charge f n) (f n) A B := by
      simp only [charge,inc]
      ring
    simp_rw [he]
    rw [choose_succ]
    have hz := turn_increment (choose a x n (a n)) (twig x n) (leaves n)
      (twig_leaves x n) (finite_choose a x n _) (a n) w A (charge f n) (f n)
      (charge_twig f x n)
    refine hz.trans_le ?_
    have ht := sum_map_le_sum_map (s := A)
      (fun t => turn (parity n) t (choose a x n (a n) t)
        (fun u => charge f n u - charge f n t))
      (fun t => charge f n t + leaves n t * gridIntegral a f n (a n))
      (fun b hb => ih hd (ha.2 b hb))
    have hc : (A.map (fun t => (leaves n t:ℝ))).sum = leaves (n+1) A := by
      rw [leaves, Nat.cast_multiset_sum,Multiset.map_map]
      rfl
    rw [sum_map_add,sum_map_mul_right,hc] at ht
    rw [gridIntegral]
    apply (add_le_add le_rfl ht).trans
    have hc' : charge f (n+1) A = ((A.card : ℝ) - 1) * f n +
        (A.map (charge f n)).sum := rfl
    rw [hc']
    linarith only [h0,h1]

lemma Grid.charge_step {a : ℕ → ℝ} {w : ℝ} (h : Grid a n w) (hf : ∀ j, 0 ≤ f j)
    (x : X) (ha : Live n A) :
    turn (parity n) A (choose a x n w A) (fun B => charge f n B + gridIntegral a f n w) ≤
      3 * leaves n A * (charge f n A + gridIntegral a f n w) := by
  let L := turn (parity n) A (choose a x n w A)
  have fin : FiniteSum L := finite_turn _ _ (finite_choose ..)
  have hm : L (fun _ => 1) = 2 * leaves n A - w :=
    (variation a h.toMasses x n w h.hw h.h₀ A ha).2
  have hg := Grid.charge_gain f h hf x ha
  have he : (fun B : Tree X n => charge f n B + gridIntegral a f n w) =
      (fun B => (charge f n B - charge f n A) +
        (charge f n A + gridIntegral a f n w) * 1) := by funext; ring
  change L _ ≤ _
  rw [he,fin.add,fin.mul,hm]
  apply (add_le_add hg le_rfl).trans
  have hc := charge_nonneg f hf ha
  have hd := gridIntegral_nonneg f h hf
  have hL : (1:ℝ) ≤ leaves n A := by exact_mod_cast ha.leaves_pos
  nlinarith only [mul_le_mul_of_nonneg_right hL hc,
    mul_nonneg h.hw' (add_nonneg hc hd)]

theorem Grid.charge_total {a : ℕ → ℝ} {w : ℝ} (h : Grid a n w) (hf : ∀ j, 0 ≤ f j)
    (l : List X) (ha : Live n A) {R : ℝ}
    (hr : 3 * (leaves n A + (l.length:ℝ)) ≤ R) :
    variationSum a n w l A (fun B => charge f n B + gridIntegral a f n w) ≤
      R ^ l.length * (charge f n A + gridIntegral a f n w) := by
  have h0 : 0 ≤ R := le_trans (by positivity) hr
  induction l generalizing A with
  | nil => simp
  | cons x l ih =>
    rw [variation_cons,List.length_cons,pow_succ,mul_assoc]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hr
    let L := turn (parity n) A (choose a x n w A)
    have hp : Positive L := (variation a h.toMasses x n w h.hw h.h₀ A ha).1
    have hs : Supported L (Placed x n A) := supported_turn _ _ (choose_supported a x n w A)
    have hfL : FiniteSum L := finite_turn _ _ (finite_choose ..)
    have hb : L (fun B => variationSum a n w l B
          (fun C => charge f n C + gridIntegral a f n w)) ≤
        L (fun B => R^l.length * (charge f n B + gridIntegral a f n w)) := by
      refine hp.mono hfL hs fun B hb => ?_
      have he : (leaves n B:ℝ) ≤ leaves n A + 1 := by exact_mod_cast hb.leaves_le
      exact ih (hb.live ha) (by linarith)
    rw [hfL.mul] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ((Grid.charge_step f h hf x ha).trans ?_)
      (pow_nonneg h0 _))
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) l.length])
      (add_nonneg (charge_nonneg f hf ha) (gridIntegral_nonneg f h hf))

theorem Grid.many_charge {a : ℕ → ℝ} {w : ℝ} (h : Grid a n w) (hf : ∀ j, 0 ≤ f j)
    {l : List X} (ha : Live n A) {R b : ℝ}
    (hr : 3 * (leaves n A + (l.length:ℝ)) ≤ R) (hb : 0 ≤ b)
    {G : Tree X n → ℝ}
    (hG : ∀ B, Reach n l A B → |G B| ≤ b * (charge f n B + gridIntegral a f n w)) :
    |many a n w l A G| ≤ b * (R ^ l.length * (charge f n A + gridIntegral a f n w)) := by
  have he := h.dominate (l := l) (g := fun B => b * (charge f n B + gridIntegral a f n w))
    ha hG
  rw [(finite_variationSum ..).mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Grid.charge_total f h hf l ha hr) hb)

end
end SKSharp.Signed
