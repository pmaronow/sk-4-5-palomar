module
public import RowKernel

@[expose] public section

open Multiset

namespace SKSharp.Heat
noncomputable section

open Signed

variable {T : Type}

def childWeight (w : T → ℝ) (A : Multiset T) : ℝ := (A.map w).sum

@[simp] theorem childWeight_zero (w : T → ℝ) : childWeight w (0 : Multiset T) = 0 := rfl

@[simp] theorem childWeight_cons (w : T → ℝ) (b : T) (A : Multiset T) :
    childWeight w (b ::ₘ A) = w b+childWeight w A := by simp [childWeight]

theorem childWeight_eq_zero (w : T → ℝ) (A : Multiset T) (hw : ∀ b ∈ A, w b = 0) :
    childWeight w A = 0 := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons a A ih => rw [childWeight_cons, hw a (mem_cons_self _ _), zero_add,
      ih (fun b hb => hw b (mem_cons_of_mem hb))]

theorem branch_support_zeroWeight (D : T → SumFn T) (s : T) (v u : ℝ) (A : Multiset T)
    (w : T → ℝ) (hS : w s = 0) (hA : ∀ b ∈ A, w b = 0)
    (hD : ∀ b ∈ A, Supported (D b) (fun c => w c = 0)) :
    Supported (branch D s v A u) (fun B => childWeight w B = 0) := by
  intro f g h
  induction A using Multiset.induction_on generalizing u f g with
  | empty =>
    simp only [branch_zero]
    rw [h _ (by change childWeight w (s ::ₘ 0) = 0; rw [childWeight_cons,childWeight_zero,hS,add_zero])]
  | cons a A ih =>
    simp only [branch_cons]
    have ha := hA a (mem_cons_self _ _)
    have hrest : ∀ b ∈ A, w b = 0 := fun b hb => hA b (mem_cons_of_mem hb)
    rw [(hD a (mem_cons_self _ _)) _ _ (fun c hc => h _ (by simp [hc,childWeight_eq_zero w A hrest]))]
    rw [ih (u-v) hrest (fun b hb => hD b (mem_cons_of_mem hb)) _ _
      (fun B hB => h _ (by simp [ha,hB]))]

def sameChild (D E : T → SumFn T) (w : T → ℝ) (b : T) : SumFn T :=
  fun f => D b (fun c => E c (fun a => w a*f a))

def newChild (E : T → SumFn T) (w : T → ℝ) (s : T) : SumFn T :=
  fun f => E s (fun a => w a*f a)

theorem branch_pair_sameChild (D E : T → SumFn T) (s t : T) (v u : ℝ) (A : Multiset T)
    (w : T → ℝ) (hS : w s = 0) (hT : w t = 0) (hA : ∀ b ∈ A, w b = 0)
    (hD : ∀ b ∈ A, Supported (D b) (fun c => w c = 0))
    (hE : ∀ b ∈ A, Supported (E b) (fun c => w c = 0))
    (hfD : ∀ b, FiniteSum (D b)) (hfE : ∀ b, FiniteSum (E b)) (f : Multiset T → ℝ) :
    branch D s v A u (fun B => branch E t v B u (fun C => childWeight w C * f C)) =
      liftNode (sameChild D E w) (newChild E w s) v A u f := by
  induction A using Multiset.induction_on generalizing u f with
  | empty =>
    simp only [branch_zero,branch_cons,childWeight_cons,childWeight_zero,add_zero,hS,hT,
      zero_add,zero_mul,mul_zero,liftNode,newChild]
    rfl
  | cons a A ih =>
    have ha := hA a (mem_cons_self _ _)
    have hrest : ∀ b ∈ A, w b = 0 := fun b hb => hA b (mem_cons_of_mem hb)
    have hDr : ∀ b ∈ A, Supported (D b) (fun c => w c = 0) := fun b hb => hD b (mem_cons_of_mem hb)
    have hEr : ∀ b ∈ A, Supported (E b) (fun c => w c = 0) := fun b hb => hE b (mem_cons_of_mem hb)
    have hDa := hD a (mem_cons_self _ _)
    have hEa := hE a (mem_cons_self _ _)
    let F := fun C => childWeight w C * f C
    have hcross₁ : D a (fun b => branch E t v A (u-v) (fun B => F (b ::ₘ B))) = 0 := by
      rw [hDa _ (fun _ => 0) (fun b hb => ?_), (hfD a).zero]
      rw [branch_support_zeroWeight E t v (u-v) A w hT hrest hEr _ (fun _ => 0)
        (fun B hB => by simp [F,hB,hb]), (finite_branch E t v A (u-v) hfE).zero]
    have hcross₂ : branch D s v A (u-v) (fun B => E a (fun b => F (b ::ₘ B))) = 0 := by
      rw [branch_support_zeroWeight D s v (u-v) A w hS hrest hDr _ (fun _ => 0)
        (fun B hB => ?_), (finite_branch D s v A (u-v) hfD).zero]
      rw [hEa _ (fun _ => 0) (fun b hb => by simp [F,hB,hb])]
      exact (hfE a).zero
    rw [branch_cons, lift_cons]
    simp_rw [branch_cons E t v]
    rw [(hfD a).add,(finite_branch D s v A (u-v) hfD).add,hcross₁,hcross₂,add_zero,zero_add]
    have hsingle : (fun b => F (b ::ₘ A)) = (fun b => w b*f (b ::ₘ A)) :=
      funext fun b => by simp [F,childWeight_eq_zero w A hrest]
    rw [hsingle]
    have htail : (fun B => F (a ::ₘ B)) = (fun B => childWeight w B*f (a ::ₘ B)) :=
      funext fun B => by simp [F,ha]
    rw [htail,ih (u-v) hrest hDr hEr (fun B => f (a ::ₘ B))]
    rfl

end
end SKSharp.Heat
