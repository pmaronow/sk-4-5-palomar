module
public import HeatMarkedNames

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open FourPapersCommon QuantitativePaper Signed MarkedNames

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

variable {n k : ℕ} (P : Schedule n k)

def effectiveCenter (q : ℝ) : ℝ := (P.scalarRate*P.clock q-P.fieldRate*q)/P.alpha

theorem effectiveCenter_eq (hα : P.alpha ≠ 0) (q : ℝ) :
    P.scalarRate*P.clock q = P.fieldRate*q+P.alpha*P.effectiveCenter q := by
  unfold effectiveCenter
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hα]
  ring

abbrev MarkTree (O : Type) := Tree (Name O) P.rootIndex

variable {O : Type} [Fintype O]

def markHeight (t : P.MarkTree O) (i : ℕ) : ℕ := pairHeight (mark i false) (mark i true) P.rootIndex t

def restPair (t : P.MarkTree O) (i : ℕ) (z : Name O → Configuration n) : ℝ :=
  let j := P.markHeight t i
  if j=0 then 0 else (P.alpha/2)*
    (overlap n (z (mark i false)) (z (mark i true))-P.effectiveCenter (P.level j))

def restPart (F : (O → Configuration n) → ℝ) (A : Cavity.Labels) (t : P.MarkTree O)
    (z : Name O → Configuration n) : ℝ :=
  F (fun x => z (Sum.inl x))*∏ i ∈ A, P.restPair t i z

def lastPair (i : ℕ) (z : Name O → Bool) : ℝ :=
  Paper.spinSign (z (mark i false))*Paper.spinSign (z (mark i true))

def lastPart (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels) (z : Name O → Bool) : ℝ :=
  (if b then L (fun x => z (Sum.inl x)) else 1)*∏ i ∈ U, lastPair i z

theorem restPart_congr (F : (O → Configuration n) → ℝ) (A : Cavity.Labels) (t : P.MarkTree O)
    {z w : Name O → Configuration n} (h : ∀ x ∈ active A, z x = w x) :
    P.restPart F A t z = P.restPart F A t w := by
  unfold restPart
  rw [show (fun x => z (Sum.inl x)) = (fun x => w (Sum.inl x)) from funext fun x=>h _ (active_original A x)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [restPair,restPair,h _ ((active_mark A i false).mpr hi),h _ ((active_mark A i true).mpr hi)]

theorem lastPart_congr (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels)
    {z w : Name O → Bool} (h : ∀ x ∈ active U, z x = w x) : lastPart L b U z = lastPart L b U w := by
  unfold lastPart
  rw [show (fun x => z (Sum.inl x)) = (fun x => w (Sum.inl x)) from funext fun x=>h _ (active_original U x)]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [lastPair,lastPair,h _ ((active_mark U i false).mpr hi),h _ ((active_mark U i true).mpr hi)]

omit [Fintype O] in
theorem restPart_geometry (F : (O → Configuration n) → ℝ) (A : Cavity.Labels) (t s : P.MarkTree O)
    (z : Name O → Configuration n) (h : ∀ i ∈ A, P.markHeight s i = P.markHeight t i) :
    P.restPart F A s z = P.restPart F A t z := by
  unfold restPart
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [restPair,h i hi]

omit [Fintype O] in
theorem restPart_insert (F : (O → Configuration n) → ℝ) (A : Cavity.Labels) (t s : P.MarkTree O)
    (z : Name O → Configuration n) {i : ℕ} (hi : i ∉ A)
    (h : ∀ j ∈ A, P.markHeight s j = P.markHeight t j) :
    P.restPart F (insert i A) s z = P.restPart F A t z * P.restPair s i z := by
  rw [← P.restPart_geometry F A t s z h]
  unfold restPart
  rw [Finset.prod_insert hi]
  ring

omit [Fintype O] in
theorem lastPart_insert (L : (O → Bool) → ℝ) (b : Bool) (U : Cavity.Labels)
    (z : Name O → Bool) {i : ℕ} (hi : i ∉ U) :
    lastPart L b (insert i U) z = lastPart L b U z * lastPair i z := by
  unfold lastPart
  rw [Finset.prod_insert hi]
  ring

def markedJointTestOn (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool)
    (A U : Cavity.Labels) (t : P.MarkTree O) (M : Finset (Name O)) (a : Assignment (Configuration (n+1)) M) : ℝ :=
  P.restPart F A t (fun x => restConfiguration (readAssignment a x)) *
    lastPart L b U (fun x => readAssignment a x (Fin.last n))

abbrev markedJointTest (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool)
    (A U : Cavity.Labels) (t : P.MarkTree O) : Assignment (Configuration (n+1)) (active (O := O) A) → ℝ :=
  P.markedJointTestOn F L b A U t (active A)

def W (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool) (A U : Cavity.Labels)
    (t : P.MarkTree O) (q : ℝ) : ℝ :=
  P.jointValue (fun _ _ => 1) (active A) (P.markedJointTest F L b A U t) q t 0

theorem markedJointTest_product (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool)
    (A U : Cavity.Labels) (hU : U ⊆ A) (t : P.MarkTree O) (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
    P.markedJointTest F L b A U t a =
      P.restPart F A t (readAssignment ((productAssignment (n := n) (active A) a).1)) *
      lastPart L b U (readAssignment ((productAssignment (n := n) (active A) a).2)) := by
  unfold markedJointTest markedJointTestOn
  congr 1
  · apply P.restPart_congr F A t
    intro x hx
    rw [read_mem _ hx,read_mem _ hx]
    rfl
  · apply lastPart_congr L b U
    intro x hx
    have hxA := active_mono hU hx
    rw [read_mem _ hxA,read_mem _ hxA]
    rfl

def scalarRoot (L : Finset (Name O)) (F : Assignment Bool L → ℝ) (t : P.MarkTree O) : ℝ :=
  (P.scalarCascade (fun _ _ => 1)).jointMoment L F P.depth (P.mass P.rootIndex) (t ::ₘ 0) 0

def restRoot (L : Finset (Name O)) (F : Assignment (Configuration n) L → ℝ) (t : P.MarkTree O) : ℝ :=
  (P.oldCascade (fun _ _ => 1)).jointMoment L F P.depth (P.mass P.rootIndex) (t ::ₘ 0) 0

def scalarZ (O : Type) : ℝ :=
  Real.exp (P.mass P.rootIndex*(P.scalarCascade (X := Name O) (fun _ _ => 1)).potential P.depth 0)

omit [Fintype O] in theorem scalarZ_pos : 0 < P.scalarZ O := Real.exp_pos _

theorem scalarRoot_one {A : Cavity.Labels} {t : P.MarkTree O} (h : valid P.rootIndex A t) :
    P.scalarRoot (active A) (fun _ => 1) t = P.scalarZ O := by
  unfold scalarRoot scalarZ
  apply Cascade.jointMoment_const_one
  · intro x hx
    rw [P.root_labels]
    exact count_valid h hx
  · intro _
    rfl
  · intro hc
    change k+3=0 at hc
    omega

theorem W_zero_product (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool)
    (A U : Cavity.Labels) (hU : U ⊆ A) (t : P.MarkTree O) :
    P.W F L b A U t 0 =
    P.restRoot (active A) (fun a => P.restPart F A t (readAssignment a)) t *
      P.scalarRoot (active A) (fun a => lastPart L b U (readAssignment a)) t := by
  unfold W
  rw [show (fun (_ : Name O) (_ : Configuration (n+1)) => (1:ℝ)) =
      (fun _ _ => (1:ℝ)*1) from funext fun _ => funext fun _ => (one_mul _).symm,
    show P.markedJointTest F L b A U t = _ from funext fun a => P.markedJointTest_product F L b A U hU t a]
  exact P.jointValue_zero_product (fun _ _ => 1) (fun _ _ => 1) (active A)
    (fun a => P.restPart F A t (readAssignment a)) (fun a => lastPart L b U (readAssignment a)) t

end
end SKSharp.Heat.SKRow.Schedule
