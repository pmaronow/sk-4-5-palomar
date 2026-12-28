module
public import HeatPrune
public import HeatRate

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Signed
noncomputable section

variable {X Y : Type}

def mapTree (f : X → Y) : (n : ℕ) → Tree X n → Tree Y n
  | 0, T => T.map f
  | n+1, T => T.map (mapTree f n)

@[simp] theorem mapTree_zero (f : X → Y) (n : ℕ) : mapTree f n 0 = 0 := by
  cases n <;> exact map_zero _

@[simp] theorem mapTree_twig (f : X → Y) (x : X) (n : ℕ) : mapTree f n (twig x n) = twig (f x) n := by
  induction n with
  | zero => simp [mapTree,twig]
  | succ n ih => simp [mapTree,twig,ih]

theorem mapTree_labels (f : X → Y) (n : ℕ) (A : Tree X n) :
    labels n (mapTree f n A) = (labels n A).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [labels,mapTree,bind_map,map_bind,ih]

theorem mapTree_congr (f g : X → Y) (n : ℕ) (A : Tree X n)
    (h : ∀ x ∈ labels n A, f x = g x) : mapTree f n A = mapTree g n A := by
  induction n with
  | zero => exact Multiset.map_congr rfl h
  | succ n ih =>
    apply Multiset.map_congr rfl
    intro B hB
    exact ih B (fun x hx => h x (Heat.label_of_child hB hx))

private theorem branch_relabel {P Q : Type} (f : P → Q) (D : P → SumFn P) (D' : Q → SumFn Q)
    (hD : ∀ t g, D t (fun z => g (f z)) = D' (f t) g)
    (s : P) (v u : ℝ) (A : Multiset P) (g : Multiset Q → ℝ) :
    branch D s v A u (fun B => g (B.map f)) = branch D' (f s) v (A.map f) u g := by
  induction A using Multiset.induction_on generalizing u g with
  | empty => simp
  | cons B A ih =>
    simp only [map_cons,branch_cons]
    rw [hD B (fun C => g (C ::ₘ A.map f)),ih (u-v) (fun C => g (f B ::ₘ C))]

theorem choose_relabel (f : X → Y) (a : ℕ → ℝ) (x : X) (n : ℕ) (u : ℝ)
    (A : Tree X n) (g : Tree Y n → ℝ) :
    choose a x n u A (fun B => g (mapTree f n B)) = choose a (f x) n u (mapTree f n A) g := by
  induction n generalizing u with
  | zero => simp only [choose,mapTree,map_cons]
  | succ n ih =>
    rw [choose_succ,choose_succ,mapTree]
    have h := branch_relabel (mapTree f n) (choose a x n (a n)) (choose a (f x) n (a n))
      (ih (a n)) (twig x n) (a n) u A g
    simpa only [mapTree,mapTree_twig] using h

theorem many_relabel (f : X → Y) (a : ℕ → ℝ) (n : ℕ) (u : ℝ) (xs : List X)
    (A : Tree X n) (g : Tree Y n → ℝ) :
    many a n u xs A (fun B => g (mapTree f n B)) = many a n u (xs.map f) (mapTree f n A) g := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    simp only [many,List.map_cons,ih]
    exact choose_relabel f a x n u A (fun B => many a n u (xs.map f) B g)

end
end SKSharp.Signed

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X Y : Type}

theorem commonRate_relabel {f : X → Y} (hf : Function.Injective f)
    (x y : X) (r : ℕ → ℝ) (n : ℕ) (A : Tree X n) :
    commonRate (f x) (f y) r n (mapTree f n A) = commonRate x y r n A := by
  have hm (j : ℕ) (B : Tree X j) (z : X) : f z ∈ labels j (mapTree f j B) ↔ z ∈ labels j B := by
    rw [mapTree_labels,Multiset.mem_map]
    exact ⟨fun ⟨s,hs,he⟩ => hf he ▸ hs,fun hz => ⟨z,hz,rfl⟩⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [commonRate,mapTree,childWeight,map_map,Function.comp_def,hm,ih]

theorem weightedPair_relabel {f : X → Y} (hf : Function.Injective f)
    (a : ℕ → ℝ) (x y : X) (r : ℕ → ℝ) (n : ℕ) (u : ℝ) (A : Tree X n) (g : Tree Y n → ℝ) :
    weightedPair a (f x) (f y) n u (mapTree f n A) (commonRate (f x) (f y) r n) g =
      weightedPair a x y n u A (commonRate x y r n) (fun B => g (mapTree f n B)) := by
  have h := many_relabel f a n u [x,y] A (fun B => commonRate (f x) (f y) r n B*g B)
  simpa only [List.map_cons,List.map_nil,commonRate_relabel hf,weightedPair] using h.symm

namespace Cascade

open FourPapersCommon

variable {S I : Type*} [Fintype S] [Fintype I]

def relabel (d : Cascade S I Y) (f : X → Y) : Cascade S I X where
  energy := d.energy
  observation := d.observation ∘ f
  mass := d.mass
  mass_one := d.mass_one
  mass_pos := d.mass_pos
  edge := d.edge

theorem value_relabel (d : Cascade S I Y) (f : X → Y) (n : ℕ) (u : ℝ) (A : Tree X n)
    (H : FiniteStateField S) : d.value n u (mapTree f n A) H = (d.relabel f).value n u A H := by
  induction n generalizing u H with
  | zero => simp only [value_zero,mapTree,map_map,relabel,Function.comp_def]
  | succ n ih =>
    rw [value_succ,value_succ,mapTree]
    change node (d.potential (n+1) H) _ (d.mass n) u (A.map (mapTree f n)) =
      node (d.potential (n+1) H) _ (d.mass n) u A
    simp only [node,card_map,map_map,Function.comp_def]
    congr 2
    apply Multiset.map_congr rfl
    intro B _
    exact congrArg (fun q => average (d.edge n) q H) (funext fun Y => ih (d.mass n) B Y)

end Cascade
end
end SKSharp.Heat
