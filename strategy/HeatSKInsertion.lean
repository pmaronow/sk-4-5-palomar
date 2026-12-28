module
public import HeatSKSchedule
public import HeatRelabel
public import HeatPairTest

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open FourPapersCommon QuantitativePaper Signed

variable {n k : ℕ} (P : Schedule n k) {X : Type}

def actualCascade (obs : X → Configuration (n+1) → ℝ) (t : ℝ) :
    Cascade (Configuration (n+1)) (Coord (n+1)) X :=
  ((P.rowClock obs).atTime t).relabel Sum.inl

def namedPair (x y : X) (i : Coord (n+1)) (z : X) : P.Tags X :=
  if z=x then .inr (i,false) else if z=y then .inr (i,true) else .inl z

theorem namedPair_injective (x y : X) (i : Coord (n+1)) : Function.Injective (P.namedPair x y i) := by
  intro a b h
  by_cases ax : a=x <;> by_cases ay : a=y <;> by_cases bx : b=x <;> by_cases by' : b=y <;>
    simp_all [namedPair]

theorem namedPair_map {x y : X} (h : ℕ) (A : Tree X h)
    (hx : x ∉ labels h A) (hy : y ∉ labels h A) (i : Coord (n+1)) :
    mapTree (P.namedPair x y i) h A = mapTree Sum.inl h A :=
  mapTree_congr _ _ h A (fun z hz => by
    have hzx : z ≠ x := fun he => hx (he ▸ hz)
    have hzy : z ≠ y := fun he => hy (he ▸ hz)
    simp [namedPair,hzx,hzy])

theorem namedPair_observation (obs : X → Configuration (n+1) → ℝ) (t : ℝ)
    {x y : X} (hxy : x ≠ y) (i : Coord (n+1)) :
    ((P.rowClock obs).atTime t).relabel (P.namedPair x y i) =
      (((P.actualCascade obs t).changeMark x (feature i)).changeMark y (feature i)) := by
  have heq : ((P.rowClock obs).atTime t).relabel (P.namedPair x y i) =
      (P.actualCascade obs t).observe (fun z => ((P.rowClock obs).atTime t).observation (P.namedPair x y i z)) := rfl
  have hobs : (P.actualCascade obs t).observation = obs := rfl
  have htag : ((P.rowClock obs).atTime t).observation = (P.cascade obs).observation := rfl
  rw [heq]
  change Cascade.observe (P.actualCascade obs t) _ = Cascade.observe (P.actualCascade obs t) _
  congr 1
  funext z
  change ((P.rowClock obs).atTime t).observation (P.namedPair x y i z) =
    Function.update (Function.update (P.actualCascade obs t).observation x (feature i)) y (feature i) z
  rw [hobs,htag]
  by_cases hx : z=x
  · subst z
    simp [namedPair,cascade,Function.update_of_ne hxy]
  · by_cases hy : z=y
    · subst z
      simp [namedPair,cascade,hxy.symm]
    · simp [namedPair,cascade,hx,hy]

theorem available_named (obs : X → Configuration (n+1) → ℝ) (h : ℕ) (A : Tree X h) :
    (P.rowClock obs).available h (mapTree Sum.inl h A) := by
  intro i
  rw [mapTree_labels]
  constructor <;> intro hm <;> obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm <;> cases hz

theorem edge_closed_continuous (obs : X → Configuration (n+1) → ℝ) (i : ℕ) :
    ContinuousOn ((P.rowClock obs).edge i) (Icc 0 1) := by
  unfold rowClock
  apply Clock.affine_closed_continuity

theorem edge_closed_bounded (obs : X → Configuration (n+1) → ℝ) (i : ℕ) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ‖(P.rowClock obs).edge i t‖ ≤ B := by
  unfold rowClock
  apply Clock.affine_closed_bound

def halfVariance (i : Coord (n+1)) (j : ℕ) : ℝ := (P.variance true j i-P.variance false j i)/2

def insertionTerm (obs : X → Configuration (n+1) → ℝ) (t : ℝ) (x y : X)
    (h : ℕ) (u : ℝ) (A : Tree X h) (H : FiniteStateField (Configuration (n+1))) : ℝ :=
  ∑ i : Coord (n+1), commonRate x y (P.halfVariance i) h A*
    (((P.actualCascade obs t).changeMark x (feature i)).changeMark y (feature i)).value h u A H

set_option maxHeartbeats 900000 in
theorem value_derivative_insert (obs : X → Configuration (n+1) → ℝ) {x y : X} (hxy : x ≠ y)
    (h : ℕ) (u : ℝ) (A : Tree X h) (hu : h=0 → u=1)
    (hx : x ∉ labels h A) (hy : y ∉ labels h A) (H : FiniteStateField (Configuration (n+1)))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun q => (P.actualCascade obs q).value h u A H)
      (many P.mass h u [x,y] A (fun B => P.insertionTerm obs t x y h u B H)) (Icc 0 1) t := by
  let c := P.rowClock obs
  have hdom : Ioo (0:ℝ) 1 ⊆ c.domain := fun _ h => h
  have hd := c.closed_value_derivative zero_lt_one hdom (P.edge_closed_continuous obs) (P.edge_closed_bounded obs)
    h u (mapTree Sum.inl h A) (P.available_named obs h A) hu H ht
  simp_rw [Cascade.value_relabel] at hd
  refine hd.congr_deriv ?_
  let J (B : Tree (P.Tags X) h) := (c.atTime t).value h u B H
  change (∑ i : Coord (n+1),
    weightedPair P.mass (Sum.inr (i,false)) (Sum.inr (i,true)) h u (mapTree Sum.inl h A)
      (commonRate (Sum.inr (i,false)) (Sum.inr (i,true)) (P.halfVariance i) h) J) = _
  unfold insertionTerm
  rw [(finite_many_pair P.mass x y h u A).sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx' : P.namedPair x y i x = .inr (i,false) := by simp [namedPair]
  have hy' : P.namedPair x y i y = .inr (i,true) := by simp [namedPair,hxy.symm]
  have he := weightedPair_relabel (P.namedPair_injective x y i) P.mass x y (P.halfVariance i) h u A J
  rw [hx',hy',P.namedPair_map h A hx hy i] at he
  rw [he]
  apply congrArg (many P.mass h u [x,y] A)
  funext B
  change _ * ((P.rowClock obs).atTime t).value h u (mapTree (P.namedPair x y i) h B) H = _
  rw [Cascade.value_relabel,P.namedPair_observation obs t hxy i]

end
end SKSharp.Heat.SKRow.Schedule
