module
public import HeatAffine
public import HeatSKCoordinates
public import HeatSplit

@[expose] public section

open Set Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow
noncomputable section

open FourPapersCommon QuantitativePaper SpinGlass.Targets Signed

private theorem coordinate_zero {I S : Type} [Fintype I] [Fintype S] (F : I → FiniteStateField S) :
    coordinateMap F (fun _ => 0) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [coordinateMap_apply]
  simp only [zero_mul,zero_smul,Finset.sum_const_zero,zero_apply]

structure Schedule (n k : ℕ) where
  scheme : RSBScheme k
  first_zero : scheme.q 1 = 0
  floor : ℝ
  floor_pos : 0 < floor
  floor_le : floor ≤ scheme.m 1
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  oldTime : ℝ
  oldTime_range : oldTime ∈ Icc (0:ℝ) 1
  clock : ℝ → ℝ
  clock_mono : Monotone clock
  clock_zero : clock 0 = 0
  clock_one : clock 1 = 1

namespace Schedule

variable {n k : ℕ} (P : Schedule n k)

abbrev depth (_P : Schedule n k) : ℕ := k+3
abbrev rootIndex (_P : Schedule n k) : ℕ := k+2

def level : ℕ → ℝ
  | 0 => 1
  | j+1 => P.scheme.q (k+2-j)

@[simp] theorem level_zero : P.level 0 = 1 := rfl

@[simp] theorem level_one : P.level 1 = 1 := by simp [level,P.scheme.q_top]

@[simp] theorem level_root : P.level P.rootIndex = 0 := by
  change P.scheme.q (k+2-(k+1)) = 0
  rw [show k+2-(k+1)=1 by omega,P.first_zero]

theorem level_succ_le (i : ℕ) : P.level (i+1) ≤ P.level i := by
  cases i with
  | zero => simp
  | succ i =>
    change P.scheme.q (k+2-(i+1)) ≤ P.scheme.q (k+2-i)
    exact P.scheme.q_mono' _ (by omega) _ (by omega)

def fieldRate : ℝ := (1-P.oldTime)*P.beta^2
def bondVariance : ℝ := P.oldTime * (P.beta^2/(n+1:ℝ))
def alpha : ℝ := (n:ℝ)*P.bondVariance
def scalarRate : ℝ := P.fieldRate+P.alpha

theorem fieldRate_nonneg : 0 ≤ P.fieldRate := mul_nonneg (sub_nonneg.mpr P.oldTime_range.2) (sq_nonneg _)
theorem bondVariance_nonneg : 0 ≤ P.bondVariance := mul_nonneg P.oldTime_range.1 (by positivity)
theorem scalarRate_nonneg : 0 ≤ P.scalarRate := add_nonneg P.fieldRate_nonneg
  (mul_nonneg (Nat.cast_nonneg _) P.bondVariance_nonneg)

def mass : ℕ → ℝ
  | 0 => 1
  | i+1 => vectorRootInterpolationMass P.scheme P.floor i

theorem mass_pos (i : ℕ) : 0 < P.mass i := by
  cases i with
  | zero => exact zero_lt_one
  | succ i =>
    have hm := vectorRootInterpolationMass_antitone P.scheme P.floor P.floor_le
      (show i ≤ max i (k+1) from le_max_left ..)
    have hmax : ¬ max i (k+1) < k+1 := not_lt.mpr (le_max_right _ _)
    exact P.floor_pos.trans_le (by simpa only [mass,vectorRootInterpolationMass,ite_eq_right hmax] using hm)

def variance (coupled : Bool) (i : ℕ) : Coord (n+1) → ℝ
  | .inl j =>
    if i < P.rootIndex then
      if coupled = false ∧ j = Fin.last n then P.scalarRate*(P.clock (P.level i)-P.clock (P.level (i+1)))
      else P.fieldRate*(P.level i-P.level (i+1))
    else 0
  | .inr none => if i = P.rootIndex then P.oldTime*(P.beta^2/2) else 0
  | .inr (some E) => if i = P.rootIndex then
      if coupled = false ∧ incident E then 0 else P.bondVariance
    else 0

theorem variance_nonneg (coupled : Bool) (i : ℕ) (j : Coord (n+1)) : 0 ≤ P.variance coupled i j := by
  rcases j with j | j
  · simp only [variance]
    split_ifs
    · exact mul_nonneg P.scalarRate_nonneg (sub_nonneg.mpr (P.clock_mono (P.level_succ_le _)))
    · exact mul_nonneg P.fieldRate_nonneg (sub_nonneg.mpr (P.level_succ_le _))
    · exact le_rfl
  · cases j with
    | none =>
      simp only [variance]
      split_ifs
      · exact mul_nonneg P.oldTime_range.1 (by positivity)
      · exact le_rfl
    | some E => simp only [variance]; split_ifs <;> first | exact le_rfl | exact P.bondVariance_nonneg

abbrev Tags (_P : Schedule n k) (X : Type) := X ⊕ (Coord (n+1) × Bool)

def cascade {X : Type} (observe : X → Configuration (n+1) → ℝ) :
    Cascade (Configuration (n+1)) (Coord (n+1)) (P.Tags X) where
  energy := fun _ => 0
  observation x := match x with
    | .inl x => observe x
    | .inr (j,_) => feature j
  mass := P.mass
  mass_one := rfl
  mass_pos := P.mass_pos
  edge := fun _ => 0

def rowClock {X : Type} (observe : X → Configuration (n+1) → ℝ) : Clock (P.cascade observe) :=
  Clock.affine _ (fun j => .inr (j,false)) (fun j => .inr (j,true))
    (fun _ h => Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj h)))
    (fun _ => rfl) (P.variance false) (P.variance true) (P.variance_nonneg false) (P.variance_nonneg true)

theorem edge_one {X : Type} (obs : X → Configuration (n+1) → ℝ) (i : ℕ) :
    (P.rowClock obs).edge i 1 = coordinateMap vectorFeature (fun j => Real.sqrt (P.variance true i j)) := by
  simp only [Clock.edge,rowClock,Clock.affine,affineVariance,sub_self,zero_mul,one_mul,zero_add]
  rfl

theorem endpoint_zeroEdge {X : Type} (obs : X → Configuration (n+1) → ℝ) (t : ℝ) :
    (P.rowClock obs).edge 0 t = 0 := by
  have h (coupled : Bool) (j : Coord (n+1)) : P.variance coupled 0 j = 0 := by
    rcases j with j | j
    · simp [variance,show P.level (0+1) = 1 by exact P.level_one]
    · cases j <;> simp [variance]
  simp only [Clock.edge,rowClock,Clock.affine,affineVariance,h,mul_zero,add_zero,Real.sqrt_zero]
  exact coordinate_zero _

theorem endpoint_edge {X : Type} (obs : X → Configuration (n+1) → ℝ) (j : ℕ) (hj : j ≤ k+1) :
    (P.rowClock obs).edge (j+1) 1 = vectorRootInterpolationScaledDirection P.scheme P.beta P.oldTime j := by
  rw [edge_one]
  by_cases h : j < k+1
  · have hi : j+1 < P.rootIndex := by change j+1 < k+2; omega
    rw [vectorRootInterpolationScaledDirection_field _ _ _ P.oldTime_range.2 _ h,← field_map]
    congr 1
    funext c
    rcases c with i | e
    · simp only [variance,ite_eq_left hi,Bool.true_eq_false,false_and,ite_false,fieldRate,level]
      rw [show k+2-(j+1) = k+1-j by omega,mul_assoc]
    · cases e <;> simp [variance,h.ne]
  · have hj' : j = k+1 := by omega
    subst j
    rw [vectorRootInterpolationScaledDirection,vectorRootInterpolationIncreasing,vectorRootInterpolationDirection]
    simp only [le_refl,decide_true,finiteStateScheduleScale,ite_true,lt_self_iff_false,ite_false]
    have hm (c : Coord (n+1)) : Real.sqrt (P.variance true P.rootIndex c) =
        Real.sqrt P.oldTime * (match c with
        | .inl _ => 0
        | .inr none => P.beta/Real.sqrt 2
        | .inr (some _) => P.beta/Real.sqrt ((n+1:ℕ):ℝ)) := by
      rcases c with i|e
      · simp [variance]
      · cases e with
        | none => simp [variance,Real.sqrt_mul P.oldTime_range.1,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq P.beta_nonneg]
        | some E => simp [variance,bondVariance,Real.sqrt_mul P.oldTime_range.1,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq P.beta_nonneg]
    apply coordMap_eq_of_basis
    intro i
    rw [hm i]
    ext σ
    simp only [smul_apply,PiLp.smul_apply,smul_eq_mul]
    rcases i with i|e
    · rw [vectorInterpolationDisorderDirection_basis_inl]
      simp
    · rw [vectorInterpolationDisorderDirection_basis_inr]
      cases e <;> simp [vectorCompletedSpinCoefficient,vectorFeature,feature,mul_assoc]

end Schedule
end
end SKSharp.Heat.SKRow
