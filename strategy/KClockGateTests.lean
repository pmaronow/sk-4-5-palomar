module
public import KClockKnot
public import KCompactWindowSparse
public import HeatCompactRunLimit
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X : Type}

abbrev ClockGate (X : Type) := X × X × Bool

def clockGateFactor (B : ClockLevel → ℝ) (g : ClockGate X) (T : CompactTree X) : ℝ :=
  let b := if T.shareLeaf g.1 g.2.1 then 0 else B (T.sharedLevel g.1 g.2.1)
  if g.2.2 then b else 1-b

def clockGateProduct (B : ClockLevel → ℝ) (gs : List (ClockGate X)) (T : CompactTree X) : ℝ :=
  (gs.map (fun g => clockGateFactor B g T)).prod

def hardClockGate (q : ClockLevel) (r : ClockLevel) : ℝ :=
  if r=q then 1 else 0

theorem measurable_hardClockGate (q : ClockLevel) : Measurable (hardClockGate q) :=
  measurable_const.ite (measurableSet_singleton q) measurable_const

theorem hardClockGate_range (q r : ClockLevel) : hardClockGate q r ∈ Icc (0:ℝ) 1 := by
  unfold hardClockGate
  split_ifs <;> norm_num

theorem clockGateFactor_range {B : ClockLevel → ℝ} (hB : ∀ p, B p ∈ Icc (0:ℝ) 1)
    (g : ClockGate X) (T : CompactTree X) : clockGateFactor B g T ∈ Icc (0:ℝ) 1 := by
  unfold clockGateFactor
  split_ifs with h₁ h₂ h₂
  · norm_num
  · norm_num
  · exact hB _
  · exact ⟨sub_nonneg.mpr (hB _).2,sub_le_self _ (hB _).1⟩

theorem norm_clockGateProduct_le_one {B : ClockLevel → ℝ} (hB : ∀ p, B p ∈ Icc (0:ℝ) 1)
    (gs : List (ClockGate X)) (T : CompactTree X) : ‖clockGateProduct B gs T‖ ≤ 1 := by
  induction gs with
  | nil => simp [clockGateProduct]
  | cons g gs ih =>
    rw [clockGateProduct,List.map_cons,List.prod_cons,norm_mul,
      Real.norm_of_nonneg (clockGateFactor_range hB g T).1]
    exact (mul_le_mul_of_nonneg_right (clockGateFactor_range hB g T).2 (norm_nonneg _)).trans
      ((one_mul _).trans_le ih)

theorem continuous_clockGateProduct {B : ClockLevel → ℝ} (hB : Continuous B)
    (gs : List (ClockGate X)) (T : CompactShape X) :
    Continuous (fun p : clocks T => clockGateProduct B gs (realize T p)) := by
  induction gs with
  | nil => exact continuous_const
  | cons g gs ih =>
    unfold clockGateProduct
    simp only [List.map_cons,List.prod_cons]
    refine Continuous.mul ?_ ih
    unfold clockGateFactor
    simp_rw [shareLeaf_realize]
    split_ifs
    · exact continuous_const
    · exact hB.comp (continuous_sharedLevel g.1 g.2.1 T)
    · exact continuous_const
    · exact continuous_const.sub (hB.comp (continuous_sharedLevel g.1 g.2.1 T))

theorem measurable_clockGateProduct {B : ClockLevel → ℝ} (hB : Measurable B)
    (gs : List (ClockGate X)) (T : CompactShape X) :
    Measurable (fun p : clocks T => clockGateProduct B gs (realize T p)) := by
  let _ : BorelSpace (clocks T) := clockBorel T
  induction gs with
  | nil => exact measurable_const
  | cons g gs ih =>
    unfold clockGateProduct
    simp only [List.map_cons,List.prod_cons]
    refine Measurable.mul ?_ ih
    unfold clockGateFactor
    simp_rw [shareLeaf_realize]
    split_ifs
    · exact measurable_const
    · exact hB.comp (continuous_sharedLevel g.1 g.2.1 T).measurable
    · exact measurable_const
    · exact measurable_const.sub (hB.comp (continuous_sharedLevel g.1 g.2.1 T).measurable)

def clockGateBump (q : ClockLevel) (ε : ℝ) (r : ClockLevel) : ℝ :=
  max 0 (1-|(r:ℝ)-q|/ε)

theorem continuous_clockGateBump (q : ClockLevel) (ε : ℝ) : Continuous (clockGateBump q ε) := by
  unfold clockGateBump
  fun_prop

theorem clockGateBump_range (q : ClockLevel) {ε : ℝ} (hε : 0 < ε) (r : ClockLevel) :
    clockGateBump q ε r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hε.le))⟩

theorem clockGateBump_center (q : ClockLevel) (ε : ℝ) : clockGateBump q ε q = 1 := by
  simp [clockGateBump]

theorem clockGateBump_zero (q : ClockLevel) {ε : ℝ} (hε : 0 < ε)
    (r : ClockLevel) (h : ε ≤ |(r:ℝ)-q|) : clockGateBump q ε r = 0 := by
  unfold clockGateBump
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hε).mpr (by simpa only [one_mul] using h)))

mutual
  theorem CompactTree.sharedLevel_cases (x y : X) (T : CompactTree X) :
      T.sharedLevel x y = 1 ∨ T.sharedLevel x y ∈ T.forkNodes := by
    cases T with
    | leaf A => exact Or.inl rfl
    | fork q cs =>
      exact (CompactForest.sharedLevel_cases x y q cs).imp_right
        (fun h => Finset.mem_insert.mpr h)
  termination_by structural T

  theorem CompactForest.sharedLevel_cases (x y : X) (q : ClockLevel) (cs : CompactForest X) :
      CompactTree.sharedLevelForest x y q cs = 1 ∨ CompactTree.sharedLevelForest x y q cs = q ∨
        CompactTree.sharedLevelForest x y q cs ∈ CompactTree.forestForkNodes cs := by
    cases cs with
    | nil => exact Or.inr (Or.inl rfl)
    | cons T ts =>
      simp only [CompactTree.sharedLevelForest,CompactTree.forestForkNodes,Finset.mem_union]
      split_ifs
      · exact (CompactTree.sharedLevel_cases x y T).imp_right fun h => Or.inr (Or.inl h)
      · exact (CompactForest.sharedLevel_cases x y q ts).imp_right (fun h => h.imp_right Or.inr)
  termination_by structural cs
end

theorem clockGateProduct_eq_of_window {B : ClockLevel → ℝ} {J : Set ClockLevel} (q : ClockLevel)
    (hq : q ∈ J) (h1 : (1:ClockLevel) ∉ J) (hBq : B q = 1) (hB0 : ∀ p ∉ J, B p=0)
    (gs : List (ClockGate X)) (T U : CompactTree X)
    (hT : ∀ p ∈ T.forkNodes, p ∈ J → p=q) (hU : U.windowForks J = T.windowForks J) :
    clockGateProduct B gs U = clockGateProduct (hardClockGate q) gs U := by
  have hLev (x y : X) : B (U.sharedLevel x y) = hardClockGate q (U.sharedLevel x y) := by
    let r := U.sharedLevel x y
    by_cases hr : r∈J
    · have he : r=q := by
        rcases U.sharedLevel_cases x y with h|h
        · exact False.elim (h1 (h ▸ hr))
        · have hM : r ∈ U.windowForks J := (CompactTree.mem_windowForks J r U).mpr ⟨hr,h⟩
          rw [hU] at hM
          exact hT r ((CompactTree.mem_windowForks J r T).mp hM).2 hr
      change B r = hardClockGate q r
      simp [he,hBq,hardClockGate]
    · have he : r≠q := fun h => hr (h.symm ▸ hq)
      exact (hB0 r hr).trans (ite_eq_right he).symm
  unfold clockGateProduct
  congr 1
  apply List.map_congr_left
  intro g _
  unfold clockGateFactor
  rw [hLev g.1 g.2.1]

variable {K : Type*} {l : Filter K}

def TreeTests.withClockGates (F : TreeTests l X) (B : ClockLevel → ℝ) (hB : Continuous B)
    (hRange : ∀ r, B r ∈ Icc (0:ℝ) 1) (gs : List (ClockGate X)) : TreeTests l X where
  grid k T := clockGateProduct B gs T * F.grid k T
  limit T := clockGateProduct B gs T * F.limit T
  measurable k T := (measurable_clockGateProduct hB.measurable gs T).mul (F.measurable k T)
  bounded m := by
    obtain ⟨C,hC,hBound⟩ := F.bounded m
    refine ⟨C,hC,fun k T hT => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one hRange gs T)).trans
      (hBound k T hT)
  converge T p q h := ((continuous_clockGateProduct hB gs T).continuousAt.tendsto.comp
    ((clockTendsto_iff T _ _).mp h)).mul (F.converge T h)

theorem exists_small_clockGate_window {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    {q : ClockLevel} (hq₀ : 0 < q) (hq₁ : q < 1) (hνq : ν {q}=0) (T : CompactTree X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ClockLevel, q ∈ Ioo a b ∧ (1:ClockLevel) ∉ Ioo a b ∧
      (∀ p ∈ T.forkNodes, p ∈ Ioo a b → p=q) ∧ ν.real (Ioo a b) < ε := by
  have hνp : ν {q} < ENNReal.ofReal ε := by rwa [hνq,ENNReal.ofReal_pos]
  obtain ⟨O,hO,hOpen,hMass⟩ := ({q} : Set ClockLevel).exists_isOpen_lt_of_lt (ENNReal.ofReal ε) hνp
  let S := O ∩ Iio (1:ClockLevel) ∩ ((↑(T.forkNodes.erase q) : Set ClockLevel)ᶜ)
  have hSo : IsOpen S := (hOpen.inter isOpen_Iio).inter (T.forkNodes.erase q).finite_toSet.isClosed.isOpen_compl
  have hSq : q∈S := ⟨⟨hO (mem_singleton _),hq₁⟩,by simp⟩
  obtain ⟨a,b,hab,hS⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,hq₀⟩ ⟨1,hq₁⟩).mp (hSo.mem_nhds hSq)
  refine ⟨a,b,hab,fun h => (lt_irrefl (1:ClockLevel)) (hS h).1.2,?_,?_⟩
  · intro p hp hp'
    by_contra hpq
    exact (hS hp').2 (Finset.mem_erase.mpr ⟨hpq,hp⟩)
  · have hsmall := (measure_mono (fun p hp => (hS hp).1.1)).trans_lt hMass
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsmall
    simpa only [Measure.real,ENNReal.toReal_ofReal hε.le] using h

end
end SKSharp.Heat
