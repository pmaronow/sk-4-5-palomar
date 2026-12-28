module
public import SKUpper.Assemblies.VI.ReservedScalarOccupiedForkV1
public import FourPapersCommon.FiniteObservationLeafGeometry

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem scalarOccupiedForkTree_one_shape {d : ℕ} (T : FiniteTerminalGenealogy d) (a : SpinAddress T) :
    scalarOccupiedForkTree T [a] = .terminal 1 := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5] using ihU a
    | inr a =>
      simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5] using ihV a

theorem scalarOccupiedForkTree_two_equal_shape {d : ℕ} (T : FiniteTerminalGenealogy d) (a : SpinAddress T) :
    scalarOccupiedForkTree T [a,a] = .terminal 2 := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih a
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5] using ihU a
    | inr a =>
      simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5] using ihV a

theorem scalarOccupiedForkTree_two_shape {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (different : a ≠ b) :
    scalarOccupiedForkTree T [a,b] =
      .fork (observationCommonLevel T a b) (.terminal 1) (.terminal 1) := by
  induction T with
  | leaf => exact (different (Subsingleton.elim a b)).elim
  | advance T ih => exact ih a b different
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          observationCommonLevel] using ihU a b (fun e => different (congrArg Sum.inl e))
      | inr b =>
        simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          scalarOccupiedForkTree_one_shape,observationCommonLevel]
    | inr a =>
      cases b with
      | inl b =>
        simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          scalarOccupiedForkTree_one_shape,observationCommonLevel]
      | inr b =>
        simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          observationCommonLevel] using ihV a b (fun e => different (congrArg Sum.inr e))

theorem scalarOccupiedForkTree_repeated_shape {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (different : a ≠ b) :
    let s := observationCommonLevel T a b
    scalarOccupiedForkTree T [a,b,a] = .fork s (.terminal 1) (.terminal 2) ∨
      scalarOccupiedForkTree T [a,b,a] = .fork s (.terminal 2) (.terminal 1) := by
  induction T with
  | leaf => exact (different (Subsingleton.elim a b)).elim
  | advance T ih => exact ih a b different
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          observationCommonLevel] using ihU a b (fun e => different (congrArg Sum.inl e))
      | inr b =>
        right
        simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          scalarOccupiedForkTree_one_shape,scalarOccupiedForkTree_two_equal_shape,observationCommonLevel]
    | inr a =>
      cases b with
      | inl b =>
        left
        simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          scalarOccupiedForkTree_one_shape,scalarOccupiedForkTree_two_equal_shape,observationCommonLevel]
      | inr b =>
        simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          observationCommonLevel] using ihV a b (fun e => different (congrArg Sum.inr e))

private theorem meet_not_before_entry (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) :
    Q d ≤ meetLevel Q a b := by
  apply hQ
  rw [← observationLeaf_commonPathDepth]
  exact finiteCascadeCommonPathDepth_le T _ _

theorem scalarOccupiedForkTree_three_shape (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (a b c : SpinAddress T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ s t : ℕ,
      (scalarOccupiedForkTree T [a,b,c] = .fork s (.terminal 1) (.fork t (.terminal 1) (.terminal 1)) ∨
        scalarOccupiedForkTree T [a,b,c] = .fork s (.fork t (.terminal 1) (.terminal 1)) (.terminal 1)) ∧
      Q s = min (meetLevel Q a b) (min (meetLevel Q a c) (meetLevel Q b c)) ∧
      Q t = max (meetLevel Q a b) (max (meetLevel Q a c) (meetLevel Q b c)) := by
  induction T with
  | leaf => exact (hab (Subsingleton.elim a b)).elim
  | advance T ih => exact ih a b c hab hac hbc
  | @fork d U V ihU ihV =>
    cases a <;> cases b <;> cases c
    · simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
        meetLevel,observationCommonLevel] using ihU _ _ _
        (fun e => hab (congrArg Sum.inl e)) (fun e => hac (congrArg Sum.inl e))
        (fun e => hbc (congrArg Sum.inl e))
    · rename_i a b c
      have h := meet_not_before_entry Q hQ U a b
      have hPair := scalarOccupiedForkTree_two_shape U a b (fun e => hab (congrArg Sum.inl e))
      refine ⟨d,observationCommonLevel U a b,Or.inr ?_,?_,?_⟩
      · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          hPair,scalarOccupiedForkTree_one_shape]
      · change Q d = min (meetLevel Q a b) (min (Q d) (Q d))
        simp [min_eq_right h]
      · change meetLevel Q a b = max (meetLevel Q a b) (max (Q d) (Q d))
        simp [max_eq_left h]
    · rename_i a b c
      have h := meet_not_before_entry Q hQ U a c
      have hPair := scalarOccupiedForkTree_two_shape U a c (fun e => hac (congrArg Sum.inl e))
      refine ⟨d,observationCommonLevel U a c,Or.inr ?_,?_,?_⟩
      · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          hPair,scalarOccupiedForkTree_one_shape]
      · change Q d = min (Q d) (min (meetLevel Q a c) (Q d))
        simp [min_eq_right h]
      · change meetLevel Q a c = max (Q d) (max (meetLevel Q a c) (Q d))
        simp [max_eq_left h,max_eq_right h]
    · rename_i a b c
      have h := meet_not_before_entry Q hQ V b c
      have hPair := scalarOccupiedForkTree_two_shape V b c (fun e => hbc (congrArg Sum.inr e))
      refine ⟨d,observationCommonLevel V b c,Or.inl ?_,?_,?_⟩
      · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          hPair,scalarOccupiedForkTree_one_shape]
      · change Q d = min (Q d) (min (Q d) (meetLevel Q b c))
        simp [min_eq_left h]
      · change meetLevel Q b c = max (Q d) (max (Q d) (meetLevel Q b c))
        simp [max_eq_right h]
    · rename_i a b c
      have h := meet_not_before_entry Q hQ U b c
      have hPair := scalarOccupiedForkTree_two_shape U b c (fun e => hbc (congrArg Sum.inl e))
      refine ⟨d,observationCommonLevel U b c,Or.inr ?_,?_,?_⟩
      · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          hPair,scalarOccupiedForkTree_one_shape]
      · change Q d = min (Q d) (min (Q d) (meetLevel Q b c))
        simp [min_eq_left h]
      · change meetLevel Q b c = max (Q d) (max (Q d) (meetLevel Q b c))
        simp [max_eq_right h]
    · rename_i a b c
      have h := meet_not_before_entry Q hQ V a c
      have hPair := scalarOccupiedForkTree_two_shape V a c (fun e => hac (congrArg Sum.inr e))
      refine ⟨d,observationCommonLevel V a c,Or.inl ?_,?_,?_⟩
      · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          hPair,scalarOccupiedForkTree_one_shape]
      · change Q d = min (Q d) (min (meetLevel Q a c) (Q d))
        simp [min_eq_right h]
      · change meetLevel Q a c = max (Q d) (max (meetLevel Q a c) (Q d))
        simp [max_eq_left h,max_eq_right h]
    · rename_i a b c
      have h := meet_not_before_entry Q hQ V a b
      have hPair := scalarOccupiedForkTree_two_shape V a b (fun e => hab (congrArg Sum.inr e))
      refine ⟨d,observationCommonLevel V a b,Or.inl ?_,?_,?_⟩
      · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
          hPair,scalarOccupiedForkTree_one_shape]
      · change Q d = min (meetLevel Q a b) (min (Q d) (Q d))
        simp [min_eq_right h]
      · change meetLevel Q a b = max (meetLevel Q a b) (max (Q d) (Q d))
        simp [max_eq_left h]
    · simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
        meetLevel,observationCommonLevel] using ihV _ _ _
        (fun e => hab (congrArg Sum.inr e)) (fun e => hac (congrArg Sum.inr e))
        (fun e => hbc (congrArg Sum.inr e))

end SKUpper.Route
