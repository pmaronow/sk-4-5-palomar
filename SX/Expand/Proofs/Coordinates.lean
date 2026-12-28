module
public import SX.Expand.Statements.Chart

namespace SKSharp.Expand.Proofs

open scoped Classical
open SKUpper

private def ecIx {j : ℕ} (o : Option (Fin j)) : ℕ := o.elim j Fin.val

private theorem ecIx_le {j : ℕ} (o : Option (Fin j)) : ecIx o ≤ j := by
  cases o with
  | none => exact le_refl j
  | some i => exact i.isLt.le

private theorem ecIx_inj {j : ℕ} {o o' : Option (Fin j)} (h : ecIx o = ecIx o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some i =>
      have hi := i.isLt
      change j = (i : ℕ) at h
      omega
  | some i =>
    cases o' with
    | none =>
      have hi := i.isLt
      change (i : ℕ) = j at h
      omega
    | some i' =>
      change (i : ℕ) = (i' : ℕ) at h
      exact congrArg some (Fin.ext h)

private noncomputable def ecVal {j : ℕ} (o : Option (Fin j)) : ℝ :=
  (((ecIx o : ℕ) : ℝ) + 1) / ((j : ℝ) + 2)

private theorem ecVal_mem {j : ℕ} (o : Option (Fin j)) : ecVal o ∈ Set.Icc (0:ℝ) 1 := by
  have hle : ((ecIx o : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast ecIx_le o
  have hpos : (0:ℝ) < (j : ℝ) + 2 := by positivity
  rw [Set.mem_Icc]
  constructor
  · unfold ecVal
    positivity
  · unfold ecVal
    rw [div_le_one hpos]
    linarith

private noncomputable def ecPt {j : ℕ} (o : Option (Fin j)) : Level := ⟨ecVal o, ecVal_mem o⟩

private theorem ecPt_val {j : ℕ} (o : Option (Fin j)) : ((ecPt o : Level) : ℝ) = ecVal o := rfl

private theorem ecPt_inj {j : ℕ} {o o' : Option (Fin j)} (h : ecPt o = ecPt o') : o = o' := by
  apply ecIx_inj
  have hv : ecVal o = ecVal o' := congrArg (fun q : Level => (q : ℝ)) h
  unfold ecVal at hv
  have hpos : ((j : ℝ) + 2) ≠ 0 := by positivity
  rw [div_left_inj' hpos] at hv
  have h2 := add_right_cancel hv
  exact_mod_cast h2

private theorem ecPt_pos {j : ℕ} (o : Option (Fin j)) : (0:ℝ) < ((ecPt o : Level) : ℝ) := by
  rw [ecPt_val]
  unfold ecVal
  positivity

private theorem ecPt_lt_one {j : ℕ} (o : Option (Fin j)) : ((ecPt o : Level) : ℝ) < 1 := by
  rw [ecPt_val]
  unfold ecVal
  have hle : ((ecIx o : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast ecIx_le o
  have hpos : (0:ℝ) < (j : ℝ) + 2 := by positivity
  rw [div_lt_one hpos]
  linarith

private theorem ecPt_ne_zero {j : ℕ} (o : Option (Fin j)) : ecPt o ≠ 0 := by
  intro h
  have h1 := ecPt_pos o
  rw [h] at h1
  exact lt_irrefl (0:ℝ) h1

private theorem ecPt_ne_one {j : ℕ} (o : Option (Fin j)) : ecPt o ≠ 1 := by
  intro h
  have h1 := ecPt_lt_one o
  rw [h] at h1
  exact lt_irrefl (1:ℝ) h1

private noncomputable def ecCoord {j : ℕ} (x : JointTimes j) : Option (Fin j) → Level
  | some i => x.1 i
  | none => x.2

private noncomputable def ecSigma {j : ℕ} (x : JointTimes j) (r : Level) : Level :=
  if h : ∃ o : Option (Fin j), ecPt o = r then ecCoord x (Classical.choose h) else r

private theorem ecSigma_pt {j : ℕ} (x : JointTimes j) (o : Option (Fin j)) :
    ecSigma x (ecPt o) = ecCoord x o := by
  have h : ∃ o' : Option (Fin j), ecPt o' = ecPt o := ⟨o, rfl⟩
  have hc : Classical.choose h = o := ecPt_inj (Classical.choose_spec h)
  simp only [ecSigma, h, ↓reduceDIte]
  rw [hc]

private theorem ecSigma_fix {j : ℕ} (x : JointTimes j) (r : Level)
    (hr : ∀ o : Option (Fin j), ecPt o ≠ r) : ecSigma x r = r := by
  have h : ¬ ∃ o : Option (Fin j), ecPt o = r := by
    rintro ⟨o, ho⟩
    exact hr o ho
  simp only [ecSigma, h, ↓reduceDIte]

private theorem ecCoord_continuous {j : ℕ} (o : Option (Fin j)) :
    Continuous (fun x : JointTimes j => ecCoord x o) := by
  cases o with
  | none => exact continuous_snd
  | some i => exact (continuous_apply i).comp continuous_fst

private theorem ecSigma_continuous (j : ℕ) (r : Level) :
    Continuous (fun x : JointTimes j => ecSigma x r) := by
  by_cases h : ∃ o : Option (Fin j), ecPt o = r
  · have hfun : (fun x : JointTimes j => ecSigma x r) =
        fun x => ecCoord x (Classical.choose h) := by
      funext x
      simp only [ecSigma, h, ↓reduceDIte]
    rw [hfun]
    exact ecCoord_continuous _
  · have hfun : (fun x : JointTimes j => ecSigma x r) = fun _ => r := by
      funext x
      simp only [ecSigma, h, ↓reduceDIte]
    rw [hfun]
    exact continuous_const

public theorem Coordinates : SKSharp.ExpCoordinatesStatement := by
  unfold SKSharp.ExpCoordinatesStatement
  intro j
  refine ⟨(fun i => ecPt (some i), ecPt (j := j) none), fun x r => ecSigma x r, ?_, ?_⟩
  · intro r
    exact ecSigma_continuous j r
  · intro x
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ecSigma_fix x 0 (fun o => ecPt_ne_zero o)
    · exact ecSigma_fix x 1 (fun o => ecPt_ne_one o)
    · exact ecSigma_pt x none
    · intro i
      exact ecSigma_pt x (some i)

end SKSharp.Expand.Proofs
