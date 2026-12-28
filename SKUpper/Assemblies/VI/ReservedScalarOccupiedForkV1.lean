module
public import SKUpper.Assemblies.VI.ReservedScalarCutTransitionV1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Classical

namespace SKUpper.Route

inductive ScalarOccupiedForkTree
  | terminal (occurrences : ℕ)
  | fork (depth : ℕ) (left right : ScalarOccupiedForkTree)

namespace ScalarOccupiedForkTree

def depths : ScalarOccupiedForkTree → List ℕ
  | .terminal _ => []
  | .fork d U V => d :: U.depths ++ V.depths

def occurrences : ScalarOccupiedForkTree → ℕ
  | .terminal n => n
  | .fork _ U V => U.occurrences + V.occurrences

def terminalBlocks : ScalarOccupiedForkTree → ℕ
  | .terminal n => if n = 0 then 0 else 1
  | .fork _ U V => U.terminalBlocks + V.terminalBlocks

theorem terminalBlocks_le_occurrences (T : ScalarOccupiedForkTree) :
    T.terminalBlocks ≤ T.occurrences := by
  induction T with
  | terminal n => cases n <;> simp [terminalBlocks, occurrences]
  | fork d U V hu hv => exact Nat.add_le_add hu hv

def eval (D : Trial) (g : Couplings 1) (Q : ℕ → Level) :
    ScalarOccupiedForkTree → Level → ℝ → ℝ
  | .terminal n, a =>
      scalarCutTransition D g a 1 (if n % 2 = 0 then fun _ => 1 else Real.tanh)
  | .fork d U V, a =>
      scalarCutTransition D g a (Q d) (fun x => U.eval D g Q (Q d) x * V.eval D g Q (Q d) x)

def ValidAt (Q : ℕ → Level) : ScalarOccupiedForkTree → Level → Prop
  | .terminal _, _ => True
  | .fork d U V, a => a ≤ Q d ∧ U.ValidAt Q (Q d) ∧ V.ValidAt Q (Q d)

theorem measurable_eval (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (Q : ℕ → Level) (T : ScalarOccupiedForkTree) (a : Level) :
    Measurable (T.eval D g Q a) := by
  induction T generalizing a with
  | terminal n =>
    apply measurable_scalarCutTransition D hR g a 1
    split_ifs
    · exact measurable_const
    · exact Paper.lipschitzWith_tanh.continuous.measurable
  | fork d U V hU hV =>
    exact measurable_scalarCutTransition D hR g a _ _ ((hU _).mul (hV _))

theorem abs_eval_le_one (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (Q : ℕ → Level) (T : ScalarOccupiedForkTree) (a : Level)
    (h : T.ValidAt Q a) (x : ℝ) : |T.eval D g Q a x| ≤ 1 := by
  induction T generalizing a x with
  | terminal n =>
    apply scalarCutTransition_abs_le_one D hR g a 1 a.property.2
    intro y
    split_ifs
    · norm_num
    · exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh y,Real.tanh_lt_one y⟩).le
  | fork d U V hU hV =>
    obtain ⟨ha,hu,hv⟩ := h
    apply scalarCutTransition_abs_le_one D hR g a (Q d) ha
    intro y
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hU _ hu y) (abs_nonneg _)).trans (by simpa using hV _ hv y)

theorem validAt_of_le {Q : ℕ → Level} {T : ScalarOccupiedForkTree} {a b : Level}
    (hab : a ≤ b) (h : T.ValidAt Q b) : T.ValidAt Q a := by
  cases T with
  | terminal _ => trivial
  | fork _ _ _ => exact ⟨hab.trans h.1,h.2⟩

theorem eval_prefix (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (Q : ℕ → Level) (T : ScalarOccupiedForkTree) {a b : Level}
    (hab : a ≤ b) (h : T.ValidAt Q b) (x : ℝ) :
    scalarCutTransition D g a b (T.eval D g Q b) x = T.eval D g Q a x := by
  cases T with
  | terminal n =>
    apply scalarCutTransition_comp D hR g a b 1 hab b.property.2
    · split_ifs
      · exact measurable_const
      · exact Paper.lipschitzWith_tanh.continuous.measurable
    · intro y
      split_ifs
      · norm_num
      · exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh y,Real.tanh_lt_one y⟩).le
  | fork d U V =>
    obtain ⟨hbd,hu,hv⟩ := h
    apply scalarCutTransition_comp D hR g a b (Q d) hab hbd
    · exact (measurable_eval D hR g Q U _).mul (measurable_eval D hR g Q V _)
    · intro y
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_eval_le_one D hR g Q U _ hu y) (abs_nonneg _)).trans
        (by simpa using abs_eval_le_one D hR g Q V _ hv y)

end ScalarOccupiedForkTree

def scalarOccupiedForkTree {d : ℕ} (T : FiniteTerminalGenealogy d) :
    List (SpinAddress T) → ScalarOccupiedForkTree :=
  match T with
  | .leaf => fun L => .terminal L.length
  | .advance U => scalarOccupiedForkTree U
  | @FiniteTerminalGenealogy.fork j U V => fun L =>
      let A := reservedScalarLeftLeavesV5 L
      let B := reservedScalarRightLeavesV5 L
      if A = [] then scalarOccupiedForkTree V B
      else if B = [] then scalarOccupiedForkTree U A
      else .fork j (scalarOccupiedForkTree U A) (scalarOccupiedForkTree V B)
termination_by structural T

theorem scalarOccupiedForkTree_occurrences {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) : (scalarOccupiedForkTree T L).occurrences = L.length := by
  induction T with
  | leaf => rfl
  | advance U hU => exact hU L
  | fork U V hU hV =>
    simp only [scalarOccupiedForkTree]
    have h := reservedScalarLeaves_lengthV5 L
    split_ifs with hleft hright
    · rw [hV]
      simpa [hleft] using h
    · rw [hU]
      simpa [hright] using h
    · exact (congrArg₂ Nat.add (hU _) (hV _)).trans h

private theorem mem_scalarLeftLeaves {A B : Type} {L : List (A ⊕ B)} {a : A}
    (h : a ∈ reservedScalarLeftLeavesV5 L) : Sum.inl a ∈ L := by
  obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp h
  cases b with
  | inl b => cases he; exact hb
  | inr _ => cases he

private theorem mem_scalarRightLeaves {A B : Type} {L : List (A ⊕ B)} {b : B}
    (h : b ∈ reservedScalarRightLeavesV5 L) : Sum.inr b ∈ L := by
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp h
  cases a with
  | inl _ => cases he
  | inr a => cases he; exact ha

theorem scalarOccupiedForkTree_depth_is_common {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (j : ℕ) (hj : j ∈ (scalarOccupiedForkTree T L).depths) :
    ∃ a ∈ L, ∃ b ∈ L, j = observationCommonLevel T a b := by
  induction T with
  | leaf => exact (List.not_mem_nil hj).elim
  | advance U hU => exact hU L hj
  | @fork k U V hU hV =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    have goLeft (h : j ∈ (scalarOccupiedForkTree U A).depths) : ∃ a ∈ L, ∃ b ∈ L, j = observationCommonLevel (.fork U V) a b := by
      obtain ⟨a,ha,b,hb,he⟩ := hU A h
      exact ⟨Sum.inl a,mem_scalarLeftLeaves ha,Sum.inl b,mem_scalarLeftLeaves hb,he⟩
    have goRight (h : j ∈ (scalarOccupiedForkTree V B).depths) : ∃ a ∈ L, ∃ b ∈ L, j = observationCommonLevel (.fork U V) a b := by
      obtain ⟨a,ha,b,hb,he⟩ := hV B h
      exact ⟨Sum.inr a,mem_scalarRightLeaves ha,Sum.inr b,mem_scalarRightLeaves hb,he⟩
    simp only [scalarOccupiedForkTree] at hj
    split_ifs at hj with hleft hright
    · exact goRight hj
    · exact goLeft hj
    · change j ∈ k :: (scalarOccupiedForkTree U A).depths ++
          (scalarOccupiedForkTree V B).depths at hj
      rcases List.mem_cons.mp hj with h | h
      · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A hleft
        obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B hright
        exact ⟨Sum.inl a,mem_scalarLeftLeaves ha,Sum.inr b,mem_scalarRightLeaves hb,h⟩
      · exact (List.mem_append.mp h).elim goLeft goRight

theorem scalarOccupiedForkTree_validAt (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    (scalarOccupiedForkTree T L).ValidAt Q (Q d) := by
  induction T with
  | leaf => trivial
  | @advance d U hU => exact ScalarOccupiedForkTree.validAt_of_le (hQ (Nat.le_succ d)) (hU L)
  | @fork d U V hU hV =>
    simp only [scalarOccupiedForkTree]
    split_ifs
    · exact hV _
    · exact hU _
    · exact ⟨le_rfl,hU _,hV _⟩

theorem reservedScalarTreeValue_nil
    (rows : RowKernelStatement) (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (g : Couplings 1) (Q : ℕ → Level)
    (top : Q 0 = 1) (mono : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q T [] x = 1 := by
  let _ := ((rows 1 (responseScalarRow D) (responseScalarRow_admissibleV5 D clock mass)).2.2.2.1
    d Q T).2 top mono g (fun _ => x)
  simp [reservedScalarTreeValueV5, reservedScalarSpinProductV5]

theorem reservedScalarTreeValue_eq_occupiedForkTree
    (rows : RowKernelStatement) (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (g : Couplings 1) (Q : ℕ → Level)
    (top : Q 0 = 1) (mono : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q T L x = (scalarOccupiedForkTree T L).eval D g Q (Q d) x := by
  have hR := responseScalarRow_admissibleV5 D clock mass
  induction T generalizing x with
  | leaf =>
    rw [reservedScalarTreeValue_leafV5 rows D clock mass]
    change _ = scalarCutTransition D g (Q 0) 1 (if L.length % 2 = 0 then fun _ => 1 else Real.tanh) x
    rw [top, scalarCutTransition_self D g 1]
    · split_ifs <;> rfl
    · split_ifs
      · exact measurable_const
      · exact Paper.lipschitzWith_tanh.continuous.measurable
  | @advance d U hU =>
    rw [reservedScalarTreeValue_advance_edgeV5 rows D clock mass g Q top mono]
    change scalarCutTransition D g (Q (d+1)) (Q d) (reservedScalarTreeValueV5 D g Q U L) x = _
    rw [show reservedScalarTreeValueV5 D g Q U L = (scalarOccupiedForkTree U L).eval D g Q (Q d)
      from funext (hU L)]
    exact (scalarOccupiedForkTree U L).eval_prefix D hR g Q (mono (Nat.le_succ d))
      (scalarOccupiedForkTree_validAt Q mono U L) x
  | @fork d U V hU hV =>
    rw [reservedScalarTreeValue_forkV5 rows D clock mass g Q top mono]
    simp only [scalarOccupiedForkTree]
    split_ifs with hleft hright
    · rw [hleft, reservedScalarTreeValue_nil rows D clock mass g Q top mono, one_mul]
      exact hV _ _
    · rw [hright, reservedScalarTreeValue_nil rows D clock mass g Q top mono, mul_one]
      exact hU _ _
    · rw [hU, hV]
      exact (scalarCutTransition_self D g (Q d) _
        ((ScalarOccupiedForkTree.measurable_eval D hR g Q _ _).mul
          (ScalarOccupiedForkTree.measurable_eval D hR g Q _ _)) x).symm

end SKUpper.Route
