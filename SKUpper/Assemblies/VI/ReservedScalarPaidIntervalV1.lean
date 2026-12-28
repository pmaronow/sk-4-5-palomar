module
public import SKUpper.Assemblies.VI.ReservedScalarPaidForkBlockV1
public import SKUpper.Assemblies.VI.ReservedPaidDepthGeometryV1

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon

namespace SKUpper.Route.ScalarOccupiedForkTree

def OrderedDepths : ScalarOccupiedForkTree → Prop
  | .terminal _ => True
  | .fork d U V =>
      (∀ j ∈ U.depths ++ V.depths, j ≤ d) ∧ U.OrderedDepths ∧ V.OrderedDepths

theorem simultaneousFactors_below (T : ScalarOccupiedForkTree) (lo : ℕ) (ord : T.OrderedDepths)
    {U : ScalarOccupiedForkTree} (hU : U ∈ T.simultaneousFactors (fun d => decide (lo ≤ d))) :
    ∀ j ∈ U.depths, j ∈ T.depths ∧ j < lo := by
  induction T with
  | terminal n =>
    cases n with
    | zero => exact (List.not_mem_nil hU).elim
    | succ n => obtain rfl := List.mem_singleton.mp hU; exact fun _ h => (List.not_mem_nil h).elim
  | fork d A B hA hB =>
    by_cases hd : lo ≤ d
    · simp only [simultaneousFactors,hd,decide_true,ite_true,List.mem_append] at hU
      rcases hU with hU | hU
      · intro j hj
        obtain ⟨hin,hlo⟩ := hA ord.2.1 hU j hj
        exact ⟨List.mem_cons.mpr (Or.inr (List.mem_append_left _ hin)),hlo⟩
      · intro j hj
        obtain ⟨hin,hlo⟩ := hB ord.2.2 hU j hj
        exact ⟨List.mem_cons.mpr (Or.inr (List.mem_append_right _ hin)),hlo⟩
    · simp only [simultaneousFactors,hd,decide_false,Bool.false_eq_true,ite_false,List.mem_singleton] at hU
      subst U
      intro j hj
      refine ⟨hj,?_⟩
      rcases List.mem_cons.mp hj with rfl | h
      · exact Nat.lt_of_not_ge hd
      · exact (ord.1 j h).trans_lt (Nat.lt_of_not_ge hd)

theorem validAt_simultaneousFactors (Q : ℕ → Level) (paid : ℕ → Bool)
    (T : ScalarOccupiedForkTree) (q : Level)
    (times : ∀ d ∈ T.depths, paid d = true → Q d = q) (valid : T.ValidAt Q q)
    {U : ScalarOccupiedForkTree} (hU : U ∈ T.simultaneousFactors paid) :
    U.ValidAt Q q := by
  induction T with
  | terminal n =>
    cases n with
    | zero => exact (List.not_mem_nil hU).elim
    | succ n => obtain rfl := List.mem_singleton.mp hU; trivial
  | fork d A B hA hB =>
    by_cases hd : paid d = true
    · have he := times d (List.mem_cons.mpr (Or.inl rfl)) hd
      simp only [simultaneousFactors,hd,ite_true,List.mem_append] at hU
      rcases hU with hU | hU
      · exact hA (fun j hj => times j (List.mem_cons.mpr (Or.inr (List.mem_append_left _ hj))))
          (he ▸ valid.2.1) hU
      · exact hB (fun j hj => times j (List.mem_cons.mpr (Or.inr (List.mem_append_right _ hj))))
          (he ▸ valid.2.2) hU
    · simp only [simultaneousFactors,hd,Bool.false_eq_true,ite_false,List.mem_singleton] at hU
      exact hU ▸ valid

private theorem validAt_of_le_retainedDepths {Q : ℕ → Level} {T : ScalarOccupiedForkTree} {q b : Level}
    (valid : T.ValidAt Q q) (h : ∀ j ∈ T.depths, b ≤ Q j) : T.ValidAt Q b := by
  cases T with
  | terminal _ => trivial
  | fork d _ _ => exact ⟨h d (List.mem_cons.mpr (Or.inl rfl)),valid.2⟩

def fixedUpperCut (ref : ℕ → Level) (lo : ℕ) (T : ScalarOccupiedForkTree) : Level :=
  (T.depths.filter (fun d => decide (d < lo))).foldr (fun d b => min (ref d) b) 1

private theorem cut_le_mem (ref : ℕ → Level) (L : List ℕ) (d : ℕ) (hd : d ∈ L) :
    L.foldr (fun j b => min (ref j) b) (1 : Level) ≤ ref d := by
  induction L with
  | nil => exact (List.not_mem_nil hd).elim
  | cons j L ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private theorem le_cut (ref : ℕ → Level) (L : List ℕ) (q : Level)
    (h : ∀ j ∈ L, q ≤ ref j) : q ≤ L.foldr (fun j b => min (ref j) b) 1 := by
  induction L with
  | nil => exact q.property.2
  | cons j L ih =>
    exact le_min (h j List.mem_cons_self) (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem eval_paidInterval_between
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (Q ref : ℕ → Level)
    (T : ScalarOccupiedForkTree) (ord : T.OrderedDepths) (a q : Level) (lo hi : ℕ)
    (ha : a ≤ q) (mono : Antitone Q) (loTime : Q lo = q)
    (below : ∀ d ∈ T.depths, d < lo → Q d = ref d)
    (allBeforeEnd : ∀ d ∈ T.depths, d ≤ hi)
    (paid : ∀ d, lo ≤ d → d ≤ hi → Q d = q)
    (valid : T.ValidAt Q q) (x : ℝ) :
    let b := T.fixedUpperCut ref lo
    let front := T.simultaneousFactors (fun d => decide (lo ≤ d))
    T.eval D g Q a x = scalarCutTransition D g a q (fun y =>
      (front.map (fun U => scalarCutTransition D g q b (U.eval D g ref b) y)).prod) x := by
  intro b front
  have times (d : ℕ) (hd : d ∈ T.depths) (hpd : decide (lo ≤ d) = true) : Q d = q :=
    paid d (of_decide_eq_true hpd) (allBeforeEnd d hd)
  have hb : q ≤ b := le_cut ref _ q (fun d hd => by
    obtain ⟨hmem,hlo⟩ := List.mem_filter.mp hd
    have hlt : d < lo := of_decide_eq_true hlo
    rw [← below d hmem hlt,← loTime]
    exact mono hlt.le)
  refine T.eval_paidForkBlock_between D hR g Q ref _ a q b ha hb times valid ?_ x
  intro U hU
  have localDepth := T.simultaneousFactors_below lo ord hU
  have hUq := validAt_simultaneousFactors Q _ T q times valid hU
  refine ⟨validAt_of_le_retainedDepths hUq ?_,fun j hj => below j (localDepth j hj).1 (localDepth j hj).2⟩
  intro j hj
  obtain ⟨hmem,hlt⟩ := localDepth j hj
  rw [below j hmem hlt]
  exact cut_le_mem ref _ j (List.mem_filter.mpr ⟨hmem,decide_eq_true hlt⟩)

end SKUpper.Route.ScalarOccupiedForkTree

namespace SKUpper.Route

private theorem scalarOccupiedForkTree_depth_bounds {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) :
    (scalarOccupiedForkTree T L).OrderedDepths ∧ ∀ j ∈ (scalarOccupiedForkTree T L).depths, j ≤ d := by
  induction T with
  | leaf => exact ⟨trivial,fun _ h => (List.not_mem_nil h).elim⟩
  | advance U hU =>
    exact ⟨(hU L).1,fun j hj => (hU L).2 j hj |>.trans (Nat.le_succ _)⟩
  | @fork d U V hU hV =>
    simp only [scalarOccupiedForkTree]
    split_ifs
    · exact hV _
    · exact hU _
    · have a := hU (reservedScalarLeftLeavesV5 L)
      have b := hV (reservedScalarRightLeavesV5 L)
      have all (j : ℕ) (hj : j ∈ (scalarOccupiedForkTree U (reservedScalarLeftLeavesV5 L)).depths ++
          (scalarOccupiedForkTree V (reservedScalarRightLeavesV5 L)).depths) : j ≤ d :=
        (List.mem_append.mp hj).elim (a.2 j) (b.2 j)
      refine ⟨⟨all,a.1,b.1⟩,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | h
      · exact le_rfl
      · exact all j h

theorem scalarOccupiedForkTree_orderedDepths {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) : (scalarOccupiedForkTree T L).OrderedDepths :=
  (scalarOccupiedForkTree_depth_bounds T L).1

theorem scalarOccupiedForkTree_depth_le {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) {j : ℕ} (hj : j ∈ (scalarOccupiedForkTree T L).depths) : j ≤ d :=
  (scalarOccupiedForkTree_depth_bounds T L).2 j hj

end SKUpper.Route
