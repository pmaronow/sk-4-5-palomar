module
public import ShortMixedProjectedScalar
public import ShortMixedGates

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat
variable {X Y : Type}

mutual
  theorem scalarTreeValue_rename (β : ℝ) (μ : Paper.ParisiMeasure) (e : X → Y) (a : ClockLevel)
      (T : CompactTree X) : scalarTreeValue β μ a (T.rename e)=scalarTreeValue β μ a T := by
    cases T with
    | leaf A => simp [CompactTree.rename,scalarTreeValue]
    | fork q cs => simp only [CompactTree.rename,scalarTreeValue,scalarForestValue_rename β μ e]
  theorem scalarForestValue_rename (β : ℝ) (μ : Paper.ParisiMeasure) (e : X → Y) (a : ClockLevel)
      (P : CompactForest X) : scalarForestValue β μ a (P.rename e)=scalarForestValue β μ a P := by
    cases P with
    | nil => rfl
    | cons T P => simp only [CompactForest.rename,scalarForestValue,scalarTreeValue_rename β μ e,scalarForestValue_rename β μ e]
end

mutual
  theorem selectTreeMarks_rename (e : X → Y) (K : Y → Bool) (T : CompactTree X) :
      selectTreeMarks K (T.rename e)=(selectTreeMarks (K∘e) T).rename e := by
    cases T with
    | leaf A => simp only [CompactTree.rename,selectTreeMarks,Multiset.filter_map]; rfl
    | fork p P => simp only [CompactTree.rename,selectTreeMarks,selectForestMarks_rename e K]
  theorem selectForestMarks_rename (e : X → Y) (K : Y → Bool) (P : CompactForest X) :
      selectForestMarks K (P.rename e)=(selectForestMarks (K∘e) P).rename e := by
    cases P with
    | nil => rfl
    | cons T P => simp only [CompactForest.rename,selectForestMarks,selectTreeMarks_rename e K,selectForestMarks_rename e K]
end

theorem scalarSelected_rename (β : ℝ) (μ : Paper.ParisiMeasure) (e : X → Y) (K : Y → Bool) (T : CompactTree X) :
    scalarSelected β μ K (T.rename e)=scalarSelected β μ (K∘e) T := by
  rw [scalarSelected,maskedScalarTree,selectTreeMarks_rename,scalarTreeValue_rename]
  rfl

theorem scalarThreeConnected_rename (β : ℝ) (μ : Paper.ParisiMeasure) (e : X → Y) (A B C : Y → Bool)
    (T : CompactTree X) : scalarThreeConnected β μ A B C (T.rename e)=scalarThreeConnected β μ (A∘e) (B∘e) (C∘e) T := by
  simp only [scalarThreeConnected,scalarSelected_rename]
  rfl

theorem keepPair_rename (e : X → Y) (he : Function.Injective e) (a b : X) :
    keepPair (e a) (e b)∘e=keepPair a b := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,keepPair_iff,Finset.mem_insert,Finset.mem_singleton,he.eq_iff]

end
end SKSharp.Scalar

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames CompactRow Cavity SKSharp.Scalar
variable {O P : Type}

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

def renameObserved (e : O → P) : Name O → Name P := Sum.map e id

theorem renameObserved_injective {e : O→P} (he : Function.Injective e) : Function.Injective (renameObserved e) := by
  intro x y h
  cases x <;> cases y <;> simp_all [renameObserved,he.eq_iff]

@[simp] theorem renameObserved_inl (e : O→P) (o : O) : renameObserved e (.inl o)=.inl (e o) := rfl

@[simp] theorem renameObserved_mark (e : O→P) (i : ℕ) (u : Bool) : renameObserved e (mark i u)=mark i u := rfl

theorem projectedScalarFactor_rename (D : Trial) (e : O→P) (he : Function.Injective e) (a b : O)
    (i j : ℕ) (T : CompactTree (Name O)) :
    projectedScalarFactor D (e a) (e b) i j (T.rename (renameObserved e))=projectedScalarFactor D a b i j T := by
  let f := renameObserved e
  have hf := renameObserved_injective he
  unfold projectedScalarFactor
  rw [CompactTree.restore_rename,scalarThreeConnected_rename]
  have hAB := keepPair_rename (renameObserved e) hf (Sum.inl a) (Sum.inl b)
  have hI := keepPair_rename (renameObserved e) hf (mark i false) (mark i true)
  have hJ := keepPair_rename (renameObserved e) hf (mark j false) (mark j true)
  simp only [renameObserved_inl,renameObserved_mark] at hAB hI hJ
  rw [hAB,hI,hJ]

theorem markedFluctuation_rename (D : Trial) (e : O→P) (he : Function.Injective e) (i : ℕ)
    (T : CompactTree (Name O)) (z : Name P → Configuration D.N) :
    markedFluctuation D i (T.rename (renameObserved e)) z=markedFluctuation D i T (z∘renameObserved e) := by
  let f := renameObserved e
  have hf := renameObserved_injective he
  have hs : (T.rename f).shareLeaf (mark i false) (mark i true) ↔ T.shareLeaf (mark i false) (mark i true) :=
    by simpa only [f,renameObserved_mark] using T.shareLeaf_rename f hf (mark i false) (mark i true)
  have hl : (T.rename f).sharedLevel (mark i false) (mark i true)=T.sharedLevel (mark i false) (mark i true) :=
    by simpa only [f,renameObserved_mark] using T.sharedLevel_rename f hf (mark i false) (mark i true)
  change (if (T.rename f).shareLeaf _ _ then _ else _) = _
  simp only [markedFluctuation,hs,hl,atPair,Function.comp_apply,f,renameObserved_mark]

theorem productMoment_rename (D : Trial) (ht : 0<D.ρ) (e : O→P) (he : Function.Injective e)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O)) (hT : T.labels.Nodup) :
    productMoment D ht (fun w : P → Configuration D.N => G (w∘e)) A (T.rename (renameObserved e))=
      productMoment D ht G A T := by
  let f := renameObserved e
  have hf := renameObserved_injective he
  unfold productMoment
  rw [show (fun z : Name P → Configuration D.N => G (old z∘e)*∏ i∈A,markedFluctuation D i (T.rename f) z)=
      (fun z : Name P → Configuration D.N => G (old (z∘f))*∏ i∈A,markedFluctuation D i T (z∘f)) from by
        funext z
        rw [show old z∘e=old (z∘f) from rfl]
        simp only [f,markedFluctuation_rename D e he]]
  exact T.namedEval_rename_on_range (Thermal.trialCompleted D ht) D.profile.val D.s f hf hT
    (fun z => G (old z)*∏ i∈A,markedFluctuation D i T z)

theorem splitGate_rename (e : O→P) (he : Function.Injective e) (q : ClockLevel) (i : ℕ) (retained : Bool)
    (T : CompactTree (Name O)) :
    clockGateFactor (hardClockGate q) (pairClockGate i retained) (T.rename (renameObserved e))=
      clockGateFactor (hardClockGate q) (pairClockGate i retained) T := by
  let f := renameObserved e
  have hf := renameObserved_injective he
  have hs := T.shareLeaf_rename f hf (mark i false) (mark i true)
  have hl := T.sharedLevel_rename f hf (mark i false) (mark i true)
  simp only [f,renameObserved_mark] at hs hl
  simp only [clockGateFactor,pairClockGate,hs,hl]

def normalizedMixedRun (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (a b : O) (i j : ℕ) (A : Labels) (T : CompactTree (Name O)) (q : ClockLevel) : ℝ :=
  T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j) (fun U =>
    clockGateProduct (hardClockGate q) [pairClockGate i false,pairClockGate j true] U*
      (projectedScalarFactor D a b i j U*productMoment D ht G A U))

theorem normalizedMixedRun_rename (D : Trial) (ht : 0<D.ρ) (G : (O → Configuration D.N) → ℝ)
    (e : O→P) (he : Function.Injective e) (a b : O) (i j : ℕ) (A : Labels) (T : CompactTree (Name O))
    (hT : T.orderedForks) (hN : ((↑(marks (O:=O) i++marks (O:=O) j):Multiset (Name O))+T.labels).Nodup) (q : ClockLevel) :
    normalizedMixedRun D ht (fun w : P → Configuration D.N => G (w∘e)) (e a) (e b) i j A
      (T.rename (renameObserved e)) q=normalizedMixedRun D ht G a b i j A T q := by
  let f := renameObserved e
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  unfold normalizedMixedRun
  rw [show (marks (O:=P) i++marks (O:=P) j)=(marks (O:=O) i++marks (O:=O) j).map f from rfl,T.run_rename f w 0]
  apply T.run_congr_support w ∅ measure_empty 0 (marks i++marks j) hT
  intro U hu
  have hn : U.labels.Nodup := hu.2.2.1.symm ▸ hN
  simp only [f,clockGateProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    splitGate_rename e he,projectedScalarFactor_rename D e he,productMoment_rename D ht e he G A U hn]

end
end SKSharp.Heat.Sites
