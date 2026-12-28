module
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.Marked.SubdivisionObservedRecords
public import SKUpper.Marked.TwoAppends
public import SKUpper.Definitions.Local.III.Source
public import FourPapersCommon.FiniteCascadeVertexGraftLeafGeometry

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper Subdivision

def nativeGraftEntranceV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (q : ℕ → Level) (v : FiniteCascadeRecordVertex T)
    (z : RawSample m T) : RowEntrance m :=
  rowVertexEntrance R q v ((z.1,0),z.2)

theorem measurable_nativeGraftEntranceV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (q : ℕ → Level) (v : FiniteCascadeRecordVertex T) :
    Measurable (nativeGraftEntranceV4 R q v) :=
  (measurable_rowVertexEntrance R q v).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

def nativeGraftTerminalV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (q : ℕ → Level) (v : FiniteCascadeRecordVertex T) :
    Kernel (RawSample m T) (Configuration m) :=
  (rowTerminalFromV3 R (q v.depth)).comap (nativeGraftEntranceV4 R q v)
    (measurable_nativeGraftEntranceV4 R q v)

theorem nativeGraftTerminalV4_markov {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) (v : FiniteCascadeRecordVertex T) :
    IsMarkovKernel (nativeGraftTerminalV4 R q v) := by
  unfold nativeGraftTerminalV4
  let _ := rowTerminalFromV3_markov R hR (q v.depth)
  infer_instance

theorem sourcePathLaw_spin_eqV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) (g : Couplings m) (x : Fin m → ℝ) :
    (sourcePathLaw R g a x).map Prod.snd = rowTerminalFromV3 R a (g,x) := by
  let q : ℕ → Level := fun j => if j = 0 then 1 else a
  have h0 : q 0 = 1 := by simp [q]
  have hq : Antitone q := by
    intro i j hij
    by_cases hi : i = 0
    · rw [hi,h0]
      exact (q j).property.2
    · have hj : j ≠ 0 := fun e => hi (Nat.eq_zero_of_le_zero (e ▸ hij))
      simp [q, hi, hj]
  let T := FiniteTerminalGenealogy.advance (.leaf)
  let a' : SpinAddress T := ()
  let κ := rowRecordKernel R q (rowScheduleKernel R q) T
  let _ : IsMarkovKernel κ := rowRecordKernel_markov_admissible R hR q hq T
  have his := rowRecordKernel_map_spinAtV3 R hR q h0 hq (rowScheduleKernel R q)
    (rowScheduleKernel_markov_admissible R hR q hq) (rowScheduleKernel_apply_admissible R hR q) T a'
  have hr := congrArg (fun K : Kernel (RowEntrance m) (Configuration m) => K (g,x)) his
  change κ.map (spinAt a') (g,x) = rowTerminalFromV3 R (q 1) (g,x) at hr
  rw [Kernel.map_apply _ (measurable_observationLeafSpin T a'),
    rowRecordKernel_apply_admissible R hR q hq T] at hr
  exact hr

theorem sourceConditionalMean_eq_terminalV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) (g : Couplings m) (x : Fin m → ℝ) (F : Configuration m → ℝ) :
    sourceConditionalMean R g a x F = ∫ σ, F σ ∂rowTerminalFromV3 R a (g,x) := by
  rw [← sourcePathLaw_spin_eqV4 R hR a g x,
    integral_map measurable_snd.aemeasurable (measurable_of_finite F).aestronglyMeasurable]
  rfl

def nativeLinearSpinAppendV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : RecordAppend m T (Configuration m) :=
  ⟨v, finiteCascadeLinearTerminalTree, finiteCascadeLinearRecordSpin,
    measurable_finiteCascadeLinearRecordSpin⟩

theorem nativeLinearSpinAppendV4_kernel {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (v : FiniteCascadeRecordVertex T) :
    (nativeLinearSpinAppendV4 v).kernel R q (rowScheduleKernel R q) =
      nativeGraftTerminalV4 R q v := by
  have hread : (finiteCascadeLinearRecordSpin v.depth : RowRecords m (finiteCascadeLinearTerminalTree v.depth) →
      Configuration m) = spinAt (finiteCascadeLinearLeaf v.depth) :=
    (funext (finiteCascadeLinearLeaf_spin v.depth)).symm
  have he :
      (rowRecordKernel R q (rowScheduleKernel R q) (finiteCascadeLinearTerminalTree v.depth)).map
        (finiteCascadeLinearRecordSpin v.depth) = rowTerminalFromV3 R (q v.depth) := by
    rw [hread]
    exact rowRecordKernel_map_spinAtV3 R hR q h0 hq _ (rowScheduleKernel_markov_admissible R hR q hq)
      (rowScheduleKernel_apply_admissible R hR q) _ _
  ext z : 1
  change ((rowRecordKernel R q (rowScheduleKernel R q) (finiteCascadeLinearTerminalTree v.depth)).map
    (finiteCascadeLinearRecordSpin v.depth)) (nativeGraftEntranceV4 R q v z) =
      rowTerminalFromV3 R (q v.depth) (nativeGraftEntranceV4 R q v z)
  rw [he]

theorem nativeLinearSpinAppendV4_law {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (v : FiniteCascadeRecordVertex T) :
    let B := nativeLinearSpinAppendV4 (m := m) v
    (rawLaw R q B.after).map B.read = rawLaw R q T ⊗ₘ nativeGraftTerminalV4 R q v := by
  have _ : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 _ R hR).1
  dsimp only
  rw [(nativeLinearSpinAppendV4 v).law R q _ (rowScheduleKernel_markov_admissible R hR q hq)
    (rowScheduleKernel_apply_admissible R hR q), nativeLinearSpinAppendV4_kernel R hR q h0 hq v]

private theorem continuationLinear_eq {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) :
    finiteCascadeContinuationGraft finiteCascadeLinearTerminalTree v = finiteCascadeVertexGraft v := by
  induction v with
  | root T => rfl
  | child v ih => exact congrArg FiniteTerminalGenealogy.advance ih
  | left v ih => exact congrArg (fun U => FiniteTerminalGenealogy.fork U _) ih
  | right v ih => exact congrArg (FiniteTerminalGenealogy.fork _) ih

private theorem cast_advanceRecords {m d : ℕ} {U V : FiniteTerminalGenealogy d} (h : U = V)
    (z : RowRecords m (.advance U)) :
    cast (congrArg (fun T => RowRecords m (.advance T)) h) z =
      (z.1,cast (congrArg (fun T => RowRecords m T) h) z.2) := by
  cases h
  rfl

private theorem cast_leftRecords {m d : ℕ} {U V : FiniteTerminalGenealogy d}
    (W : FiniteTerminalGenealogy d) (h : U = V) (z : RowRecords m (.fork U W)) :
    cast (congrArg (fun T => RowRecords m (.fork T W)) h) z =
      (cast (congrArg (fun T => RowRecords m T) h) z.1,z.2) := by
  cases h
  rfl

private theorem cast_rightRecords {m d : ℕ} {U V : FiniteTerminalGenealogy d}
    (W : FiniteTerminalGenealogy d) (h : U = V) (z : RowRecords m (.fork W U)) :
    cast (congrArg (fun T => RowRecords m (.fork W T)) h) z =
      (z.1,cast (congrArg (fun T => RowRecords m T) h) z.2) := by
  cases h
  rfl

private theorem continuationLinear_extract {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (r : RowRecords m (finiteCascadeVertexGraft v)) :
    finiteCascadeContinuationExtract finiteCascadeLinearTerminalTree finiteCascadeLinearRecordSpin v
      (cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq v).symm) r) =
      finiteCascadeGraftRecordExtract v r := by
  induction v with
  | root T => rfl
  | child v ih =>
    have hcast : cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq (.child v)).symm) r =
        (r.1,cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq v).symm) r.2) :=
      cast_advanceRecords (continuationLinear_eq v).symm r
    rw [hcast]
    simp only [finiteCascadeContinuationExtract,finiteCascadeGraftRecordExtract,ih]
  | @left d T U v ih =>
    have hcast : cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq (.left (U := U) v)).symm) r =
        (cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq v).symm) r.1,r.2) :=
      cast_leftRecords U (continuationLinear_eq v).symm r
    rw [hcast]
    simp only [finiteCascadeContinuationExtract,finiteCascadeGraftRecordExtract,ih]
  | @right d T U v ih =>
    have hcast : cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq (.right (T := T) v)).symm) r =
        (r.1,cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq v).symm) r.2) :=
      cast_rightRecords T (continuationLinear_eq v).symm r
    rw [hcast]
    simp only [finiteCascadeContinuationExtract,finiteCascadeGraftRecordExtract,ih]

private theorem rawLaw_map_eq_of_cast {m d : ℕ} {O : Type} [MeasurableSpace O]
    (R : CascadeRow m) (q : ℕ → Level) {T U : FiniteTerminalGenealogy d} (e : T = U)
    (f : RawSample m T → O) (g : RawSample m U → O)
    (h : ∀ z : RawSample m T, g (z.1,cast (congrArg (fun T => RowRecords m T) e) z.2) = f z) :
    (rawLaw R q T).map f = (rawLaw R q U).map g := by
  cases e
  congr 1
  funext z
  exact (h z).symm

theorem nativeLinearSpinGraftV4_law {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (v : FiniteCascadeRecordVertex T) :
    (rawLaw R q (finiteCascadeVertexGraft v)).map
      (fun z => ((z.1,(finiteCascadeGraftRecordExtract v z.2).1),(finiteCascadeGraftRecordExtract v z.2).2)) =
      rawLaw R q T ⊗ₘ nativeGraftTerminalV4 R q v := by
  let A := nativeLinearSpinAppendV4 (m := m) v
  have hA : A.after = finiteCascadeVertexGraft v := continuationLinear_eq v
  rw [rawLaw_map_eq_of_cast R q hA.symm _ A.read]
  · exact nativeLinearSpinAppendV4_law R hR q h0 hq v
  · intro z
    let read := finiteCascadeContinuationExtract finiteCascadeLinearTerminalTree
      (finiteCascadeLinearRecordSpin (E := VectorBrownianSample m) (S := Configuration m)) v
    let r := cast (congrArg (fun T => RowRecords m T) (continuationLinear_eq v).symm) z.2
    change ((z.1,(read r).1),(read r).2) =
      ((z.1,(finiteCascadeGraftRecordExtract v z.2).1),(finiteCascadeGraftRecordExtract v z.2).2)
    exact congrArg (fun out : RowRecords m T × Configuration m => ((z.1,out.1),out.2))
      (continuationLinear_extract v z.2)

def nativeTwinSpinAppendV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : RecordAppend m T (Configuration m × Configuration m) :=
  ⟨v, fun j => .fork (finiteCascadeLinearTerminalTree j) (finiteCascadeLinearTerminalTree j),
    fun j => Prod.map (finiteCascadeLinearRecordSpin j) (finiteCascadeLinearRecordSpin j),
    fun j => (measurable_finiteCascadeLinearRecordSpin j).prodMap (measurable_finiteCascadeLinearRecordSpin j)⟩

theorem nativeTwinSpinAppendV4_law {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (v : FiniteCascadeRecordVertex T) :
    let B := nativeTwinSpinAppendV4 (m := m) v
    let κ := nativeGraftTerminalV4 R q v
    (rawLaw R q B.after).map B.read = rawLaw R q T ⊗ₘ (κ ×ₖ κ) := by
  have _ : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 _ R hR).1
  let A := nativeLinearSpinAppendV4 (m := m) v
  have h := rawLaw_forkGraft_eq_compProd R q (rowScheduleKernel R q)
    (rowScheduleKernel_markov_admissible R hR q hq) (rowScheduleKernel_apply_admissible R hR q)
    A.arm A.arm A.readArm A.readArm A.measurable_readArm A.measurable_readArm v
  dsimp only
  change _ = rawLaw R q T ⊗ₘ
    (nativeGraftTerminalV4 R q v ×ₖ nativeGraftTerminalV4 R q v)
  rw [← nativeLinearSpinAppendV4_kernel R hR q h0 hq v]
  exact h

end SKUpper.Marked
