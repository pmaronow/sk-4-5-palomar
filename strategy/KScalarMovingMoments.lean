module
public import KScalarMovingRun
public import KScalarWindowCumulant
public import RowCumulant

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def scalarSelected (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (T : CompactTree X) : ℝ :=
  maskedScalarTree β μ 0 keep T 0

def scalarCovariance (β : ℝ) (μ : Paper.ParisiMeasure) (kA kB : X → Bool) (T : CompactTree X) : ℝ :=
  scalarSelected β μ (fun z => kA z || kB z) T -
    scalarSelected β μ kA T * scalarSelected β μ kB T

def scalarThreeConnected (β : ℝ) (μ : Paper.ParisiMeasure)
    (kA kB kC : X → Bool) (T : CompactTree X) : ℝ :=
  scalarSelected β μ (fun z => (kA z || kB z) || kC z) T -
    scalarSelected β μ kA T * scalarSelected β μ (fun z => kB z || kC z) T -
    scalarSelected β μ kB T * scalarSelected β μ (fun z => kA z || kC z) T -
    scalarSelected β μ (fun z => kA z || kB z) T * scalarSelected β μ kC T +
    2*(scalarSelected β μ kA T * scalarSelected β μ kB T * scalarSelected β μ kC T)

@[simp] theorem kernelLevel_coe (q : ClockLevel) : kernelLevel (q:ℝ) = q :=
  projIcc_of_mem zero_le_one q.property

@[simp] theorem retimeWindow_self (q : ClockLevel) (T : CompactTree X) :
    retimeWindow q q T = T := by
  unfold retimeWindow
  rw [kernelLevel_coe]
  apply T.retime_eq_of_fixed
  intro r _
  by_cases hr : r=q
  · subst r
    rw [Function.update_self]
  · rw [Function.update_of_ne hr,id_eq]

theorem scalarSelected_or_fresh (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (T : CompactTree X) (x y : X) (hx : x ∉ T.labels) (hy : y ∉ T.labels) :
    scalarSelected β μ (fun z => keep z || keepPair x y z) T = scalarSelected β μ keep T := by
  apply maskedScalarTree_congr_keep
  intro z hz
  have h : keepPair x y z = false := Bool.eq_false_iff.mpr (fun hz' => by
    rcases Finset.mem_insert.mp ((keepPair_iff x y z).mp hz') with he|he
    · exact hx (he ▸ hz)
    · exact hy (Finset.mem_singleton.mp he ▸ hz))
  simp only [h,Bool.or_false]

theorem scalarSelected_measurable (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) :
    TreeTestMeasurable (fun _ : Unit => scalarSelected β μ keep (X := X)) :=
  (admissible_maskedScalarTree β μ 0 keep 0).scalar_treeMeasurable

theorem scalarSelected_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (T : CompactTree X) :
    ‖scalarSelected β μ keep T‖ ≤ 1 :=
  (scalarTreeValue_control β μ (selectTreeMarks keep T) 0).2 0

theorem scalarWindow_gate_zero_of_frozen (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (lower l q u : ClockLevel) (hq : q ∈ Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (hTo : T.orderedForks) (hTw : T.windowForks (Ioo l u) = q ::ₘ 0)
    (x y : X) (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels)
    (hFrozen : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), scalarSelected β μ keep (retimeWindow q r T) = scalarSelected β μ keep T) :
    T.run (nativeScalarWeights μ s) lower [x,y] (retainedSplitTest q x y
      (scalarSelected β μ (fun z => keep z || keepPair x y z))) = 0 := by
  let K (z : X) := keep z || keepPair x y z
  have hkx : K x = true := by simp [K,(keepPair_iff x y x).mpr (Finset.mem_insert_self ..)]
  have hky : K y = true := by simp [K,(keepPair_iff x y y).mpr
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  have hd := hasDerivAt_scalarWindowTree β hβ μ s hs hμ K 0 lower l q u bot_le hq hGap
    T (Deletion.from_strict hTo) hTo hTw x y hxy hx hy hkx hky 0 (t := (q:ℝ)) hq
  simp only [kernelLevel_coe,retimeWindow_self] at hd
  have he : (fun r => scalarSelected β μ K (retimeWindow q r T)) =ᶠ[𝓝 (q:ℝ)]
      (fun _ => scalarSelected β μ keep T) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (q:ℝ) ∈ Ioo (l:ℝ) (u:ℝ) from hq)] with r hr
    rw [scalarSelected_or_fresh β μ keep _ x y
      (by simpa only [retimeWindow,CompactTree.retime_labels] using hx)
      (by simpa only [retimeWindow,CompactTree.retime_labels] using hy),hFrozen r hr]
  have h := hd.unique ((hasDerivAt_const (q:ℝ) (scalarSelected β μ keep T)).congr_of_eventuallyEq he)
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem scalarThreeConnected_gate (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (lower l q u : ClockLevel) (hq : q ∈ Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (x y : X) (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels)
    (kA kB : X → Bool) (hxA : kA x = false) (hyA : kA y = false)
    (hxB : kB x = false) (hyB : kB y = false) :
    let m := scalarSelected β μ
    let kC := keepPair x y
    let G (f : CompactTree X → ℝ) := T.run (nativeScalarWeights μ s) lower [x,y] (retainedSplitTest q x y f)
    G (scalarThreeConnected β μ kA kB kC) =
      G (m (fun z => (kA z || kB z) || kC z)) -
        m kA T*G (m (fun z => kB z || kC z)) -
        m kB T*G (m (fun z => kA z || kC z)) := by
  dsimp only
  have he (U : CompactTree X) :
      scalarThreeConnected β μ kA kB (keepPair x y) U =
        scalarSelected β μ (fun z => (kA z || kB z) || keepPair x y z) U -
          scalarSelected β μ kA U*scalarSelected β μ (fun z => kB z || keepPair x y z) U -
          scalarSelected β μ kB U*scalarSelected β μ (fun z => kA z || keepPair x y z) U -
          scalarSelected β μ (fun z => kA z || kB z) U*scalarSelected β μ (keepPair x y) U -
          (-2)*(scalarSelected β μ kA U*scalarSelected β μ kB U*scalarSelected β μ (keepPair x y) U) := by
    unfold scalarThreeConnected
    ring
  rw [funext he]
  exact scalarWindow_cumulant_reduction β hβ μ s hs hμ lower l q u hq hGap T ho hd hTq x y hxy hx hy
    kA kB hxA hyA hxB hyB

end
end SKSharp.Scalar
