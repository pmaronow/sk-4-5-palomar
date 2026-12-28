module
public import SX.Move.Statements.Stamps

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

theorem moveStampPanel_of_parts (mask : MoveStampMaskStatement)
    (point : MoveStampPointStatement) : MoveStampPanelStatement := by
  intro X I l _ w _ hν hL hR R hClean F hF hReg σ q hσ
  let L := R.freeSlots
  let P := R.panel w F
  obtain ⟨C, _, hC⟩ := hReg.bound
  have hEq (s : Times) : integrateSlots w.free P L s =
      integrateSlots w.free (fun τ => P (moveStampStore L s τ)) L id :=
    (mask w.free L s).2.1 P hReg
  have hSep := (mask w.free L q).2.2 (fun τ => ∀ d ∈ R.draws, d.Separated τ) |>.mp
    (R.slotsAE_separated hν hClean q)
  have hLim := tendsto_integrateSlots (l := l) (ν := w.free) L id
    (fun i τ => P (moveStampStore L (σ i) τ)) (fun τ => P (moveStampStore L q τ)) C
    (fun i => hReg.meas.comp (mask w.free L (σ i)).1)
    (fun _ _ => hC _) (SlotsAE.mono L id hSep (point X I l w hL hR R F hF σ q hσ))
  change Tendsto (fun i => integrateSlots w.free P L (σ i)) l (𝓝 (integrateSlots w.free P L q))
  simp_rw [hEq]
  exact hLim

theorem moveStampRun_of_panel (panel : MoveStampPanelStatement) : MoveStampRunStatement := by
  intro D hν X Y _ _ T xs u hu gs F hF σ hσ
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  obtain ⟨hL,hR⟩ := ofFree_continuous D.s hν
  obtain ⟨C,hC,hB⟩ := hF.1.bdd
  apply continuous_list_sum (f := fun R : Route X => fun y =>
    clockGateProduct (hardClockGate u) gs R.tree *
      integrateSlots w.free (R.panel w F) R.freeSlots (σ y)) (routes 0 xs T)
  intro R hRt
  apply continuous_const.mul
  have hReg := R.regular_panel (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    hL.measurable hR.measurable hF.1.scalar_treeMeasurable hC hB hRt
  exact continuous_iff_continuousAt.mpr fun y =>
    panel X Y (𝓝 y) w hν hL hR R (R.clean_draws hu hRt) F hF hReg σ (σ y)
      (fun k => (hσ k).continuousAt.tendsto)

theorem moveStampJoint_of_parts (run : MoveStampRunStatement)
    (linear : MoveStampLinearStatement) (finite : MoveStampFiniteStatement) :
    MoveStampJointStatement := by
  intro D hν X Y B _ _ _ T xs u hu gs F hF hl σ hσ c
  let f (y : Y) (G : B → ℝ) :=
    stampedRun (.ofFree D.s (freeMeasure D)) 0 xs T (σ y) u gs (F G)
  have hf (y : Y) : IsLinearMap ℝ (f y) :=
    linear D X B T xs u gs (σ y) F (fun G => (hF G).1) hl
  have hf' (G : B → ℝ) : Continuous (fun y => f y G) :=
    run D hν X Y T xs u hu gs (F G) (hF G) σ hσ
  refine ⟨continuous_const.mul (finite Y B f hf hf'), ?_⟩
  intro y G r
  change c * f y (r • G) = r * (c * f y G)
  rw [(hf y).map_smul, smul_eq_mul, mul_left_comm]

theorem moveStampOrdinary : MoveStampOrdinaryStatement := by
  intro D hν j names K gs F hF x hx hx₁
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  obtain ⟨hL,hR⟩ := ofFree_continuous D.s hν
  obtain ⟨C,hC,hB⟩ := hF.bdd
  have h := run_eq_stamped w hν (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    hL.measurable hR.measurable 0 K.slots K.tree K.unused (K.clocks x)
    (K.atTop x) K.vertex K.point K.noTop (K.unique x hx hx₁)
    gs F hF.scalar_treeMeasurable C hC hB
  rw [K.atZero x, K.current x, K.chart x, K.fresh] at h
  exact h.symm

theorem moveStampSingle_of_parts (joint : MoveStampJointStatement)
    (frame : MoveStampFrameStatement) (ordinary : MoveStampOrdinaryStatement)
    (charge : MoveStampChargeStatement) (lin : MoveStampChargeLinearStatement)
    (phys : MoveStampPhysicalStatement) : MoveStampSingleStatement := by
  intro D n hn hN ht hc mass j second
  let O := JointName (j+1)
  let a : O := (none,false)
  let b : O := (none,true)
  let Q := CompactRow.ofTrial D hn ht hc
  let names := moveStampNames O second
  let gs := moveStampGates O second
  let F := moveStampCharge D ht.1 hc a b second
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let c := moveStampScale D Q second
  obtain ⟨K⟩ := frame (j+1) names
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D hc).2.1 mass
  have hF := charge D ht.1 hc O a b second
  have h := joint D hν (Name O) (JointTimes (j+1)) (O → Configuration D.N) K.tree
    K.slots K.vertex K.unused gs F hF (lin D ht.1 hc O a b second) K.clocks K.cont c
  refine ⟨fun z => c * stampedRun w 0 K.slots K.tree (K.clocks z.1) K.vertex gs (F z.2),
    h.1, h.2, ?_⟩
  intro x ho hl hx hx₁ G
  exact (congrArg (c * ·) (ordinary D hν (j+1) names K gs (F G) (hF G).1 x hx hx₁)).trans
    (phys D n hn hN ht hc O a b (fun he => Bool.false_ne_true (congrArg Prod.snd he))
      second (jointTree x) ho hl x.2 G)

theorem moveStamp_of_single (single : MoveStampSingleStatement) : MoveStampStatement := by
  intro D n hn hN ht hc mass j
  obtain ⟨A,hA,_,ha⟩ := single D n hn hN ht hc mass j false
  obtain ⟨Z,hZ,hlin,hz⟩ := single D n hn hN ht hc mass j true
  exact ⟨A,Z,hA,hZ,hlin,fun x ho hl hx hx₁ G =>
    ⟨ha x ho hl hx hx₁ G, hz x ho hl hx hx₁ G⟩⟩

theorem moveStamp_of_parts (h : MoveStampsPartsStatement) : MoveStampStatement := by
  obtain ⟨mask,point,linear,finite,frame,charge,lin,phys⟩ := h
  have panel := moveStampPanel_of_parts mask point
  have joint := moveStampJoint_of_parts (moveStampRun_of_panel panel) linear finite
  exact moveStamp_of_single
    (moveStampSingle_of_parts joint frame moveStampOrdinary charge lin phys)

end
end SKSharp
