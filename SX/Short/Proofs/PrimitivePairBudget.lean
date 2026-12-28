module
public import SX.Short.Statements.PrimitiveArms
public import HeatShiftPanelPiece
public import HeatShiftPanelClip
public import HeatCubicSubsetEnvelope

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity
open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

private theorem pairShift {O Y : Type} [Fintype O] [MeasurableSpace Y] (D : Trial) {k : ℕ}
    {b C₀ : ℝ} (hb : 0 ≤ b) (hC₀ : 0 ≤ C₀)
    {V T : CompactTree (Name O)} {p : ClockLevel} {a c : Name O}
    {U S : Spine (Name O)} {B : Fin k → CompactTree (Name O)}
    (hf : Frame V p T a c (U.concat S) B)
    (hp : p ∈ T.forkNodes) (hu : U.avoidsWindow ↑T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes)
    (σ τ₀ : Times) (h₀ : ∀ q ∉ T.forkNodes, τ₀ q = σ q)
    (hRef : (V.retimeClocks τ₀).orderedForks)
    (A : Labels) (hA : V.labels = (active (O := O) A).val)
    (hFresh : ∀ i ∈ A, V.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes)
    (τ : Y → Times) (G : Y → (O → Configuration D.N) → ℝ) (hG : ∀ x w, |G x w| ≤ C₀)
    {χ : Measure Y} [IsFiniteMeasure χ] (winLo winHi v : Y → Level)
    (ha : Measurable (fun x => τ x p)) (hbClock : Measurable v)
    {e : ℝ} (hOcc : ∀ q, χ.real {z | q ∈ Icc (winLo z) (winHi z)} ≤ e)
    (hDom : ∀ᵐ z ∂χ, winLo z ≤ τ z p ∧ τ z p ≤ v z ∧ v z ≤ winHi z)
    (hSupport : ∀ᵐ x ∂χ, (∀ q ∉ T.forkNodes, τ x q = σ q) ∧
      (V.retimeClocks (τ x)).orderedForks ∧
      (V.retimeClocks (Function.update (τ x) p (v x))).orderedForks)
    (K : Finset (Fin k)) {i j : Fin k} (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j)
    {P Q : ℝ}
    (hP : sideArmEnergy D ((B i).retimeClocks σ)
      (armProduct D (U.retimeClocks σ) (fun l => (B l).retimeClocks σ) A (fun r => mark r false)
        (fun r => mark r true)
        (fun r x y => SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) r x y)) i)
      (trialSideMass D (U.retimeClocks σ)) (τ₀ p) ≤ P)
    (hQ : sideArmEnergy D ((B j).retimeClocks σ)
      (armProduct D (U.retimeClocks σ) (fun l => (B l).retimeClocks σ) A (fun r => mark r false)
        (fun r => mark r true)
        (fun r x y => SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) r x y)) j)
      (trialSideMass D (U.retimeClocks σ)) (τ₀ p) ≤ Q) :
    Moving.Majorant χ (fun x => |forkIncrementSum D ((U.retimeClocks σ).concat (S.retimeClocks (τ x)))
      (fun l => (B l).retimeClocks σ)
      (armProduct D ((U.retimeClocks σ).concat (S.retimeClocks (τ x)))
        (fun l => (B l).retimeClocks σ) A (fun r => mark r false) (fun r => mark r true)
        (fun r x y => SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) r x y)))
      (exteriorProduct D ((U.retimeClocks σ).concat (S.retimeClocks (τ x)))
        (fun l => (B l).retimeClocks σ) A (fun r => mark r false) (fun r => mark r true)
        (fun r x y => SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) r x y)) (G x ∘ old))
      (usedChildren (fun l => (B l).retimeClocks σ) A (fun r => mark r false) (fun r => mark r true))
      K (τ x p) (v x)|)
      ((C₀ * b ^ (exteriorPairSet (fun l => (B l).retimeClocks σ) A (fun r => mark r false)
          (fun r => mark r true)).card *
        remainingIncrementCap (usedChildren (fun l => (B l).retimeClocks σ) A
          (fun r => mark r false) (fun r => mark r true)) K i j b
          (fun l => (armPairSet (fun l => (B l).retimeClocks σ) A (fun r => mark r false)
            (fun r => mark r true) l).card)) * e * (Real.sqrt P * Real.sqrt Q)) := by
  let U₀ := U.retimeClocks σ
  let W (x : Y) := U₀.concat (S.retimeClocks (τ x))
  let C (l : Fin k) := (B l).retimeClocks σ
  let f (r : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) r x y)
  let left (r : ℕ) : Name O := mark r false
  let right (r : ℕ) : Name O := mark r true
  let J := usedChildren C A left right
  let d (l : Fin k) := (armPairSet C A left right l).card
  have hW₀ := physical_frame_order (U₀.concat (S.retimeClocks τ₀)) (τ₀ p) C
    (hf.retime hu h₀ ▸ hRef)
  have hPref₀ := U₀.prefix_order_cut _ hW₀.1
  have hG' (r : ℕ) (hr : r ∈ A) (z : Bool) : mark r z ∈ V.labels :=
    hA ▸ (active_mark A r z).mpr hr
  have hPref (l : Fin k) (_ : l ∈ K) (r : ℕ) (hr : r ∈ armPairSet C A left right l) :
      (activeChild C (left r) = some l ∨ left r ∈ U₀.labels) ∧
        (activeChild C (right r) = some l ∨ right r ∈ U₀.labels) := by
    obtain ⟨hA', hJ'⟩ := Finset.mem_filter.mp hr
    exact Frame.retimed_pairChild_prefix V T U S B hf hp hs σ (hG' r hA' false)
      (hG' r hA' true) (hFresh r hA') l hJ'
  have hT (r : ℕ) (_ : r ∈ A) (x y : Configuration D.N) : |f r x y| ≤ b := clip_abs_bound hb
  refine forkIncrementSum_prefix_shift D U₀ (fun x => S.retimeClocks (τ x)) hPref₀.1
    (hPref₀.2.trans hW₀.2.1) C A left right f
    (fun x => exteriorProduct D (W x) C A left right f (G x ∘ old))
    J K hi hj hne hPref (hW₀.2.2 i) (hW₀.2.2 j)
    (mul_nonneg hC₀ (pow_nonneg hb _)) (remainingIncrementCap_nonneg J K i j b hb d)
    winLo winHi (fun x => τ x p) v ha hbClock hOcc hDom ?_ ?_ ?_ hP hQ
  · filter_upwards [hSupport] with x hx
    obtain ⟨he, he'⟩ := hf.retime_moving_pair hp hu σ (τ x) hx.1 (v x)
    have hW := physical_frame_order (W x) (τ x p) C (he ▸ hx.2.1)
    have hW' := physical_frame_order (W x) (v x) C (he' ▸ hx.2.2)
    refine ⟨hW.1, ?_, (U₀.prefix_order_cut _ hW.1).2.trans hW.2.1, fun l => ⟨hW.2.2 l, hW'.2.2 l⟩⟩
    have hN' : ((W x).plug (.fork (τ x p) (indexedForest C))).labels.Nodup := by
      rw [← he, CompactTree.retime_labels]
      exact hf.names
    rw [Spine.plug_labels, Multiset.nodup_add] at hN'
    exact hN'.1
  · exact .of_forall fun x ζ => exteriorProduct_abs_bound D (W x) C A left right f (G x ∘ old)
      hC₀ (fun z => hG x (old z)) hb hT ζ
  · exact .of_forall fun x ζ => .of_forall fun ω =>
      remainingIncrement_abs_cap J K i j
        (fun l => compactArm D (v x) (C l) (armProduct D (W x) C A left right f l ζ))
        (fun l => compactArm D (τ x p) (C l) (armProduct D (W x) C A left right f l ζ)) ω d hb
        (fun l => projectedArmProduct_abs_bound D (W x) C A left right f hb hT l ζ _ ω)
        (fun l => projectedArmProduct_abs_bound D (W x) C A left right f hb hT l ζ _ ω)

public theorem PrimitivePairBudget : SKSharp.Primitive.PairBudgetStatement := by
  intro β r o Z _ T d R hF σ u hO
  obtain ⟨hStrict, hMot, hRa, hN⟩ := hF
  obtain ⟨-, hGb⟩ := hStrict
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hMot
  have : IsFiniteMeasure d.χ := d.fin
  have hΞ : Measurable (T.lift ∘ d.x) := T.mlift.comp d.mx
  have hAway : MeasurableSet (SKSharp.Primitive.away T d R σ) :=
    (shiftAwaySet_measurable 0 T.pivotStamp T.tree R (T.lift ∘ d.x) hΞ d.t d.lo d.hi
      d.mt d.ml d.mh).preimage (measurable_id.prodMk measurable_const)
  have hτm : Measurable (fun z => T.atTime (d.x z) σ T.pivotStamp) :=
    (measurable_pi_apply T.pivotStamp).comp
      ((rootPanelAt_general_measurable 0 T.tree (T.lift ∘ d.x) hΞ).comp
        (measurable_id.prodMk measurable_const))

  have hgen : ∀ z : Z, ∀ q, q ∉ T.tree.forkNodes →
      T.atTime (d.x z) σ q = SKSharp.Primitive.adjusted σ q := by
    intro z q hq
    by_cases h0 : q = 0
    · subst h0
      have e0 : T.atTime (d.x z) σ 0 = 0 := hm.rootPanelAt_root z σ
      rw [e0]
      simp [SKSharp.Primitive.adjusted]
    by_cases h1 : q = 1
    · subst h1
      have e1 : T.atTime (d.x z) σ 1 = 1 := hm.rootPanelAt_top z σ
      rw [e1]
      simp [SKSharp.Primitive.adjusted]
    have hq' : q ∉ insert 0 T.tree.forkNodes := by
      rw [Finset.mem_insert]
      exact fun h => h.elim h0 hq
    have e2 : T.atTime (d.x z) σ q = σ q := rootPanelAt_free σ hq' h1
    rw [e2]
    simp [SKSharp.Primitive.adjusted, Function.update_of_ne h0, Function.update_of_ne h1]
  have hτ1 : ∀ z : Z, T.atTime (d.x z) σ 1 = 1 := fun z => hm.rootPanelAt_top z σ
  have hadj1 : SKSharp.Primitive.adjusted σ 1 = 1 := by
    simp [SKSharp.Primitive.adjusted]

  obtain ⟨hnear₀, hst₀, -⟩ := u.ref
  have hRef : (R.tree.retimeClocks (T.atTime (d.x u.z₀) σ)).orderedForks := hst₀.2
  have hR : R ∈ T.choices := (List.mem_filter.mp hRa).1
  have hallF : SKSharp.Primitive.allFree o R := of_decide_eq_true (List.mem_filter.mp hRa).2
  have hslot : ∀ i ∈ SKSharp.Primitive.marksA o,
      R.tree.sharedLevel (mark i false) (mark i true) ∉ insert 0 T.tree.forkNodes :=
    fun i hi => freeSlots_disjoint T.unused hR (hallF i hi)
  have hne1 : ∀ i ∈ SKSharp.Primitive.marksA o, R.tree.sharedLevel (mark i false) (mark i true) ≠ 1 := by
    intro i hi h1
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp ((freeSlots_sub hR).subset (hallF i hi))
    exact T.top x hx (hxe.trans h1)
  have hOff₀ : ∀ i ∈ SKSharp.Primitive.marksA o,
      T.atTime (d.x u.z₀) σ (R.tree.sharedLevel (mark i false) (mark i true)) ≠
        T.atTime (d.x u.z₀) σ T.pivotStamp := by
    intro i hi hEq
    have e1 : T.atTime (d.x u.z₀) σ (R.tree.sharedLevel (mark i false) (mark i true)) =
        σ (R.tree.sharedLevel (mark i false) (mark i true)) :=
      rootPanelAt_free σ (hslot i hi) (hne1 i hi)
    have e2 : T.atTime (d.x u.z₀) σ T.pivotStamp = T.lift (d.x u.z₀) T.pivotStamp :=
      hm.rootPanelAt_old u.z₀ σ (Finset.mem_insert_of_mem hm.pivot) u.valid
    have e3 : T.lift (d.x u.z₀) T.pivotStamp ∈ Icc (d.lo u.z₀) (d.hi u.z₀) :=
      u.valid.old_pocket _ hm.pivot
    unfold shiftNear at hnear₀
    apply hnear₀
    refine ⟨R.tree.sharedLevel (mark i false) (mark i true), hallF i hi, ?_⟩
    show σ (R.tree.sharedLevel (mark i false) (mark i true)) ∈ Icc (d.lo u.z₀) (d.hi u.z₀)
    rw [← e1, hEq, e2]
    exact e3
  have hDom : ∀ᵐ z ∂(d.χ.restrict (SKSharp.Primitive.away T d R σ)),
      d.lo z ≤ T.atTime (d.x z) σ T.pivotStamp ∧ T.atTime (d.x z) σ T.pivotStamp ≤ d.t z ∧
        d.t z ≤ d.hi z := by
    filter_upwards [ae_restrict_of_ae hm.valid] with z hz
    have e : T.atTime (d.x z) σ T.pivotStamp = T.lift (d.x z) T.pivotStamp :=
      hm.rootPanelAt_old z σ (Finset.mem_insert_of_mem hm.pivot) hz
    rw [e]
    exact ⟨(hz.old_pocket _ hm.pivot).1, hz.forward, hz.new_pocket.2⟩
  have hSup : ∀ᵐ z ∂(d.χ.restrict (SKSharp.Primitive.away T d R σ)),
      (∀ q ∉ T.tree.forkNodes, T.atTime (d.x z) σ q = SKSharp.Primitive.adjusted σ q) ∧
      (R.tree.retimeClocks (T.atTime (d.x z) σ)).orderedForks ∧
      (R.tree.retimeClocks (Function.update (T.atTime (d.x z) σ) T.pivotStamp (d.t z))).orderedForks := by
    filter_upwards [ae_restrict_mem hAway] with z hz
    obtain ⟨-, h1, h2⟩ := hz
    exact ⟨hgen z, h1.2, h2.2⟩
  have hOcc : ∀ q, (d.χ.restrict (SKSharp.Primitive.away T d R σ)).real
      {z | q ∈ Icc (d.lo z) (d.hi z)} ≤ d.e := by
    intro q
    refine le_trans ?_ (d.occ q)
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
  unfold SKSharp.Primitive.PairBudget
  intro K hK i hi j hj hne
  have hKU : K ⊆ u.used := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
  have hPi := hO i (hKU hi)
  have hPj := hO j (hKU hj)
  exact pairShift (D := r.D) (hb := o.pos.le) (hC₀ := o.nonneg) (hf := u.frame)
    (hp := hm.pivot) (hu := u.clean) (hs := u.tail)
    (σ := SKSharp.Primitive.adjusted σ) (τ₀ := T.atTime (d.x u.z₀) σ)
    (h₀ := hgen u.z₀) (hRef := hRef) (A := SKSharp.Primitive.marksA o) (hA := hN)
    (hFresh := fun i hi h => hslot i hi (Finset.mem_insert_of_mem h))
    (τ := fun z => T.atTime (d.x z) σ) (G := d.G) (hG := fun x w => (hGb x).2 w)
    (winLo := d.lo) (winHi := d.hi) (v := d.t) (ha := hτm) (hbClock := d.mt)
    (hOcc := hOcc) (hDom := hDom) (hSupport := hSup) (K := K) (hi := hi) (hj := hj)
    (hne := hne) (hP := hPi) (hQ := hPj)

end SKSharp.Short.Proofs
