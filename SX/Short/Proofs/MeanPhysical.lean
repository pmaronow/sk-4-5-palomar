module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames

variable {O : Type}

private abbrev markRen (e : Equiv.Perm ℕ) : Name O → Name O := Sum.map id (Prod.map e id)

private theorem markRen_mark (e : Equiv.Perm ℕ) (k : ℕ) (b : Bool) :
    markRen (O := O) e (mark k b) = mark (e k) b := rfl

private theorem markRen_injective (e : Equiv.Perm ℕ) : Function.Injective (markRen (O := O) e) := by
  intro x y h
  rcases x with x | ⟨k, b⟩ <;> rcases y with y | ⟨l, c⟩ <;>
    simp_all [markRen, Prod.ext_iff]

private theorem shareLeaf_markRen (T : CompactTree (Name O)) (e : Equiv.Perm ℕ) (k : ℕ) :
    (T.rename (markRen e)).shareLeaf (mark (e k) false) (mark (e k) true) ↔
      T.shareLeaf (mark k false) (mark k true) :=
  CompactTree.shareLeaf_rename (markRen e) (markRen_injective e) T (mark k false) (mark k true)

private theorem sharedLevel_markRen (T : CompactTree (Name O)) (e : Equiv.Perm ℕ) (k : ℕ) :
    (T.rename (markRen e)).sharedLevel (mark (e k) false) (mark (e k) true) =
      T.sharedLevel (mark k false) (mark k true) :=
  CompactTree.sharedLevel_rename (markRen e) (markRen_injective e) T (mark k false) (mark k true)

private theorem markedFluctuation_markRen (D : Trial) (e : Equiv.Perm ℕ) (k : ℕ)
    (T : CompactTree (Name O)) (z : Name O → Configuration D.N) :
    markedFluctuation D (e k) (T.rename (markRen e)) z =
      markedFluctuation D k T (z ∘ markRen e) := by
  unfold markedFluctuation
  rw [sharedLevel_markRen]
  by_cases h : T.shareLeaf (mark k false) (mark k true)
  · have h' := (shareLeaf_markRen T e k).mpr h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ (T.rename (markRen e)).shareLeaf (mark (e k) false) (mark (e k) true) :=
      fun h'' => h ((shareLeaf_markRen T e k).mp h'')
    simp only [h', h, ↓reduceIte, atPair, Function.comp_apply, markRen_mark]

private theorem clockGateFactor_markRen (q : ClockLevel) (e : Equiv.Perm ℕ) (k : ℕ) (b : Bool)
    (T : CompactTree (Name O)) :
    clockGateFactor (hardClockGate q) (pairClockGate (e k) b) (T.rename (markRen e)) =
      clockGateFactor (hardClockGate q) (pairClockGate k b) T := by
  have hl := sharedLevel_markRen T e k
  unfold clockGateFactor pairClockGate
  by_cases h : T.shareLeaf (mark k false) (mark k true)
  · have h' := (shareLeaf_markRen T e k).mpr h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ (T.rename (markRen e)).shareLeaf (mark (e k) false) (mark (e k) true) :=
      fun h'' => h ((shareLeaf_markRen T e k).mp h'')
    simp only [h', h, hl, ↓reduceIte]

private theorem productMoment_markRen (D : Trial) (ht : 0 < D.ρ) (e : Equiv.Perm ℕ)
    (i j : ℕ) (hij : i ≠ j) (T : CompactTree (Name O)) (hT : T.labels.Nodup) :
    productMoment D ht (fun _ => (1:ℝ)) {e i, e j} (T.rename (markRen e)) =
      productMoment D ht (fun _ => (1:ℝ)) {i, j} T := by
  have hne : e i ≠ e j := e.injective.ne hij
  unfold productMoment
  refine Eq.trans ?_ (CompactTree.namedEval_rename_on_range (Thermal.trialCompleted D ht)
    D.profile.val D.s T (markRen e) (markRen_injective e) hT
    (fun σ => (1:ℝ) * ∏ l ∈ ({i, j} : Finset ℕ), markedFluctuation D l T σ))
  congr 1
  funext w
  simp only [one_mul]
  rw [Finset.prod_pair hne, Finset.prod_pair hij, markedFluctuation_markRen D e i T w,
    markedFluctuation_markRen D e j T w]

public theorem MeanPhysical : SKSharp.Mean.PhysicalStatement := by
  intro s n x f e T _ hL
  have hnd : T.labels.Nodup := by
    rw [hL]
    exact (active ({0, 1} : Finset ℕ)).nodup
  refine ⟨?_, ?_⟩
  · unfold SKSharp.Mean.realPair
    exact productMoment_markRen x.D f.ht.1 e 0 1 zero_ne_one T hnd
  · intro p
    have hr : SKSharp.Mean.rename e = markRen e := rfl
    unfold SKSharp.Mean.gate SKSharp.Heat.Sites.offGates
    simp only [clockGateProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hr, clockGateFactor_markRen, clockGateFactor_markRen]

end SKSharp.Short.Proofs
