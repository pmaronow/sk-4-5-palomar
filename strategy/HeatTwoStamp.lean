module
public import HeatTwoClassify
public import HeatTwoRootPrice
public import ShortMixedGates
public import ShortMixedStampedRun

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

def offGates (O : Type) (i j : ℕ) : List (ClockGate (Name O)) :=
  [pairClockGate i false,pairClockGate j false]

abbrev pairTest (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) :=
  endpointCubicTest D ht Q id G (pair a₀ b₀) {i,j}

theorem pairTest_share (ht : 0<D.ρ) (Q : CompactRow n)
    {m : ℕ} (hm : m∈({i,j}:Labels)) (h : V.shareLeaf (markLeft m) (markRight m)) :
    pairTest D ht Q a₀ b₀ G i j V=0 := by
  have hz (z : Name O → Configuration D.N) :
      (∏ l∈({i,j}:Labels),markedFluctuation D l V z)=0 := Finset.prod_eq_zero hm (ite_eq_left h)
  simp only [pairTest,endpointCubicTest,endpointProductMoment,endpointValue,productEndpointFamily,id_eq,
    realize_shapeOf,hz,mul_zero,integral_zero]

theorem pair_panel_share (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    {m : ℕ} (hm : m∈({i,j}:Labels)) (h : R.tree.shareLeaf (markLeft m) (markRight m)) (σ : Times) :
    integrateSlots w.free (R.panel w (pairTest D ht Q a₀ b₀ G i j)) R.freeSlots σ=0 := by
  have hP (τ : Times) : R.panel w (pairTest D ht Q a₀ b₀ G i j) τ=0 := by
    rw [Route.panel,pairTest_share D ht Q hm ((retime_shareLeaf τ _ _ _).mpr h),mul_zero]
  rw [funext hP]
  generalize R.freeSlots = L
  induction L generalizing σ with
  | nil => rfl
  | cons u L ih => simp only [integrateSlots,ih,integral_zero]

theorem off_gate_single {m : ℕ} (h : ¬V.shareLeaf (markLeft m) (markRight m)) :
    clockGateFactor (hardClockGate p) (pairClockGate m false) V =
      if V.sharedLevel (markLeft m) (markRight m)=p then 0 else 1 := by
  unfold clockGateFactor pairClockGate
  simp only [markLeft,markRight] at h ⊢
  by_cases he : V.sharedLevel (mark m false) (mark m true)=p <;> simp [hardClockGate,h,he]

theorem off_stamp (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights) (R : Route (Name O)) (σ : Times) :
    let f := pairTest D ht Q a₀ b₀ G i j
    let v := integrateSlots w.free (R.panel w f) R.freeSlots σ
    clockGateProduct (hardClockGate p) (offGates O i j) R.tree * v =
      if OffPair R.tree p {i,j} then v else 0 := by
  intro f v
  by_cases hs : ∀ m∈({i,j}:Labels), ¬R.tree.shareLeaf (markLeft m) (markRight m)
  · have hi := hs i (Finset.mem_insert_self ..)
    have hj := hs j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have e : OffPair R.tree p {i,j} ↔ R.tree.sharedLevel (markLeft i) (markRight i)≠p ∧
        R.tree.sharedLevel (markLeft j) (markRight j)≠p := by
      simp [OffPair,hi,hj]
    simp only [offGates,clockGateProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      off_gate_single hi,off_gate_single hj,e]
    by_cases h₁ : R.tree.sharedLevel (markLeft i) (markRight i)=p <;>
      by_cases h₂ : R.tree.sharedLevel (markLeft j) (markRight j)=p <;> simp [h₁,h₂]
  push Not at hs
  obtain ⟨m,hm,h⟩ := hs
  have hv : v=0 := pair_panel_share D ht Q w hm h σ
  rw [hv,mul_zero,ite_self]

end
end SKSharp.Heat.Sites
