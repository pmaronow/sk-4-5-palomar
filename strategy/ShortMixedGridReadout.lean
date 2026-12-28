module
public import WeakClock
public import ShortMixedObservable
public import HeatChartRemainder

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule SpinGlass.Targets Thermal

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X O : Type} {n : ℕ}

theorem GridLaw.clock_zero_top (G : GridLaw) : G.clock 0 = 1 := by
  rw [← G.schemeClock_eq]
  rfl

def finiteClockGateFactor (G : GridLaw) (q : ClockLevel) (g : ClockGate X)
    (U : Signed.Tree X (G.steps+2)) : ℝ :=
  let h := pairHeight g.1 g.2.1 (G.steps+2) U
  let b := if h=0 then 0 else hardClockGate q (G.clock h)
  if g.2.2 then b else 1-b

def finiteClockGateProduct (G : GridLaw) (q : ClockLevel) (gs : List (ClockGate X))
    (U : Signed.Tree X (G.steps+2)) : ℝ :=
  (gs.map (fun g => finiteClockGateFactor G q g U)).prod

theorem grid_clockGateProduct (G : GridLaw) (q : ClockLevel) (gs : List (ClockGate X))
    (U : GridTree X (G.steps+2))
    (hc : ∀ g∈gs, U.expLabels.count g.1=1 ∧ U.expLabels.count g.2.1=1) :
    finiteClockGateProduct G q gs U.expand = clockGateProduct (hardClockGate q) gs (U.compact G.clock) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [finiteClockGateProduct,clockGateProduct,List.map_cons,List.prod_cons]
    have h := hc g (List.mem_cons_self)
    have he := U.compact_pairHeight G.clock G.clock_zero_top g.1 g.2.1 h.1 h.2
    have he' : finiteClockGateFactor G q g U.expand = clockGateFactor (hardClockGate q) g (U.compact G.clock) := by
      unfold finiteClockGateFactor clockGateFactor
      dsimp only
      rw [he.1,he.2]
      by_cases h : pairHeight g.1 g.2.1 (G.steps+2) U.expand = 0 <;> simp [h]
    exact congrArg₂ (· * ·) he' (ih (fun g hg => hc g (List.mem_cons_of_mem _ hg)))

namespace Sites

variable [Fintype O]

def finiteProductTest (D : Trial) (hN : D.N=n+1) (G : GridLaw)
    (F : (O → Configuration D.N) → ℝ) (A : Labels) (U : Signed.Tree (Name O) (G.steps+2))
    (v : Assignment (Configuration (n+1)) (active (O := O) A)) : ℝ :=
  let a (x : Name O) := castConfiguration hN.symm (readAssignment v x)
  F (old a) * ∏ i ∈ A,
    let h := pairHeight (mark i false) (mark i true) (G.steps+2) U
    if h=0 then 0 else atPair i a-expectedSelfOverlap D (G.clock h)

def finiteProductMoment (D : Trial) (hN : D.N=n+1) (Q : CompactRow n) (G : GridLaw)
    (F : (O → Configuration D.N) → ℝ) (A : Labels) (U : Signed.Tree (Name O) (G.steps+2)) : ℝ :=
  let P := Q.schedule G
  let Z := (P.actualCascade (X := Name O) (fun _ _ => 1) 1).rootNormalizer P.rootIndex
  Z⁻¹*P.jointValue (fun _ _ => 1) (active A) (finiteProductTest D hN G F A U) 1 U 0

theorem mixedEndpoint_reindex {a b : ℕ} (e : a=b) {β t : ℝ} (hβ : β≠0) (ht : t<1)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X) (M : Finset X)
    (F : Assignment (Configuration b) M → ℝ) :
    endpointValue (standardSKAnisotropicModel b β t hβ ht) μ s id (fun U _ z => F (readNames M U z)) T =
    endpointValue (standardSKAnisotropicModel a β t hβ ht) μ s id
      (fun U _ z => F (fun i => castConfiguration e ((readNames M U z) i))) T := by
  subst b
  rfl

theorem trial_grid_namedEndpoint (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (μ : Paper.ParisiMeasure)
    (T : CompactTree X) (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ) :
    (ofTrial D hn hρ clock).namedEndpoint μ M F T =
      endpointValue (trialCompleted D hρ.1) μ D.s id
        (fun t _ σ => F (fun i => castConfiguration hN ((readNames M t σ) i))) T :=
  mixedEndpoint_reindex hN D.positiveBeta.ne' (ofTrial D hn hρ clock).time_range.2 μ D.s T M F

theorem grid_clippedProductMoment (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (G : GridLaw) (hG : G.floor=D.s)
    (F : (O → Configuration D.N) → ℝ) (A : Labels) (U : GridTree (Name O) (G.steps+2))
    (hU : valid (G.steps+2) A U.expand) :
    finiteProductMoment D hN (ofTrial D hn hρ clock) G F A U.expand =
      clippedProductMoment D hρ.1 G.profile F A (U.compact G.clock) := by
  let Q := ofTrial D hn hρ clock
  unfold finiteProductMoment
  rw [Q.grid_namedEndpoint G hG U (active A) _ (fun _ hx => count_valid hU hx),
    trial_grid_namedEndpoint D hn hN hρ clock]
  let T := U.compact G.clock
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  unfold endpointValue clippedProductMoment
  dsimp only
  apply integral_congr_ae
  exact .of_forall fun σ => by
    let v : Assignment (Configuration (n+1)) (active (O := O) A) :=
      fun x => castConfiguration hN ((readNames _ t σ) x)
    have hv (x : Name O) (hx : x∈active A) :
        castConfiguration hN.symm (readAssignment v x) = readName t σ x := by
      rw [read_mem v hx]
      change castConfiguration hN.symm (castConfiguration hN (readName t σ x)) = _
      funext i
      simp [castConfiguration]
    unfold finiteProductTest jointPhysicalTest
    dsimp only
    have hOld : old (fun x => castConfiguration hN.symm (readAssignment v x)) = old (readName t σ) :=
      funext fun o => hv (.inl o) (active_original A o)
    rw [hOld]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hl (b : Bool) : mark (O := O) i b ∈ active A := (active_mark A i b).mpr hi
    have hg := U.compact_pairHeight G.clock G.clock_zero_top (mark i false) (mark i true)
      (count_valid hU (hl false)) (count_valid hU (hl true))
    rw [← shareLeaf_realize _ _ t c,he,hg.1,hg.2]
    split_ifs
    · rfl
    · unfold atPair
      dsimp only
      rw [hv _ (hl false),hv _ (hl true)]

theorem grid_clippedProductPayoff (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (G : GridLaw) (hG : G.floor=D.s)
    (F : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    (q : ClockLevel) (gs : List (ClockGate (Name O))) (U : GridTree (Name O) (G.steps+2))
    (hU : valid (G.steps+2) A U.expand) (hg : ∀ g∈gs, g.1∈active A ∧ g.2.1∈active A) :
    let Q := ofTrial D hn hρ clock
    finiteClockGateProduct G q gs U.expand *
      (cumulant ((Q.schedule G).scalarMoment L U.expand) A *
        finiteProductMoment D hN Q G F A U.expand) =
    clockGateProduct (hardClockGate q) gs (U.compact G.clock) *
      (scalarFactor Q G.profile L A (U.compact G.clock) *
        clippedProductMoment D hρ.1 G.profile F A (U.compact G.clock)) := by
  intro Q
  rw [grid_clockGateProduct G q gs U (fun g h => ⟨count_valid hU (hg g h).1,count_valid hU (hg g h).2⟩),
    grid_clippedProductMoment D hn hN hρ clock G hG F A U hU]
  apply congrArg (clockGateProduct (hardClockGate q) gs (U.compact G.clock) * ·)
  apply congrArg (· * clippedProductMoment D hρ.1 G.profile F A (U.compact G.clock))
  exact Cavity.cumulant_congr (fun b V hV => Q.grid_m G hG L b hV U hU)

end Sites
end
end SKSharp.Heat
