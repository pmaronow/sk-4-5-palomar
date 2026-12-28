module
public import SKUpper.Assemblies.III.RouteSingleSeparateThreeShape
public import SKUpper.Route.TaggedTiedFourChildNativeScore
public import SKUpper.Route.TaggedTiedFourOccupiedChildren
public import SKUpper.MarkedAdapters.NativeEdgeTower
import all SKUpper.Route.TaggedTiedFourOccupiedChildren
import all SKUpper.Route.TaggedTiedFourPairContinuation
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

namespace SKUpper.Route

open Marked
open private TaggedLaterV3.responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3
open private tiedFour_scalarCut_eq_column from SKUpper.Route.TaggedTiedFourOccupiedChildren
open private tied_gradient_measurable from SKUpper.Route.TaggedTiedFourPairContinuation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem tiedPair_measurable (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) : Measurable (tiedFourPairContinuation D a b) := by
  let F := fun y => scalarColumnGradient D b y ^ 2
  have hF : Measurable F := (tied_gradient_measurable D b).pow_const 2
  have eq : tiedFourPairContinuation D a b = scalarCutTransition D 0 a b F :=
    funext fun x => (tiedFour_scalarCut_eq_column D clock a b hab F hF x).symm
  rw [eq]
  exact measurable_scalarCutTransition D (TaggedLaterV3.responseScalarRow_admissible D clock) 0 a b F hF

theorem tiedFourStemEndpointRead_eq_nested (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b q : Level) (haq : a ≤ q) (hqb : q ≤ b) (x : ℝ) :
    tiedFourStemEndpointRead D a b q x =
      scalarColumnTransition D a q (fun y =>
        scalarColumnGradient D q y * tiedFourPairContinuation D q b y) x := by
  let R := responseScalarRow D
  let inlet : Fin 1 → ℝ := fun _ => x
  let φ (w : Fin 1 → ℝ) := scalarColumnGradient D q (w 0)
  let ψ (w : Fin 1 → ℝ) := scalarColumnGradient D b (w 0) ^ 2
  have hφ : Measurable φ := (tied_gradient_measurable D q).comp (measurable_pi_apply 0)
  have hψ : Measurable ψ := ((tied_gradient_measurable D b).comp (measurable_pi_apply 0)).pow_const 2
  have gradBound (c : Level) (z : ℝ) : |scalarColumnGradient D c z| ≤ 1 :=
    (Real.norm_eq_abs _).symm ▸ Paper.norm_parisiGradient_le_one
      (Real.sqrt (scalarSpeed D)) (imageProfile D) (c,z)
  have bφ (y : Fin 1 → ℝ) : |φ y| ≤ 1 := gradBound q (y 0)
  have bψ (y : Fin 1 → ℝ) : |ψ y| ≤ 1 := by
    change |scalarColumnGradient D b (y 0) ^ 2| ≤ _
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (gradBound b (y 0))
  let field (w : VectorBrownianSample 1) := edgeField R a inlet w q
  have tail (w : VectorBrownianSample 1) :
      (∫ v, ψ (edgeField R q (field w) v b) ∂freshEdge R 0 q b (field w)) =
        tiedFourPairContinuation D q b (field w 0) := by
    let F := fun z => scalarColumnGradient D b z ^ 2
    have hF : Measurable F := (tied_gradient_measurable D b).pow_const 2
    have hs : (fun _ : Fin 1 => field w 0) = field w :=
      funext fun j => congrArg (field w) (Subsingleton.elim 0 j)
    have e := tiedFourEdgeRead_eq_transition D clock q b hqb F hF (field w 0)
    change (∫ v, F (edgeField R q (fun _ => field w 0) v b 0)
      ∂freshEdge R 0 q b (fun _ => field w 0)) = _ at e
    rw [hs] at e
    exact e
  let F := fun y => scalarColumnGradient D q y * tiedFourPairContinuation D q b y
  have hF : Measurable F := (tied_gradient_measurable D q).mul (tiedPair_measurable D clock q b hqb)
  calc
    _ = ∫ w, φ (field w) *
          (∫ v, ψ (edgeField R q (field w) v b) ∂freshEdge R 0 q b (field w))
          ∂freshEdge R 0 a q inlet :=
      nativeEdge_tower R (TaggedLaterV3.responseScalarRow_admissible D clock) 0 a q b inlet
        haq hqb φ ψ hφ hψ bφ bψ
    _ = tiedFourEdgeRead D a q F x := by simp_rw [tail]; rfl
    _ = _ := tiedFourEdgeRead_eq_transition D clock a q haq F hF x

private theorem three_transition_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (l r f : SpinAddress T) (hlr : l ≠ r) (hlf : l ≠ f) (hrf : r ≠ f)
    (a early late : Level) (hEarly : a ≤ early) (hLate : early ≤ late)
    (hMin : min (meetLevel Q l r) (min (meetLevel Q l f) (meetLevel Q r f)) = early)
    (hMax : max (meetLevel Q l r) (max (meetLevel Q l f) (meetLevel Q r f)) = late)
    (x : ℝ) :
    (scalarOccupiedForkTree T [l,r,f]).eval D 0 Q a x =
      scalarColumnTransition D a early (fun y =>
        scalarColumnGradient D early y * tiedFourPairContinuation D early late y) x := by
  obtain ⟨s,t,shape,hs,ht⟩ := scalarOccupiedForkTree_three_shape Q hQ T l r f hlr hlf hrf
  have he : Q s = early := hs.trans hMin
  have hl : Q t = late := ht.trans hMax
  have h₁ : a ≤ Q s := he ▸ hEarly
  have h₂ : Q s ≤ Q t := he ▸ hl ▸ hLate
  rcases shape with h | h
  · rw [h]
    change (TiedFourChildContacts.triple s t 1 1 1).nativeTree.eval D 0 Q a x = _
    rw [TiedFourChildContacts.eval_eq_read D clock flow hN Q a (.triple s t 1 1 1) ⟨h₁,trivial,h₂,trivial,trivial⟩]
    simp [TiedFourChildContacts.read,TiedFourChildContacts.terminalRead,he,hl,tiedFourPairContinuation,pow_two]
  · rw [h]
    change (TiedFourChildContacts.tripleLeft s t 1 1 1).nativeTree.eval D 0 Q a x = _
    rw [TiedFourChildContacts.eval_eq_read D clock flow hN Q a (.tripleLeft s t 1 1 1) ⟨h₁,⟨h₂,trivial,trivial⟩,trivial⟩]
    simp [TiedFourChildContacts.read,TiedFourChildContacts.terminalRead,he,hl,tiedFourPairContinuation,pow_two,mul_comm]

theorem scalarOccupiedForkTree_three_stem_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (l r f : SpinAddress T) (hlr : l ≠ r) (hlf : l ≠ f) (hrf : r ≠ f)
    (a b q : Level) (haq : a ≤ q) (hqb : q ≤ b)
    (hOld : meetLevel Q l r = b) (hL : meetLevel Q l f = q) (hR : meetLevel Q r f = q) (x : ℝ) :
    (scalarOccupiedForkTree T [l,r,f]).eval D 0 Q a x = tiedFourStemEndpointRead D a b q x := by
  rw [tiedFourStemEndpointRead_eq_nested D clock a b q haq hqb]
  apply three_transition_eval D clock flow hN Q hQ T l r f hlr hlf hrf a q b haq hqb
  · simp [hOld,hL,hR,min_eq_right hqb]
  · simp [hOld,hL,hR,max_eq_left hqb]

theorem scalarOccupiedForkTree_three_far_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (l r f : SpinAddress T) (hlr : l ≠ r) (hlf : l ≠ f) (hrf : r ≠ f)
    (a b q : Level) (hab : a ≤ b) (hbq : b ≤ q)
    (hOld : meetLevel Q l r = b)
    (hNew : (meetLevel Q l f = q ∧ meetLevel Q r f = b) ∨
      (meetLevel Q l f = b ∧ meetLevel Q r f = q)) (x : ℝ) :
    (scalarOccupiedForkTree T [l,r,f]).eval D 0 Q a x = tiedFourFarEndpointRead D a b q x := by
  let F := fun y => scalarColumnGradient D b y * tiedFourPairContinuation D b q y
  have hF : Measurable F := (tied_gradient_measurable D b).mul (tiedPair_measurable D clock b q hbq)
  change _ = tiedFourEdgeRead D a b F x
  rw [tiedFourEdgeRead_eq_transition D clock a b hab F hF]
  apply three_transition_eval D clock flow hN Q hQ T l r f hlr hlf hrf a b q hab hbq
  · rcases hNew with ⟨hL,hR⟩ | ⟨hL,hR⟩ <;>
      simp [hOld,hL,hR,min_eq_left hbq,min_eq_right hbq]
  · rcases hNew with ⟨hL,hR⟩ | ⟨hL,hR⟩ <;>
      simp [hOld,hL,hR,max_eq_left hbq,max_eq_right hbq]

theorem scalarOccupiedForkTree_three_equal_eval (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (l r f : SpinAddress T) (hlr : l ≠ r) (hlf : l ≠ f) (hrf : r ≠ f)
    (a b : Level) (hab : a ≤ b)
    (hOld : meetLevel Q l r = b) (hL : meetLevel Q l f = b) (hR : meetLevel Q r f = b) (x : ℝ) :
    (scalarOccupiedForkTree T [l,r,f]).eval D 0 Q a x =
      scalarColumnTransition D a b (fun y => scalarColumnGradient D b y ^ 3) x := by
  have h := three_transition_eval D clock flow hN Q hQ T l r f hlr hlf hrf a b b hab le_rfl
    (by simp [hOld,hL,hR]) (by simp [hOld,hL,hR]) x
  rw [h]
  unfold tiedFourPairContinuation
  simp_rw [scalarColumnTransition_self D hN b _ ((tied_gradient_measurable D b).pow_const 2)]
  congr 1
  funext z
  ring

end SKUpper.Route
