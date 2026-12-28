module
public import ShortMixedSpinePrice
public import HeatChartFactor
public import ShortMixedNested

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule SKSharp.Thermal SKSharp.Scalar

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O]

theorem productMoment_twiceRetained_price (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (hS : S.ordered 0) {p : Level} (hp : S.cut 0 ≤ p)
    (P : CompactForest (Name O)) (hP : P.forward p) (i j : ℕ) (hij : i ≠ j)
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o∈R, f o=g o) → G f=G g) (hR : ∀ o∈R, Sum.inl o∈S.labels)
    (hL : (S.plug (.fork p P)).labels = (active (O := O) {i,j}).val)
    (hM : ∀ k∈({i,j}:Labels), ∀ b, mark k b∈CompactTree.forestLabels P)
    (hs₁ : separatedAtFork (mark i false) (mark i true) P)
    (hs₂ : separatedAtFork (mark j false) (mark j true) P)
    (h₁ : ¬(S.plug (.fork p P)).shareLeaf (mark i false) (mark i true))
    (h₂ : ¬(S.plug (.fork p P)).shareLeaf (mark j false) (mark j true))
    (he₁ : (S.plug (.fork p P)).sharedLevel (mark i false) (mark i true)=p)
    (he₂ : (S.plug (.fork p P)).sharedLevel (mark j false) (mark j true)=p) :
    let M := trialCompleted D ht
    let μ := D.profile.val
    let H (v : Spine.SideOutcome D.N S) := G (fun o => S.readSide v (.inl o))
    let B (ω : AnisotropicDisorderBrownianSample D.N) :=
      nativeForkPredictor D ht p (anisotropicNativeObservation M μ p ω)
    let V (ω : AnisotropicDisorderBrownianSample D.N) :=
      nativeForkVariance D ht p (anisotropicNativeObservation M μ p ω)
    |productMoment D ht G {i,j} (S.plug (.fork p P)) -
      (∫ ω, S.prefixRead D ht H ω*(B ω)^2 ∂anisotropicMeasureSampleLaw M μ D.s)| ≤
      ∫ ω, S.prefixRead D ht (fun σ => |H σ|) ω*V ω ∂anisotropicMeasureSampleLaw M μ D.s := by
  classical
  intro M μ H B V
  let : DecidableEq (Name O) := Classical.decEq _
  let T := S.plug (.fork p P)
  let A : Labels := {i,j}
  let Mnames := active (O := O) A
  let Q (w : Name O → Configuration D.N) := G (old w)*
    (centeredDrawOverlap D p (w (mark i false),w (mark i true))*
      centeredDrawOverlap D p (w (mark j false),w (mark j true)))
  let F (v : Assignment (Configuration D.N) Mnames) := Q (readAssignment v)
  have hN (u : Name O) (hu : u∈Mnames) : T.labels.count u=1 := by
    rw [hL]
    exact Multiset.count_eq_one_of_mem (active A).nodup hu
  have hi : i∈A := Finset.mem_insert_self _ _
  have hj : j∈A := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hm (k : ℕ) (hk : k∈A) (b : Bool) : mark k b∈Mnames := (active_mark A k b).mpr hk
  have hc (k : ℕ) (hk : k∈A) (b : Bool) : (forestShapeLabels (forestShapeOf P).1).count (mark k b)=1 := by
    have hm' := hM k hk b
    have hCount := hN (mark k b) (hm k hk b)
    change (S.plug (.fork p P)).labels.count (mark k b)=1 at hCount
    rw [Spine.plug_labels,CompactTree.labels,Multiset.count_add] at hCount
    have hPos := Multiset.count_pos.mpr hm'
    rw [← labels_realizeForest _ (forestShapeOf P).2,realize_forestShapeOf]
    omega
  have hRead (s : CompactShape (Name O)) (z : Outcome (Configuration D.N) s) :
      Q (readName s z) = F (readNames Mnames s z) := by
    unfold F Q
    have hOld : old (readAssignment (readNames Mnames s z)) = old (readName s z) :=
      funext fun o => read_mem _ (active_original A o)
    rw [hOld,read_mem _ (hm i hi false),read_mem _ (hm i hi true),
      read_mem _ (hm j hj false),read_mem _ (hm j hj true)]
  have hPro : productMoment D ht G A T =
      ∫ σ, F (readNames Mnames (shapeOf T).1 σ) ∂spinLaw M μ D.s (shapeOf T).1 (shapeOf T).2 := by
    unfold productMoment CompactTree.namedEval
    apply integral_congr_ae
    exact .of_forall fun σ => by
      change G (old (readName (shapeOf T).1 σ))*(∏ k ∈ A, markedFluctuation D k T (readName (shapeOf T).1 σ)) =
        F (readNames Mnames (shapeOf T).1 σ)
      rw [← hRead,show A={i,j} from rfl,Finset.prod_insert (by simpa using hij),Finset.prod_singleton]
      simp only [Q,T,markedFluctuation,h₁,h₂,he₁,he₂,ite_false,centeredDrawOverlap,atPair]
  have hNative : productMoment D ht G A T =
      ∫ ω, H ω.2.1*(forkPairTest D p (forestShapeOf P).1 (mark i false) (mark i true) ω.2.2 *
        forkPairTest D p (forestShapeOf P).1 (mark j false) (mark j true) ω.2.2) ∂S.forkLaw M μ D.s p P := by
    rw [hPro,S.namedFork_integral M μ D.s hS hp P Mnames F hN]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    let v := readNames Mnames (S.continuationShape (.fork p P)) (S.readFork p P ω)
    have hExt : G (old (readAssignment v)) = H ω.2.1 := by
      apply hG
      intro o ho
      exact S.readFork_side p P Mnames (.inl o) (active_original A o) (hR o ho) (hN _ (active_original A o)) ω
    have hAct (k : ℕ) (hk : k∈A) (b : Bool) :
        readAssignment v (mark k b) = Spine.readForkChild P ω.2.2 (mark k b) :=
      S.readFork_active p P Mnames (mark k b) (hm k hk b) (hM k hk b) (hN _ (hm k hk b)) ω
    change F v = _
    unfold F Q forkPairTest
    rw [hExt,hAct i hi false,hAct i hi true,hAct j hj false,hAct j hj true]
    rfl
  rw [hNative]
  exact S.twiceRetained_prefix_price D ht H p P hP (mark i false) (mark i true) (mark j false) (mark j true)
    hs₁ hs₂ (hc i hi false) (hc i hi true) (hc j hj false) (hc j hj true)

end
end SKSharp.Heat.Sites
