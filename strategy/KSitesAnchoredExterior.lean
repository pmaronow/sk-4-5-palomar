module
public import KSitesOffDecomposition
public import KScalarExteriorShapePayoff
public import KSpineOutsideLinearity

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar SKSharp.Thermal

variable {O : Type} [Fintype O]

def exteriorLeaf (i : ℕ) : Option Bool → CompactTree (Name O)
  | none => .leaf 0
  | some e => .twig (mark i e)

def exteriorMarkerMask (i : ℕ) (e : Option Bool) (z : Name O) : Bool :=
  keepPair (mark i (e.getD false)) (mark i (!(e.getD false))) z

def exteriorPhysicalWeight (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (e : Option Bool) (P : Spine (Name O)) : ℝ :=
  scalarClockResponse D clock ht G i (P.plug (exteriorLeaf i e))

def scalarOffExteriorAlong (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ℝ) : ℝ :=
  let w := nativeScalarWeights μ D.s
  let F (e : Option Bool) (P : Spine (Name O)) :=
    exteriorPhysicalWeight D clock ht G i e P*anchoredExteriorCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b))
      (exteriorMarkerMask i e) (S.cut 0) e.isSome P q
  S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (F none))+
    S.outside w (mark i false) 0 (F (some true))+
    S.outside w (mark i true) 0 (F (some false))

def scalarOffExteriorSlope (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ℝ) : ℝ :=
  let w := nativeScalarWeights μ D.s
  let F (e : Option Bool) (P : Spine (Name O)) :=
    exteriorPhysicalWeight D clock ht G i e P*anchoredExteriorSlope (siteScalarBeta D) μ (keepPair (.inl a) (.inl b))
      (exteriorMarkerMask i e) (S.cut 0) e.isSome P q
  S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (F none))+
    S.outside w (mark i false) 0 (F (some true))+
    S.outside w (mark i true) 0 (F (some false))

theorem exteriorPhysicalWeight_measurable {E : Type} [MeasurableSpace E]
    (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (e : Option Bool) :
    SpineTestMeasurable (fun _ : E => exteriorPhysicalWeight D clock ht G i e) := by
  intro S
  exact (S.plug_clockMeasurable
    (Prod.snd : E×SpineShape.clocks S → SpineShape.clocks S) measurable_snd
    (CompactTree.ClockMeasurable.const (exteriorLeaf i e))).test
    (scalarClockResponse_ready D clock ht G i).meas

theorem exteriorPhysicalWeight_bdd (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    ∃ C≥0,∀ (e : Option Bool) (P : Spine (Name O)),‖exteriorPhysicalWeight D clock ht G i e P‖≤C := by
  obtain ⟨C,hC,hB⟩ := (clipped_admissible D ht G i).bdd
  refine ⟨C,hC,fun e P => ?_⟩
  unfold exteriorPhysicalWeight scalarClockResponse
  split_ifs
  · exact hB _
  · exact norm_zero.trans_le hC

omit [Fintype O] in
set_option maxHeartbeats 1500000 in
theorem scalarOffExteriorAlong_eq (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (T : CompactTree (Name O)) (hO : (S.plug T).orderedForks) (hB : Before 0 (S.plug T))
    (q : ClockLevel) :
    scalarOffExteriorAlong D clock ht G a b i μ S q =
      scalarOffExteriorBoth D clock ht G a b i μ S q+
        scalarOffExteriorOne D clock ht G a b i μ S q true+
        scalarOffExteriorOne D clock ht G a b i μ S q false := by
  let w := nativeScalarWeights μ D.s
  let β := siteScalarBeta D
  let A : Name O → Bool := keepPair (.inl a) (.inl b)
  let H := exteriorPhysicalWeight D clock ht G i
  let F (e : Option Bool) (P : Spine (Name O)) (t : ClockLevel) :=
    H e P*anchoredExteriorCovariance β μ A (exteriorMarkerMask i e) t e.isSome P q
  have hBoth : S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (fun R => F none R (S.cut 0))) =
      scalarOffExteriorBoth D clock ht G a b i μ S q := by
    unfold scalarOffExteriorBoth
    apply S.outside_congr_support w (mark i false) 0 T hO hB
    intro P hP
    apply P.outside_congr_support w (mark i true) 0 T hP.ordered hP.before
    intro R hR
    rw [←hP.cut,←hR.cut]
    simp only [F,H,exteriorPhysicalWeight,exteriorLeaf,anchoredExteriorCovariance,exteriorCovariance,
      exteriorMarkerMask,Option.getD_none,Option.isSome_none,Bool.not_false,kernelLevel_coe,A]
    have hJ : exteriorJointPayoff β μ (R.cut 0) false (q:ℝ) =
        conditionalMoment β μ gradientSquare (R.cut 0) q := by
      funext x
      simp only [exteriorJointPayoff,Bool.false_eq_true,ite_false,kernelLevel_coe]
    have hM : exteriorMassPayoff β μ (R.cut 0) false=(fun _ => 1) := by
      funext x
      rfl
    rw [hJ,hM]
    rfl
  have hOne (e : Bool) :
      S.outside w (mark i (!e)) 0 (fun P => F (some e) P (S.cut 0))=scalarOffExteriorOne D clock ht G a b i μ S q e := by
    unfold scalarOffExteriorOne
    apply S.outside_congr_support w (mark i (!e)) 0 T hO hB
    intro P hP
    rw [←hP.cut]
    simp only [F,H,exteriorPhysicalWeight,exteriorLeaf,anchoredExteriorCovariance,oneInsideCovariance,
      exteriorMarkerMask,Option.getD_some,Option.isSome_some,kernelLevel_coe,A]
    have hJ : exteriorJointPayoff β μ (P.cut 0) true (q:ℝ) =
        signedContinuationSquare β μ (P.cut 0) q := by
      funext x
      simp only [exteriorJointPayoff,ite_true,kernelLevel_coe]
    have hM : exteriorMassPayoff β μ (P.cut 0) true=signedContinuationMass β μ (P.cut 0) := by
      funext x
      rfl
    rw [hJ,hM]
    rfl
  change S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (fun R => F none R (S.cut 0)))+
    S.outside w (mark i false) 0 (fun P => F (some true) P (S.cut 0))+
    S.outside w (mark i true) 0 (fun P => F (some false) P (S.cut 0))=_
  rw [hBoth]
  exact congrArg₂ (·+·) (congrArg (scalarOffExteriorBoth D clock ht G a b i μ S q + ·) (hOne true)) (hOne false)

set_option maxHeartbeats 1350000 in
theorem scalarOffExteriorAlong_hasDerivAt (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) {q : ℝ} (hq : q∈Ioo (S.cut 0:ℝ) 1) :
    HasDerivAt (scalarOffExteriorAlong D clock ht G a b i μ S)
      (scalarOffExteriorSlope D clock ht G a b i μ S q) q := by
  let w := nativeScalarWeights μ D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  let β := siteScalarBeta D
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  let t := S.cut 0
  let A : Name O → Bool := keepPair (.inl a) (.inl b)
  let H := exteriorPhysicalWeight D clock ht G i
  let F (e : Option Bool) (r : ℝ) (P : Spine (Name O)) :=
    H e P*anchoredExteriorCovariance β μ A (exteriorMarkerMask i e) t e.isSome P r
  let J (e : Option Bool) (r : ℝ) (P : Spine (Name O)) :=
    H e P*anchoredExteriorSlope β μ A (exteriorMarkerMask i e) t e.isSome P r
  have hF (e : Option Bool) : SpineTestMeasurable (F e) := fun P =>
    (exteriorPhysicalWeight_measurable (E := ℝ) D clock ht G i e P).mul
      (anchoredExteriorCovariance_measurable β hβ μ A (exteriorMarkerMask i e) t e.isSome P)
  have hJ (e : Option Bool) : SpineTestMeasurable (J e) := fun P =>
    (exteriorPhysicalWeight_measurable (E := ℝ) D clock ht G i e P).mul
      (anchoredExteriorSlope_measurable β hβ μ A (exteriorMarkerMask i e) t e.isSome P)
  obtain ⟨M,hM,hMb⟩ := exteriorPhysicalWeight_bdd D clock ht G i
  let R := uniformSpatialConstant β
  have hR₀ (j : ℕ) : 0≤R j := (uniformSpatialConstant_pos β j).le
  let C := M*(exteriorPayoffCap β R+jetPrice R gradientSquare)
  let E := M*(exteriorRateCap β R+β^2*jetPrice R hessianSquare)
  have hb (e : Option Bool) (r : ℝ) (P : Spine (Name O)) : ‖F e r P‖≤C := by
    rw [show F e r P=H e P*_ from rfl,norm_mul]
    exact mul_le_mul (hMb e P)
      (anchoredExteriorCovariance_bdd hβ (B₀ := β) le_rfl (singleJetCaps β) hR₀ μ A _ _ _ P r) (norm_nonneg _) hM
  have hd (e : Option Bool) (r : ℝ) (P : Spine (Name O)) : ‖J e r P‖≤E := by
    rw [show J e r P=H e P*_ from rfl,norm_mul]
    exact mul_le_mul (hMb e P)
      (anchoredExteriorSlope_bdd (B₀ := β) le_rfl (singleJetCaps β) hR₀ μ A _ _ _ P r) (norm_nonneg _) hM
  have hC : 0≤C := (norm_nonneg _).trans (hb none q S)
  have hE : 0≤E := (norm_nonneg _).trans (hd none q S)
  have hD (e : Option Bool) (r : ℝ) (hr : r∈Ioo (t:ℝ) 1) (P : Spine (Name O)) :
      HasDerivAt (fun z => F e z P) (J e r P) r :=
    (anchoredExteriorCovariance_hasDerivAt β hβ μ A (exteriorMarkerMask i e) t e.isSome P hr).const_mul (H e P)
  have hs : D.s∈Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hTwo := S.outsideTwo_hasDerivAt w (nativeScalarWeights_bounded μ D.s hs)
    (nativeScalarWeights_left_measurable μ D.s) (nativeScalarWeights_right_measurable μ D.s)
    (mark i false) (mark i true) 0 (F none) (J none) (hF none) (hJ none) hC hE
    (hb none) (hd none) isOpen_Ioo hq (hD none)
  have hOne (e : Bool) := S.outside_hasDerivAt w (mark i (!e)) 0 (F (some e)) (J (some e))
    (hF (some e)) (hJ (some e)) (hb (some e)) (hd (some e)) isOpen_Ioo hq (hD (some e))
  exact (hTwo.add (hOne true)).add (hOne false)

end
end SKSharp.Heat.Sites
