module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import SKUpper.Marked.EndpointSemigroup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
namespace SKUpper
open QuantitativePaper

def physicalSourceForkState (D : Trial) (q : Level) :
    Measure (Couplings D.N × (Fin D.N → ℝ)) :=
  (rowRoot (physicalRow D)).bind (fun g =>
    (edgeEndpoint (physicalRow D) g 0 q 0).map (Prod.mk g))

def physicalSourceForkArm (D : Trial) (q : Level)
    (z : Couplings D.N × (Fin D.N → ℝ)) : Measure (Configuration D.N) :=
  (edgeEndpoint (physicalRow D) z.1 q 1 z.2).bind (rowGibbs (physicalRow D) z.1)

def physicalSourceForkPair (D : Trial) (q : Level) : Measure (Configuration D.N × Configuration D.N) :=
  (physicalSourceForkState D q).bind (fun z =>
    (physicalSourceForkArm D q z).prod (physicalSourceForkArm D q z))

def physicalNativeForkEntrance (D : Trial) (q : Level)
    (y : Couplings D.N × VectorBrownianSample D.N) : Couplings D.N × (Fin D.N → ℝ) :=
  (y.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal ((y.1, 0), y.2)))

def physicalNativeForkState (D : Trial) (q : Level) :
    Measure (Couplings D.N × (Fin D.N → ℝ)) :=
  ((rowRoot (physicalRow D)).prod (vectorBrownianMeasure D.N)).map
    (physicalNativeForkEntrance D q)

def physicalNativeForkArm (D : Trial) (q : Level) :
    Kernel (Couplings D.N × (Fin D.N → ℝ)) (Configuration D.N) :=
  (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
      (oldTimeBound D) q).comap
    (fun z => ((z.1, 0), WithLp.toLp 2 z.2))
    ((measurable_fst.prodMk measurable_const).prodMk
      ((WithLp.measurable_toLp 2 _).comp measurable_snd))

instance (D : Trial) (q : Level) : IsMarkovKernel (physicalNativeForkArm D q) := by
  unfold physicalNativeForkArm
  infer_instance

end SKUpper

@[expose] public section
noncomputable section

open MeasureTheory FourPapersCommon
namespace SKUpper
open QuantitativePaper

def sourceRetainedSite (D : Trial) (color : Fin 2) (i : Fin D.N) : Fin ((D.N - 1) + 2) :=
  if h : i.val < D.N - 1 then ⟨i.val, by omega⟩ else probeSite D color

theorem sourceRetainedSite_strictMono (D : Trial) (color : Fin 2) :
    StrictMono (sourceRetainedSite D color) := by
  intro i j hij
  change i.val < j.val at hij
  have hj := j.isLt
  have hi : i.val < D.N - 1 := by omega
  unfold sourceRetainedSite
  rw [dif_pos hi]
  split_ifs with h
  · exact hij
  · change i.val < (D.N - 1) + color.val
    omega

def sourceRetainedDisorder (D : Trial) (color : Fin 2)
    (g : Couplings ((D.N - 1) + 2)) : Couplings D.N :=
  fun e => g ⟨(sourceRetainedSite D color e.val.1, sourceRetainedSite D color e.val.2),
    sourceRetainedSite_strictMono D color e.property⟩

def sourceRetainedWiener (D : Trial) (color : Fin 2)
    (w : VectorBrownianSample ((D.N - 1) + 2)) : VectorBrownianSample D.N :=
  fun i => w (sourceRetainedSite D color i)

def sourceRetainedField (D : Trial) (color : Fin 2)
    (x : Fin ((D.N - 1) + 2) → ℝ) : Fin D.N → ℝ :=
  fun i => x (sourceRetainedSite D color i)

def sourceEndpointRow (D : Trial) (color : Fin 2) : CascadeRow ((D.N - 1) + 2) :=
  twoProbeRow D (sourceAxis (fun _ => 0) color 1)

def physicalNativeEdgeField (D : Trial) (g : Couplings D.N) (a b : Level)
    (x : Fin D.N → ℝ) (W : VectorWienerPath D.N) : Fin D.N → ℝ :=
  WithLp.ofLp (vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a (((g, 0), WithLp.toLp 2 x), W)
    ((b : ℝ) - (a : ℝ)))

end SKUpper
