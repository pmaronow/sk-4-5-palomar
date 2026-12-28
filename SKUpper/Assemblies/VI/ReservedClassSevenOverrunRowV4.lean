module
public import SKUpper.Assemblies.VI.ReservedClassSevenOverrunStateV4
public import SKUpper.Native.PhysicalSummandForkEntrance
import all SKUpper.Native.PhysicalSummandForkEntrance
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper SKUpper.Marked
namespace SKUpper

set_option maxHeartbeats 800000 in
private theorem firstTwoLevels_mapV4 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) (s : ℕ → Level) (h₀ : s 0 = 1) (hs : Antitone s)
    (hroot : s (d+1) = 0) {j : ℕ} (hj : j ≤ d) :
    (rawLaw R s (.advance T)).map (fun z =>
      ((z.1, fieldAlong R s (.advance T) a 0 z.2 (s d)),
        fieldAlong R s (.advance T) a 0 z.2 (s j))) =
      ((rowRoot R).bind (fun g => (edgeEndpoint R g 0 (s d) 0).map (Prod.mk g))).bind
        (fun z => (edgeEndpoint R z.1 (s d) (s j) z.2).map (Prod.mk z)) := by
  let q := s d
  let p := s j
  let x : VectorBrownianSample m → Fin m → ℝ := fun w => edgeField R 0 0 w q
  let F := fun g => treeContinuation R g s (.advance T) 0
  let E := fun (g : Couplings m) (y : Fin m → ℝ) => edgeEndpoint R g q p y
  let P := fun g => edgeEndpoint R g 0 q 0
  let W (z : Couplings m × (Fin m → ℝ)) :=
    (E z.1 z.2).map (Prod.mk z)
  have hK : Marked.RecordKernelsOn R s :=
    Marked.recordKernelsOn_of_rowKernel R s Marked.normalizedRowLawsV3.1 hR h₀ hs
  have hStart : Measurable (fun g : Couplings m => (g, (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  have hStartLaw {e : ℕ} (U : FiniteTerminalGenealogy e) :
      Measurable (fun g => treeContinuation R g s U (0 : Fin m → ℝ)) :=
    (hK U).1.comp hStart
  have hF : Measurable F := hStartLaw (FiniteTerminalGenealogy.advance T)
  have hRst := Marked.normalizedRowLawsV3.2.2 m R hR
  have hE : Measurable (fun z : Couplings m × (Fin m → ℝ) => E z.1 z.2) :=
    hRst.1.comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hP : Measurable P :=
    hRst.1.comp (measurable_id.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))
  have hPP (g) : IsProbabilityMeasure (P g) := (hRst.2 g 0 q 0 q.property.1).1
  have hEP (z : Couplings m × (Fin m → ℝ)) : IsProbabilityMeasure (E z.1 z.2) :=
    (hRst.2 z.1 q p z.2 (hs hj)).1
  have hW : Measurable W := measurable_entrance_tag _ hE hEP
  have hx : Measurable x :=
    (measurable_edgeField_fixed R 0 q).comp (measurable_const.prodMk measurable_id)
  have hreadq : Measurable (fun y => fieldAlong R s (.advance T) a 0 y q) :=
    (measurable_fieldAlong R s (.advance T) a q).comp (measurable_const.prodMk measurable_id)
  have hreadp : Measurable (fun y => fieldAlong R s (.advance T) a 0 y p) :=
    (measurable_fieldAlong R s (.advance T) a p).comp (measurable_const.prodMk measurable_id)
  let read := fun z : RawSample m (.advance T) =>
    ((z.1, fieldAlong R s (.advance T) a 0 z.2 q), fieldAlong R s (.advance T) a 0 z.2 p)
  have hread : Measurable read :=
    (measurable_fst.prodMk (hreadq.comp measurable_snd)).prodMk (hreadp.comp measurable_snd)
  change ((rowRoot R).bind (fun g => (F g).map (Prod.mk g))).map read =
    ((rowRoot R).bind (fun g => (P g).map (Prod.mk g))).bind W
  rw [Measure.bind_bind (measurable_entrance_tag P hP hPP).aemeasurable hW.aemeasurable]
  let output := fun g => ((P g).map (Prod.mk g)).bind W
  have hout : Measurable output :=
    (Measure.measurable_bind' hW).comp (measurable_entrance_tag P hP hPP)
  refine map_tagged_entrance _ F output hF (fun g => (hK (.advance T)).2 g 0) hout read hread (fun g => ?_)
  let μ := freshEdge R g 0 q 0
  let K := fun w => treeContinuation R g s T (x w)
  have hKm : Measurable K := (hK T).1.comp (measurable_const.prodMk hx)
  have hKp (w) : IsProbabilityMeasure (K w) := (hK T).2 g (x w)
  let readChild := fun z : VectorBrownianSample m × Records (VectorBrownianSample m) (Configuration m) T =>
    ((g, x z.1), fieldAlong R s T a (x z.1) z.2 p)
  have hChild : Measurable readChild :=
    (measurable_const.prodMk (hx.comp measurable_fst)).prodMk
      ((measurable_fieldAlong R s T a p).comp ((hx.comp measurable_fst).prodMk measurable_snd))
  have hReadEq (w : VectorBrownianSample m) (z : Records (VectorBrownianSample m) (Configuration m) T) :
      read (g,(w,z)) = readChild (w,z) := by
    have hq : fieldAlong R s (.advance T) a 0 (w,z) q = x w := by
      simp only [q, fieldAlong, le_rfl, ite_true, observedSegment, min_self, hroot,
        max_eq_right (show (0 : Level) ≤ s d from (s d).property.1), x]
    have hp : fieldAlong R s (.advance T) a 0 (w,z) p = fieldAlong R s T a (x w) z p := by
      rcases (hs hj).lt_or_eq with lt | eq
      · simp only [p, fieldAlong, lt.not_ge, ite_false, hroot, x, q]
      · change q = p at eq
        rw [← eq, hq, fieldAlong_before_entry R s hs T a _ z q le_rfl]
    exact Prod.ext (Prod.ext rfl hq) hp
  simp only [F, treeContinuation, hroot]
  change (μ.bind (fun w => (K w).map (Prod.mk w))).map (fun z => read (g,z)) = output g
  rw [show (fun z => read (g,z)) = readChild from funext (fun z => hReadEq z.1 z.2)]
  change _ = ((μ.map x).map (Prod.mk g)).bind W
  rw [bind_map_measurable _ measurable_prodMk_left hW, bind_map_measurable _ hx
    (hW.comp measurable_prodMk_left)]
  refine map_tagged_entrance _ K _ hKm hKp
    (hW.comp (measurable_const.prodMk hx)) readChild hChild (fun w => ?_)
  let fld := fun z => fieldAlong R s T a (x w) z p
  have hFld : Measurable fld :=
    (measurable_fieldAlong R s T a p).comp (measurable_const.prodMk measurable_id)
  change (K w).map (Prod.mk (g,x w) ∘ fld) = W (g,x w)
  rw [← Measure.map_map measurable_prodMk_left hFld]
  have hAt : (K w).map fld = E g (x w) :=
    treeContinuation_map_fieldAlong_knot R hR s h₀ hs T a g (x w) j hj
  rw [hAt]

theorem reservedProtectedRow_prefixRead_map_eqV4 (D : Trial) {p q r : Level} {G : OriginalTree 4}
    (original : IsProtectedOriginal p q G) (mark : r = q ∨ r = p) :
    (rawLaw (physicalRow D) G.level G.tree).map (fun z =>
      ((z.1, fieldAlong (physicalRow D) G.level G.tree (G.labels 0) 0 z.2 q),
        fieldAlong (physicalRow D) G.level G.tree (G.labels 0) 0 z.2 r)) =
      reservedPrefixRowLawV4 D q r := by
  obtain ⟨h, rfl⟩ := original
  rcases mark with hq | hp
  · rw [hq]
    exact firstTwoLevels_mapV4 (physicalRow D) (physicalSourceRow_admissible D) (d := 2) _ _ (protectedSchedule p q) rfl h rfl (j := 2) (by decide)
  · rw [hp]
    exact firstTwoLevels_mapV4 (physicalRow D) (physicalSourceRow_admissible D) (d := 2) _ _ (protectedSchedule p q) rfl h rfl (j := 1) (by decide)

end SKUpper
