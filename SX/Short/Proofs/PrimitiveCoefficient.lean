module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity Scalar
open SKSharp.Primitive

private lemma rootPanelAt_update_pivot {X : Type} (T : CompactTree X) (τ σ : Times)
    (p t : ClockLevel) (hp : p ∈ T.forkNodes) :
    rootPanelAt 0 T (Function.update τ p t) σ = Function.update (rootPanelAt 0 T τ σ) p t := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp only [rootPanelAt, panelAt_of_mem _ _ _ hp, Function.update_self]
  · rw [Function.update_of_ne hq]
    by_cases hf : q ∈ T.forkNodes
    · simp only [rootPanelAt, panelAt_of_mem _ _ _ hf, Function.update_of_ne hq]
    · simp only [rootPanelAt, panelAt_of_nmem _ _ _ hf]

private lemma cumulantMoveCap_nonneg' : ∀ n : ℕ, 0 ≤ cumulantMoveCap n
  | 0 => by simp [cumulantMoveCap]
  | n+1 => by
      have ih := cumulantMoveCap_nonneg' n
      simp only [cumulantMoveCap]
      exact add_nonneg zero_le_one (mul_nonneg (by positivity) (add_nonneg ih (by positivity)))

private lemma final_aux {cb L K W cm sc ε δ P : ℝ}
    (hcb : 0 ≤ cb) (hL : 0 ≤ L) (hK : 0 ≤ K) (hW : 0 ≤ W) (hcm : 0 ≤ cm) (hsc : 0 ≤ sc)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hP : cb * (L * K * W) + W * cm * sc ≤ P) :
    cb * (L * (K * ε) * W) + W * (cm * (sc * δ)) ≤ P * (ε + δ) := by
  have h1 : 0 ≤ cb * (L * K * W) := mul_nonneg hcb (mul_nonneg (mul_nonneg hL hK) hW)
  have h2 : 0 ≤ W * cm * sc := mul_nonneg (mul_nonneg hW hcm) hsc
  have hA : cb * (L * K * W) ≤ P := by linarith
  have hB : W * cm * sc ≤ P := by linarith
  have e1 : cb * (L * (K * ε) * W) + W * (cm * (sc * δ))
      = (cb * (L * K * W)) * ε + (W * cm * sc) * δ := by ring
  have e2 : P * (ε + δ) = P * ε + P * δ := by ring
  rw [e1, e2]
  have f1 : (cb * (L * K * W)) * ε ≤ P * ε := mul_le_mul_of_nonneg_right hA hε
  have f2 : (W * cm * sc) * δ ≤ P * δ := mul_le_mul_of_nonneg_right hB hδ
  linarith

public theorem PrimitiveCoefficient : SKSharp.Primitive.CoefficientStatement := by
  intro β r o Z _ T d R hF k hk
  obtain ⟨-, hMot, hRmem, hNames⟩ := hF
  have hm : ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e := hMot
  have hScale : shiftBound T R ≤ price o k := hk.2
  have hRc : R ∈ T.choices := (List.mem_filter.mp hRmem).1
  have hfork : T.pivotStamp ∈ T.tree.forkNodes := hm.pivot
  have hunique : (R.tree.windowForks univ).Nodup :=
    route_unique_clocks T.unused hRc T.clocks
  have hmemR : T.pivotStamp ∈ R.tree.forkNodes :=
    (route_has_slot hRc T.pivotStamp).mpr (Or.inr hfork)
  have hP := unique_slot hunique hmemR

  have hs : r.D.s ∈ Icc (0:ℝ) 1 := Set.mem_Icc.mpr ⟨r.D.floorRange.1.le, by linarith [r.D.floorRange.2]⟩
  have hcdfR : ∀ q : Level, r.w.right q = cdf r.D q := fun q =>
    (SKSharp.Scalar.nativeScalarWeights_right_eq_ofFree r.D.profile.val r.D.s hs
      r.D.profile.property q).symm
  have hcdfL : ∀ q : Level, r.w.left q = cdf r.D q := fun q =>
    (congrFun (SKSharp.Heat.CompactWeights.ofFree_cdf_eq r.D.s (freeMeasure r.D)
      (fun q => SKSharp.actualFree_atomless r.clock r.mass q)) q).trans (hcdfR q)
  have hfreeMass : r.w.free.real univ ≤ 1 := by
    have h := SKSharp.Heat.Sites.freeMass r.D
    show (freeMeasure r.D).real univ ≤ 1
    linarith [r.D.floorRange.1]
  have hcdfrange : ∀ q : Level, 0 ≤ cdf r.D q ∧ cdf r.D q ≤ 1 := fun q =>
    ⟨Paper.parisiCDF_nonneg r.D.profile.val (q:ℝ), Paper.parisiCDF_le_one r.D.profile.val (q:ℝ)⟩
  have hb : r.w.Bounded 2 1 :=
    { b_nonneg := by norm_num
      m_nonneg := zero_le_one
      left := fun p => by
        rw [hcdfL p, Real.norm_of_nonneg (hcdfrange p).1]
        linarith [(hcdfrange p).2]
      right := fun p => by
        rw [hcdfR p, Real.norm_of_nonneg (hcdfrange p).1]
        linarith [(hcdfrange p).2]
      free := hfreeMass }

  obtain ⟨-, -, -, -, hφ, -⟩ := r.hc
  have vmono : ∀ a b : Level, a ≤ b →
      ((varianceMap r.D a : Level) : ℝ) ≤ ((varianceMap r.D b : Level) : ℝ) := fun a b h =>
    Subtype.coe_le_coe.mpr (hφ.monotone h)
  have cmono : ∀ a b : Level, a ≤ b → cdf r.D a ≤ cdf r.D b := fun a b h =>
    Paper.parisiCDF_monotone r.D.profile.val (Subtype.coe_le_coe.mpr h)
  have hQ : r.Q.levelClock = varianceMap r.D :=
    CompactRow.ofTrial_levelClock r.D r.hn r.ht r.hc

  unfold SKSharp.Primitive.Coefficient
  filter_upwards [hm.valid] with z hz
  intro σ u v hu hv
  have hz' : ShiftAt 0 T.pivotStamp T.tree (T.lift (d.x z)) (d.t z) (d.lo z) (d.hi z) := hz
  have hlift : T.lift (d.x z) T.pivotStamp = (d.x z).2 := T.pivot (d.x z)
  have hx2t : (d.x z).2 ≤ d.t z := by
    have h : T.lift (d.x z) T.pivotStamp ≤ d.t z := hz'.forward
    rwa [hlift] at h
  have hup : u T.pivotStamp = (d.x z).2 := by
    have h : u = rootPanelAt 0 T.tree (T.lift (d.x z)) σ := rfl
    rw [h, rootPanelAt, panelAt_of_mem _ _ _ hfork, hlift]
  have hvEq : v = Function.update u T.pivotStamp (d.t z) := by
    have h : v = rootPanelAt 0 T.tree (T.lift (d.other z)) σ := rfl
    have h' : u = rootPanelAt 0 T.tree (T.lift (d.x z)) σ := rfl
    have hl : T.lift (d.other z) = Function.update (T.lift (d.x z)) T.pivotStamp (d.t z) :=
      T.update (d.x z) (d.t z)
    rw [h, h', hl, rootPanelAt_update_pivot T.tree _ _ _ _ hfork]
  have hεnn : 0 ≤ cdf r.D (d.t z) - cdf r.D (d.x z).2 :=
    sub_nonneg.mpr (cmono _ _ hx2t)
  have hδnn : 0 ≤ ((varianceMap r.D (d.t z) : Level) : ℝ) - ((varianceMap r.D (d.x z).2 : Level) : ℝ) :=
    sub_nonneg.mpr (vmono _ _ hx2t)
  have hLeft : ∀ q : ClockLevel, |r.w.left (Function.update u T.pivotStamp (d.t z) q) - r.w.left (u q)|
      ≤ cdf r.D (d.t z) - cdf r.D (d.x z).2 := by
    intro q
    by_cases hq : q = T.pivotStamp
    · rw [hq, Function.update_self, hcdfL, hcdfL, hup, abs_of_nonneg hεnn]
    · rw [Function.update_of_ne hq, sub_self, abs_zero]
      exact hεnn
  have hRight : ∀ q : ClockLevel, |r.w.right (Function.update u T.pivotStamp (d.t z) q) - r.w.right (u q)|
      ≤ cdf r.D (d.t z) - cdf r.D (d.x z).2 := by
    intro q
    by_cases hq : q = T.pivotStamp
    · rw [hq, Function.update_self, hcdfR, hcdfR, hup, abs_of_nonneg hεnn]
    · rw [Function.update_of_ne hq, sub_self, abs_zero]
      exact hεnn
  have hOrd' : (R.tree.retimeClocks (Function.update u T.pivotStamp (d.t z))).orderedForks := by
    rw [← hvEq]
    exact hv.2
  have hbound := SKSharp.Heat.Sites.panel_coeff_change (O := JointName o.h) r.Q r.D.profile.val
    r.w hb hεnn (none, false) (none, true) (by simp) (marksA o) hRc T.pivotStamp hP hNames
    u (d.t z) hu.2 hOrd' hLeft hRight
  dsimp only at hbound
  have hδ_eq : |((r.Q.levelClock (d.t z) : Level) : ℝ) - ((r.Q.levelClock (u T.pivotStamp) : Level) : ℝ)|
      = ((varianceMap r.D (d.t z) : Level) : ℝ) - ((varianceMap r.D (d.x z).2 : Level) : ℝ) := by
    rw [hQ, hup, abs_of_nonneg hδnn]
  rw [hδ_eq] at hbound
  have hcb : 0 ≤ cumulantBound (marksA o) := by unfold cumulantBound; positivity
  have hcm : 0 ≤ cumulantMoveCap (marksA o).card := cumulantMoveCap_nonneg' _
  have hsc : 0 ≤ scalarMovingSlopeCap (Real.sqrt r.Q.scalarRate) R.tree.size R.tree.size :=
    scalarMovingSlopeCap_nonneg _ _ _
  have hK : 0 ≤ sizeBound T := by unfold sizeBound; positivity
  have hW : 0 ≤ multBound T := by unfold multBound sizeBound; positivity
  have hfin := final_aux (K := sizeBound T) (W := multBound T) (L := (T.L.length : ℝ))
    (P := shiftBound T R) hcb (Nat.cast_nonneg _) hK hW hcm hsc hεnn hδnn le_rfl
  have hgoal : |weight o R v - weight o R u| ≤ shiftBound T R * (cdf r.D (d.t z) - cdf r.D (d.x z).2 +
      (((varianceMap r.D (d.t z) : Level) : ℝ) - ((varianceMap r.D (d.x z).2 : Level) : ℝ))) := by
    rw [hvEq]
    exact hbound.trans hfin
  exact hgoal.trans (mul_le_mul_of_nonneg_right hScale (by linarith))

end SKSharp.Short.Proofs
