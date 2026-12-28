module
public import SX.EarlyLong.Statements.Mixed

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank

theorem Paid.add {η : Measure Level} {f g : Level → ℝ} {b c : ℝ}
    (hf : Paid η f b) (hg : Paid η g c) : Paid η (fun p => f p + g p) (b+c) := by
  refine ⟨hf.1.add hg.1,?_⟩
  refine (integral_mono (hf.1.add hg.1).abs (hf.1.abs.add hg.1.abs)
    (fun p => abs_add_le (f p) (g p))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hf.1.abs hg.1.abs]
  exact add_le_add hf.2 hg.2

theorem mixedLocal_of_parts (split : MixedSplitStatement) (res : MixedResidualStatement)
    (slice : MixedSliceStatement) (cross : MixedCrossStatement) : MixedLocalStatement := by
  intro s w p a d hd ha root hi hsq
  obtain ⟨hiR,huR,hDiff⟩ := split s w p
  obtain ⟨hf,hg,hc,he,hid⟩ := slice s w p (a p) ha hDiff
  have hcross := cross s w p (a p) d hd ha hiR huR hi hsq
  have hy : 0 ≤ thermRoot s p := Real.sqrt_nonneg _
  have hdiff (z : Level) : |Cut.difference s w p z| ≤ thermRoot s p * thermRoot s z := by
    rw [hDiff z]
    have h := res s w p hiR huR z
    cases w with
    | fixed => exact h
    | _ => exact (abs_zero.trans_le (mul_nonneg hy (Real.sqrt_nonneg _)))
  let ν := freeMeasure s.D
  have hlast : |∫ z, a p z * Cut.difference s w p z ∂ν| ≤ thermRoot s p * d := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono he.abs (root.1.abs.const_mul (thermRoot s p)) ?_).trans ?_
    · intro z
      change |a p z * Cut.difference s w p z| ≤ thermRoot s p * |thermRoot s z|
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha.2.1 z)).trans
        ((hdiff z).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hy))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left root.2 hy
  have hm : mixedMain s w a p = pathTerm s w.external false a p +
      ∫ z, a p z * Cut.second s w p z ∂ν := by
    cases w <;> simp [mixedMain,Cut.second,pathTerm,ν]
  have eq : mixedInner s w a p - mixedMain s w a p =
      (∫ ω, Cut.residual s w p ω * prefixIntegral s (a p) ω ∂Path.law s.D) +
        ∫ z, a p z * Cut.difference s w p z ∂ν := by
    rw [hm,← hid,sub_eq_iff_eq_add',← add_assoc]
    unfold mixedInner pathTerm
    have ha₁ := integral_add (hf.add hg) hc
    have ha₂ := integral_add ((hf.add hg).add hc) he
    simp only [Pi.add_apply] at ha₁ ha₂
    unfold ν
    rw [← integral_add hf hg,← ha₁,← ha₂]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Cut.difference,Cut.main]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add hcross hlast).trans_eq (by ring))

theorem mixedKernel_of_parts (loc : MixedLocalStatement) (outer : MixedIntegrateStatement) :
    MixedKernelStatement := by
  intro β R far x d c hd hc path fresh w a hm ha hi
  have hM : 0 < x.s.M := Energy.clockMass_pos x.s.D x.s.time.1
  apply outer x d c hd hc _ (mixedMain x.s w a) hi path.1
  · have h := path.2.2 c hc fresh w.external false a hm ha
    have h' := path.2.2 c hc fresh w.external true a hm ha
    have hsecond : Paid x.η (match w with
      | .fresh => fun _ => 0
      | _ => pathTerm x.s w.external true a) (4*c/x.s.M) := by
      cases w with
      | fresh => exact ⟨integrable_zero _ _ _,by simp; positivity⟩
      | _ => exact h'
    have hsum := h.add hsecond
    rw [show (4*c/x.s.M+4*c/x.s.M) = 8*c/x.s.M by ring] at hsum
    cases w <;> exact hsum
  · intro p
    have hp := path.2.1 (a p) (ha p).1 (ha p).2.1
    exact loc x.s w p a _ (by positivity) (ha p) path.1 hp.1 hp.2

theorem mixedRows_of_parts (gate : MixedGateStatement) (poolPrice : MixedPoolStatement) :
    MixedRowsStatement := fun s => poolPrice s (gate s)

theorem mixedCoefficient_of_parts (regular : MixedRegularStatement)
    (weight : MixedWeightStatement) (scalar : MixedScalarStatement) : MixedCoefficientStatement := by
  intro β hβ
  obtain ⟨W,hW,hw⟩ := weight
  obtain ⟨B,hB,hb⟩ := scalar β hβ
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨(3*W+W)*B,one_le_mul_of_one_le_of_one_le (by linarith) hB,?_⟩
  intro s ht r hr σ p
  obtain ⟨hc,hw₁,hw₂⟩ := hw s r hr σ p
  obtain ⟨hb₁,hb₂⟩ := hb s ht r hr σ p
  have h := Route.singleForkWeightedCell_indicator_variation hc hW₀ hW₀ hB₀ hb₁ hb₂ hw₁ hw₂
  have hm : Measurable (r.slice s σ p) :=
    ((regular s r hr).2.2 σ).comp (measurable_const.prodMk measurable_id)
  have he : r.slice s σ p = (r.fiber σ p).indicator
      (fun z => r.factor s σ p z * r.scalar s σ p z) := by
    funext z
    by_cases hz : z ∈ r.fiber σ p
    · rw [Set.indicator_of_mem hz]
      exact ite_eq_left hz
    · rw [Set.indicator_of_notMem hz]
      exact ite_eq_right hz
  refine ⟨hm,?_⟩
  rw [he]
  exact ⟨fun z => (h.1 z).trans (mul_le_mul_of_nonneg_right (by linarith) hB₀),h.2⟩

theorem mixed_of_leaves (paths : PathStatement) (phys : MixedPhysicalStatement)
    (split : MixedSplitStatement) (res : MixedResidualStatement)
    (slice : MixedSliceStatement) (cross : MixedCrossStatement)
    (integrate : MixedIntegrateStatement) (gate : MixedGateStatement)
    (poolPrice : MixedPoolStatement) (slots : MixedSlotsStatement)
    (regular : MixedRegularStatement) (weight : MixedWeightStatement) (scalar : MixedScalarStatement)
    (single : MixedSingleStatement) (outer : MixedOuterStatement)
    (sum : MixedSumStatement) (arith : MixedArithmeticStatement) : MixedStatement := by
  have kernel : MixedKernelStatement := mixedKernel_of_parts (mixedLocal_of_parts split res slice cross) integrate
  intro c e hc β hβ R far hR hf
  obtain ⟨k,hk,path⟩ := paths β hβ R far hR hf
  obtain ⟨A,hA,hcoef⟩ := mixedCoefficient_of_parts regular weight scalar β hβ
  obtain ⟨b,hb,budget⟩ := arith β A k c e hβ hA hk hc
  refine ⟨b,hb,?_⟩
  filter_upwards [path] with n pn
  intro x hn fresh
  have hL : 1 ≤ x.s.L := upperLogSize_ge_one _
  have hM : 0 < x.s.M := Energy.clockMass_pos x.s.D x.s.time.1
  have hd : 0 ≤ rate x.s k := by unfold rate; positivity
  have hc' : 0 ≤ c*x.s.L^e := by positivity
  let : IsFiniteMeasure (freeMeasure x.s.D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure x.η := isFiniteMeasure_of_le _ (x.dom.trans Measure.restrict_le_self)
  obtain ⟨rows,hlen,he⟩ := mixedRows_of_parts gate poolPrice x.s
  suffices h : Paid x.η (x.s.term 4)
      ((β^4*22^4*A)*mixedCost x.s (rate x.s k) (c*x.s.L^e)) from
    ⟨h.1,h.2.trans (budget x.s)⟩
  apply sum x A _ _ hA hd hc' rows hlen he
  intro r _
  obtain ⟨hm,hbnd,hs⟩ := regular x.s r (slots r)
  obtain ⟨u,hu⟩ := phys x.s r (slots r)
  apply outer x.s r (slots r) hm hbnd x.η A _ hA (by unfold mixedCost; positivity)
  intro σ
  obtain ⟨w,a,ha,hbv,eq⟩ := single x.s r (slots r) u hu σ A hA (hs σ)
    (hcoef x.s x.temp r (slots r) σ)
  exact ⟨_,eq,kernel x _ _ hd hc' (pn x hn) fresh w a ha hbv⟩

end
end SKSharp.EL
