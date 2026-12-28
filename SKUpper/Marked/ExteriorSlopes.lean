module
public import SKUpper.Marked.ProtectedHeat

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SKUpper.Marked

theorem measurable_closed_slope {I : Type} [MeasurableSpace I] (f : ℝ → I → ℝ) (g : I → ℝ)
    (t : Level) (hf : ∀ r, Measurable (f r))
    (hd : ∀ i, HasDerivWithinAt (fun r => f r i) (g i) (Icc 0 1) (t:ℝ)) :
    Measurable g := by
  let L := 𝓝[Icc (0:ℝ) 1 \ {(t:ℝ)}] (t:ℝ)
  have hnb : NeBot L := by
    change NeBot (𝓝[Icc (0:ℝ) 1 \ {(t:ℝ)}] (t:ℝ))
    rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc_zero_one t.val t.property
  apply measurable_of_tendsto_metrizable' (f := fun r i => slope (fun s => f s i) t.val r) L
  · intro r
    simpa only [slope_def_field,Pi.sub_apply] using ((hf r).sub (hf t.val)).div_const (r-t.val)
  · exact tendsto_pi_nhds.2 (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (hd i))

theorem protectedOneMove_measurable {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (slopes : SourceSlopesStatement) (Z : SourceTest D 4)
    (hzero : ∀ ζ, Measurable (protectedJet A Z (fun _ => 1) ζ []))
    (ζ : SourceParameters) (c : Fin 2) : Measurable (protectedJet A Z (fun _ => 1) ζ [c]) := by
  apply measurable_closed_slope (fun r => protectedJet A Z (fun _ => 1) (sourceAxis ζ c r) []) _
    (ζ c) (fun _ => hzero _)
  intro z
  have same : sourceAxis ζ c (ζ c : ℝ) = ζ := by
    have he : sourceParameter (ζ c : ℝ) = ζ c := projIcc_of_mem _ (ζ c).property
    simp [sourceAxis,he]
  have source (b : Bool) := slopes D K tag hD A hA [protectedFactor D Z z b]
    (by intro X hx; simp only [List.mem_singleton] at hx; subst X; exact (by decide : 0 < 4))
    [] ζ c (by decide)
  simpa only [protectedJet,List.nil_append,same,one_mul,Pi.sub_apply] using
    ((source true).sub (source false)).const_mul (1:ℝ)

end SKUpper.Marked
