module
public import SKUpper.Route.Marked.CubicScheduledSuffix
public import SKUpper.Route.RestorationSlopeExterior
public import SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
import all SKUpper.Assemblies.III.TaggedTransportV2
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route.TaylorSplitExterior
open Marked.NativeSchedule MarkedHeat
open private expectedSelfOverlap_measurableV6 from SKUpper.Assemblies.VI.ReservedClassScheduleChartsV6
open private positiveTrialTime from SKUpper.Assemblies.III.TaggedTransportV2

def oldProbe {k : ℕ} (D : Trial) (a b : Fin k) (σ : Fin k → SourceSpin D) : ℝ :=
  sourceProbeFeature D 0 (σ a) * sourceProbeFeature D 0 (σ b)

def singleRead (D : Trial) (A : SourceChoices D) (H : HistoryTree 2) (colors : List (Fin 2))
    (t : ℝ) (full : Bool) : ℝ :=
  splitSourceJet A t full colors [⟨2,H,oldProbe D 0 1,fun _ => 1⟩]

def protectedRead (D : Trial) (A : SourceChoices D) (H : HistoryTree 4)
    (q : Level) (colors : List (Fin 2)) (t : ℝ) (full : Bool) : ℝ :=
  let e := oldProbe D (0 : Fin 4) 1
  let f := fun σ : Fin 4 → SourceSpin D => rawProtectedTest D q full (σ 2) (σ 3)
  splitSourceJet A t full colors [⟨4,H,e,f⟩] -
    splitSourceJet A t full colors [⟨4,H,e,fun _ => 1⟩,⟨4,H,fun _ => 1,f⟩]

theorem measurable_single {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (g : AllGeometry A)
    {I : Type} [MeasurableSpace I] (F : HistoryFamily I 2) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    Measurable (fun x => singleRead D A (F.history x) colors t full) := by
  let X : ScheduledSplitFactor D I :=
    ⟨2,F,fun z => oldProbe D 0 1 z.2, fun _ => 1,
      (measurable_of_finite (oldProbe D (0 : Fin 2) 1)).comp measurable_snd, measurable_const⟩
  exact measurable_scheduledSplitJet dom A g t full colors [X]

theorem measurable_protected {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (g : AllGeometry A)
    {I : Type} [MeasurableSpace I] (F : HistoryFamily I 4) (clock : I → Level) (hc : Measurable clock)
    (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    Measurable (fun x => protectedRead D A (F.history x) (clock x) colors t full) := by
  let e := fun z : I × (Fin 4 → SourceSpin D) => oldProbe D 0 1 z.2
  let f := fun z : I × (Fin 4 → SourceSpin D) => rawProtectedTest D (clock z.1) full (z.2 2) (z.2 3)
  have he : Measurable e := (measurable_of_finite (oldProbe D (0 : Fin 4) 1)).comp measurable_snd
  have hover := (measurable_of_finite (fun σ : Fin 4 → SourceSpin D =>
    if full then sourceFullOverlap D 1 (σ 2) (σ 3) else sourceRestOverlap D (σ 2) (σ 3))).comp
      (measurable_snd : Measurable (Prod.snd : I × (Fin 4 → SourceSpin D) → _))
  have hf : Measurable f := (measurable_const.max (measurable_const.min
    (hover.sub ((expectedSelfOverlap_measurableV6 D).comp (hc.comp measurable_fst))))).sub
      ((reservedClipMean_measurableV6 D (positiveTrialTime dom.2.2)).comp (hc.comp measurable_fst))
  let X : ScheduledSplitFactor D I := ⟨4,F,e,f,he,hf⟩
  let Y : ScheduledSplitFactor D I := ⟨4,F,e,fun _ => 1,he,measurable_const⟩
  let Z : ScheduledSplitFactor D I := ⟨4,F,fun _ => 1,f,measurable_const,hf⟩
  exact (measurable_scheduledSplitJet dom A g t full colors [X]).sub
    (measurable_scheduledSplitJet dom A g t full colors [Y,Z])

theorem singleRead_relabel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (g : AllGeometry A)
    {H J : HistoryTree 2} (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (names : ∀ i, R.spin i = i) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    singleRead D A H colors t full = singleRead D A J colors t full := by
  apply splitSourceJet_eq_of_Forall₂ dom A g (splitIndependentRelabel_of_geometry A g)
  exact .cons ⟨R,fun σ => by simp [oldProbe, Function.comp_apply,names],fun _ => rfl⟩ .nil

theorem protectedRead_relabel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {A : SourceChoices D} (g : AllGeometry A)
    {H J : HistoryTree 4} (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (names : ∀ i, R.spin i = i) (q : Level) (colors : List (Fin 2)) (t : ℝ) (full : Bool) :
    protectedRead D A H q colors t full = protectedRead D A J q colors t full := by
  have held (σ : Fin 4 → SourceSpin D) : σ ∘ R.spin = σ := funext fun i => congrArg σ (names i)
  unfold protectedRead
  apply congrArg₂ (· - ·)
  · apply splitSourceJet_eq_of_Forall₂ dom A g (splitIndependentRelabel_of_geometry A g)
    exact .cons ⟨R,fun σ => by rw [held],fun σ => by rw [held]⟩ .nil
  · apply splitSourceJet_eq_of_Forall₂ dom A g (splitIndependentRelabel_of_geometry A g)
    exact .cons ⟨R,fun σ => by rw [held],fun _ => rfl⟩
      (.cons ⟨R,fun _ => rfl,fun σ => by rw [held]⟩ .nil)

end SKUpper.Route.TaylorSplitExterior
