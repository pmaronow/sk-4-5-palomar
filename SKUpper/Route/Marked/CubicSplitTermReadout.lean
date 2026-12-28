module
public import SKUpper.Route.SplitIndependentRankKernel
public import SKUpper.Assemblies.VI.ReservedCanonicalMoveRelabelV9
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import SKUpper.Joint.ContractedMeets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route.MarkedHeat

open private packetTerminalIntegral_relabel from SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main

structure SplitTermReadout (D : Trial) (I : Type*) [MeasurableSpace I] (t : ℝ) where
  test : I → SplitRawTreeTest D
  measurable_value : Measurable (fun x => (test x).value t)

namespace SplitTermReadout

variable {D : Trial} {I J : Type*} [MeasurableSpace I] [MeasurableSpace J] {t : ℝ}

def comap (X : SplitTermReadout D I t) (f : J → I) (hf : Measurable f) : SplitTermReadout D J t :=
  ⟨X.test ∘ f, X.measurable_value.comp hf⟩

end SplitTermReadout

theorem measurable_splitJet_nil {D : Trial} {I : Type*} [MeasurableSpace I] {t : ℝ}
    (A : SourceChoices D) (full : Bool) (factors : List (SplitTermReadout D I t)) :
    Measurable (fun x => splitSourceJet A t full [] (factors.map fun F => F.test x)) := by
  induction factors with
  | nil => exact measurable_const
  | cons X xs ih => exact X.measurable_value.mul ih

theorem measurable_splitJet_terminalIndependent
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {I : Type} [MeasurableSpace I] {t : ℝ} (A : SourceChoices D) (color : Fin 2) (full : Bool)
    (pre post : List (SplitTermReadout D I t)) (X : SplitTermReadout D I t)
    (geo : ∀ x : I, CanonicalAppendGeometry (A (X.test x).arity (X.test x).history)) :
    Measurable (fun zr : I × ℝ => (Ioo 0 (1-D.s)).indicator (fun w =>
      let Y := X.test zr.1
      splitSourceJet A t full []
        (pre.map (fun F => F.test zr.1) ++
          [Y, splitIndependentRawTest D ((A Y.arity Y.history).independent w) color full] ++
          post.map (fun F => F.test zr.1))) zr.2) := by
  have hPair := measurable_masked_splitIndependent dom (I := I) (fun x => (X.test x).arity)
    (fun x => (X.test x).history) (fun x => A (X.test x).arity (X.test x).history) geo color full t
  have hBase : Measurable (Prod.fst : I × ℝ → I) := measurable_fst
  have hLeft := (measurable_splitJet_nil A full pre).comp hBase
  have hHead := X.measurable_value.comp hBase
  have hRight := (measurable_splitJet_nil A full post).comp hBase
  convert ((hLeft.mul (hHead.mul hPair)).mul hRight) using 1
  funext zr
  by_cases hw : zr.2 ∈ Ioo (0:ℝ) (1-D.s) <;>
    simp [hw, splitSourceJet, List.prod_append, mul_assoc]

theorem splitValue_eq_of_labelled_meets {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D} (e : Fin X.arity ≃ Fin Y.arity)
    (hm : ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (e i,e j))
    (hs : ∀ σ, X.scalarTest (σ ∘ e) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ e) = Y.restTest σ) (t : ℝ) :
    X.value t = Y.value t := by
  have hR (u : ℝ) := (Marked.physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 (sourceFace 0 u)
  exact congrArg₂ (· * ·)
    (packetTerminalIntegral_relabel _ (hR 0) _ _ e hm _ _ hs)
    (packetTerminalIntegral_relabel _ (hR t) _ _ e hm _ _ hr)

theorem splitInsert_tests_eq_of_appendRelabel {D : Trial} {X Y : SplitRawTreeTest D}
    {R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton}
    {U : AddressedAppend X.history} {V : AddressedAppend Y.history}
    (M : ReservedAppendRelabelV8 R U V) (color : Fin 2) (full : Bool)
    (hs : ∀ σ, X.scalarTest (σ ∘ R.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ R.spin) = Y.restTest σ) :
    (∀ σ, (X.insert U color full).scalarTest (σ ∘ M.geometry.spin) =
      (Y.insert V color full).scalarTest σ) ∧
    (∀ σ, (X.insert U color full).restTest (σ ∘ M.geometry.spin) =
      (Y.insert V color full).restTest σ) := by
  let e := M.geometry.spin
  have hMeet : pairMeet U.after.original (U.first,U.second) =
      pairMeet V.after.original (V.first,V.second) := by
    have h := M.geometry.addressMeet_eq
      (U.after.skeleton.terminal U.first,1) (U.after.skeleton.terminal U.second,1)
    change addressMeet V.after.skeleton (M.geometry.vertex (U.after.skeleton.terminal U.first),1)
      (M.geometry.vertex (U.after.skeleton.terminal U.second),1) = _ at h
    rw [M.geometry.terminal, M.geometry.terminal, M.first, M.second] at h
    exact (sameOriginalTerminal_of_contraction _ _ _ _ ⟨U.after.contraction⟩ U.first U.second).trans
      (h.symm.trans (sameOriginalTerminal_of_contraction _ _ _ _ ⟨V.after.contraction⟩ V.first V.second).symm)
  have insert {P : SourceTest D X.arity} {Q : SourceTest D Y.arity}
      (h : ∀ σ, P (σ ∘ R.spin) = Q σ) (F : Level → SourceSpin D → SourceSpin D → ℝ)
      (σ : Fin V.arity → SourceSpin D) :
      insertedTest U P F (σ ∘ e) = insertedTest V Q F σ := by
    have hKeep : (σ ∘ e) ∘ U.keep.spin = (σ ∘ V.keep.spin) ∘ R.spin :=
      funext fun i => congrArg σ (M.keepSpin i)
    change P ((σ ∘ e) ∘ U.keep.spin) * F (pairMeet U.after.original (U.first,U.second))
      (σ (e U.first)) (σ (e U.second)) =
      Q (σ ∘ V.keep.spin) * F (pairMeet V.after.original (V.first,V.second)) (σ V.first) (σ V.second)
    rw [hKeep, h, hMeet, show e U.first = V.first from M.first, show e U.second = V.second from M.second]
  exact ⟨insert hs _, insert hr _⟩

end SKUpper.Route.MarkedHeat
