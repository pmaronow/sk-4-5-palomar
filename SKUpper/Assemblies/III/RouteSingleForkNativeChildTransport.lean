module
public import SKUpper.Assemblies.III.RouteSingleForkNativeCut
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory SKUpper.Marked
open scoped ENNReal ProbabilityTheory Classical

namespace SKUpper.Route.NativeCut

set_option backward.isDefEq.respectTransparency false

open private rowFieldEndpointV3_self fixedRowEdge_markov from SKUpper.MarkedAdapters.NativeTerminalForkV3

theorem nativeEndpoint_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) : IsMarkovKernel (rowFieldEndpointV3 R a b) := by
  unfold rowFieldEndpointV3 rowEndpointKernel
  let _ := fixedRowEdge_markov R hR a b hab
  infer_instance

@[expose] def ForkTimesFixed (clock nextClock : ℕ → Level) :
    {d : ℕ} → (U : FiniteTerminalGenealogy d) → Prop
  | _, .leaf => True
  | _, .advance U => ForkTimesFixed clock nextClock U
  | d, .fork U V => clock d = nextClock d ∧
      ForkTimesFixed clock nextClock U ∧ ForkTimesFixed clock nextClock V

private theorem spinAddress_nonempty {d : ℕ} (U : FiniteTerminalGenealogy d) :
    Nonempty (SpinAddress U) := by
  induction U with
  | leaf => exact ⟨()⟩
  | advance U ih => exact ih
  | fork U V ihU _ =>
    obtain ⟨u⟩ := ihU
    exact ⟨Sum.inl u⟩

theorem ForkTimesFixed.of_meets {d : ℕ} {clock nextClock : ℕ → Level} (U : FiniteTerminalGenealogy d)
    (h : ∀ a b : SpinAddress U, meetLevel clock a b = meetLevel nextClock a b) :
    ForkTimesFixed clock nextClock U := by
  induction U with
  | leaf => trivial
  | advance U ih => exact ih h
  | @fork d U V ihU ihV =>
    obtain ⟨u⟩ := spinAddress_nonempty U
    obtain ⟨v⟩ := spinAddress_nonempty V
    exact ⟨h (.inl u) (.inr v),ihU (fun a b => h (.inl a) (.inl b)),
      ihV (fun a b => h (.inr a) (.inr b))⟩

private theorem rowSpinKernel_eq_at_commonStart {m d : ℕ} (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock nextClock : ℕ → Level)
    (h0 : clock 0 = 1) (hn0 : nextClock 0 = 1)
    (hc : Antitone clock) (hn : Antitone nextClock) (hF : ForkTimesFixed clock nextClock U)
    (t : Level) (ht : t ≤ clock d) (ht' : t ≤ nextClock d) :
    rowSpinKernel R clock (rowScheduleKernel R clock) U ∘ₖ rowFieldEndpointV3 R t (clock d) =
      rowSpinKernel R nextClock (rowScheduleKernel R nextClock) U ∘ₖ
        rowFieldEndpointV3 R t (nextClock d) := by
  let e := rowScheduleKernel R clock
  let e' := rowScheduleKernel R nextClock
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR clock hc
  have he' := Subdivision.rowScheduleKernel_markov_admissible R hR nextClock hn
  induction U generalizing t with
  | leaf =>
    rw [rowSpinKernel_leaf,rowSpinKernel_leaf,h0,hn0]
  | @advance d U ih =>
    rw [rowSpinKernel_advance R clock e he,rowSpinKernel_advance R nextClock e' he',
      Kernel.comp_assoc,Kernel.comp_assoc]
    change rowSpinKernel R clock e U ∘ₖ (rowFieldEndpointV3 R (clock (d+1)) (clock d) ∘ₖ
        rowFieldEndpointV3 R t (clock (d+1))) =
      rowSpinKernel R nextClock e' U ∘ₖ (rowFieldEndpointV3 R (nextClock (d+1)) (nextClock d) ∘ₖ
        rowFieldEndpointV3 R t (nextClock (d+1)))
    rw [rowFieldEndpointV3_comp R hR _ _ _ ht (hc (Nat.le_succ d)),
      rowFieldEndpointV3_comp R hR _ _ _ ht' (hn (Nat.le_succ d))]
    exact ih hF t (ht.trans (hc (Nat.le_succ d))) (ht'.trans (hn (Nat.le_succ d)))
  | @fork d U V ihU ihV =>
    obtain ⟨hLevel,hU,hV⟩ := hF
    have hEqU := ihU hU (clock d) le_rfl hLevel.le
    have hEqV := ihV hV (clock d) le_rfl hLevel.le
    rw [← hLevel,rowFieldEndpointV3_self R hR,Kernel.comp_id,Kernel.comp_id] at hEqU hEqV
    rw [rowSpinKernel_fork R clock e he,rowSpinKernel_fork R nextClock e' he',hEqU,hEqV,hLevel]

theorem terminalKernel_transport {m d : ℕ} (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock nextClock : ℕ → Level)
    (h0 : clock 0 = 1) (hn0 : nextClock 0 = 1)
    (hc : Antitone clock) (hn : Antitone nextClock) (hF : ForkTimesFixed clock nextClock U)
    (hab : clock d ≤ nextClock d) :
    terminalKernel R clock U =
      terminalKernel R nextClock U ∘ₖ rowFieldEndpointV3 R (clock d) (nextClock d) := by
  have h := rowSpinKernel_eq_at_commonStart U R hR clock nextClock h0 hn0 hc hn hF
    (clock d) le_rfl hab
  rw [rowFieldEndpointV3_self R hR,Kernel.comp_id] at h
  rw [terminalKernel_eq_rowSpinKernel R hR clock hc,
    terminalKernel_eq_rowSpinKernel R hR nextClock hn,h,Kernel.map_comp]

theorem terminalKernel_transport_integral {m d : ℕ} {S : Type} (U : FiniteTerminalGenealogy d)
    (R : CascadeRow m) (hR : AdmissibleRow R) (clock nextClock : ℕ → Level)
    (h0 : clock 0 = 1) (hn0 : nextClock 0 = 1)
    (hc : Antitone clock) (hn : Antitone nextClock) (hF : ForkTimesFixed clock nextClock U)
    (hab : clock d ≤ nextClock d)
    (F : S → (SpinAddress U → Configuration m) → ℝ)
    (hFint : ∀ s x, Integrable (F s)
      ((terminalKernel R nextClock U ∘ₖ rowFieldEndpointV3 R (clock d) (nextClock d)) x))
    (s : S) (x : RowEntrance m) :
    (∫ v, F s v ∂terminalKernel R clock U x) =
      ∫ y, (∫ v, F s v ∂terminalKernel R nextClock U y)
        ∂rowFieldEndpointV3 R (clock d) (nextClock d) x := by
  let _ := terminalKernel_markov R hR nextClock hn U
  let _ := nativeEndpoint_markov R hR _ _ hab
  rw [terminalKernel_transport U R hR clock nextClock h0 hn0 hc hn hF hab]
  exact Kernel.integral_comp (hFint s x)

end SKUpper.Route.NativeCut
