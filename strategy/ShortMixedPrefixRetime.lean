module
public import ShortMixedPrefixTrim
public import KScalarSymbolicSlot

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape
variable {X : Type}

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem Spine.retime_labels (S : Spine X) (φ : ClockLevel → ClockLevel) :
    (S.retimeClocks φ).labels=S.labels := by
  induction S with
  | hole => rfl
  | fork p L S R ih => simp only [Spine.retimeClocks,Spine.labels,CompactForest.retime_labels,ih]

theorem Spine.trimSide_retime (S : Spine X) (keep : X → Prop) (φ : ClockLevel → ClockLevel) :
    (S.retimeClocks φ).trimSide keep=(S.trimSide keep).retimeClocks φ := by
  induction S with
  | hole => rfl
  | fork p L S R ih =>
    rw [Spine.retimeClocks,Spine.trimSide,Spine.trimSide,CompactForest.retime_trim,CompactForest.retime_trim,ih]
    generalize L.trimKeep keep=A
    generalize R.trimKeep keep=B
    cases A <;> cases B <;> simp [CompactForest.retimeClocks,Spine.retimeClocks]

namespace Sites

open MarkedNames Thermal
variable {O : Type}

theorem rawPrefixRead_retime_of_trim (D : Trial) (ht : 0<D.ρ) (S : Spine (Name O))
    (G : (O → Configuration D.N) → ℝ) (R : Finset O)
    (hG : ∀ f g, (∀ o∈R,f o=g o) → G f=G g) (hR : ∀ o∈R,Sum.inl o∈S.labels)
    (hN : S.labels.Nodup) (keep : Name O → Prop) (hK : ∀ o∈R,keep (.inl o))
    (φ ψ : ClockLevel → ClockLevel) (hφ : (S.retimeClocks φ).sideOrdered) (hψ : (S.retimeClocks ψ).sideOrdered)
    {J : Set ClockLevel} (hEq : ∀ q∉J,φ q=ψ q) (hAvoid : (S.trimSide keep).avoidsWindow J) :
    rawPrefixRead D (S.retimeClocks φ) G=ᵐ[Path.law D] rawPrefixRead D (S.retimeClocks ψ) G := by
  have hφ' := rawPrefixRead_trim D ht (S.retimeClocks φ) hφ G R hG
    (by simpa only [S.retime_labels] using hR) (by simpa only [S.retime_labels] using hN) keep hK
  have hψ' := rawPrefixRead_trim D ht (S.retimeClocks ψ) hψ G R hG
    (by simpa only [S.retime_labels] using hR) (by simpa only [S.retime_labels] using hN) keep hK
  rw [Spine.trimSide_retime,(S.trimSide keep).retime_congr_of_avoidsWindow φ ψ hEq hAvoid] at hφ'
  rw [Spine.trimSide_retime] at hψ'
  exact hφ'.trans hψ'.symm

end Sites

end
end SKSharp.Heat
