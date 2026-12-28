module
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2

@[expose] public section
noncomputable section

namespace SKUpper

structure ProtectedReuseChoiceV2 (D : Trial) (p q : Level) where
  strict : protectedAppendsChoice D p q
  tied : protectedAppendsChoice D q q
  collapse : ExteriorCollapse p q strict.val.base tied.val.base
  keepsOriginal : ∀ i, collapse.spin i = i

def protectedReuseFamilyV2 (D : Trial) (source : SourceChoices D)
    (realized : RealizedSourceChoices D source) (p q : Level)
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) : ProtectedReuseChoiceV2 D p q :=
  Classical.choice (by
    obtain ⟨A, B, C, hC⟩ := Marked.strictTiedProtectedChoicesV2 D hq hqp hp source realized
    exact ⟨⟨A, B, C, hC⟩⟩)

namespace ProtectedReuseChoiceV2

def crossing {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q)
    (second : Bool) : ℝ :=
  let pay := if second then secondCrossingReuseWith D p q else firstCrossingReuseWith D p q
  pay A.tied.val - pay A.strict.val

def fusion {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q) : ℝ :=
  offStripReuseWith D p q A.tied.val (rawReuseMoment D q A.tied.val) -
    offStripReuseWith D p q A.strict.val (collapsedReuseMoment D p q A.strict.val)

def matched {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q) : ℝ :=
  offStripReuseWith D p q A.strict.val (fun u v =>
    collapsedReuseMoment D p q A.strict.val u v - rawReuseMoment D q A.strict.val u v)

end ProtectedReuseChoiceV2
end SKUpper
