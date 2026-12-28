module
public import SX.Mid.Statements.Trial

@[expose] public section

open Filter SKUpper

namespace SKSharp
noncomputable section

theorem midNative_of_parts (physical : MidPhysicalStatement)
    (release : MidReleaseStatement) (scales : MidScalesStatement) : MidNativeStatement := by
  intro β hβ K
  obtain ⟨Creg, hreg, hphysical⟩ := physical β hβ K
  obtain ⟨C, hC, hbudget, hcut⟩ := release β hβ K
  refine ⟨Creg, C, hreg, hC, ?_⟩
  filter_upwards [hcut, scales] with n hc hs
  intro D hN hDB hFive hLate
  subst n
  obtain ⟨hlog, hbands⟩ := hs D rfl hLate
  refine ⟨hphysical D hDB hFive, hbudget D hDB hFive, hlog, ?_⟩
  intro A i hi
  have hv := hbands i hi
  exact ⟨hv, hc D rfl hDB hFive i hv.1⟩

end
end SKSharp
