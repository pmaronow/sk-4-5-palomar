module
public import SKUpper.Statements.III.ReservedClassFourV2

@[expose] public section
namespace SKUpper

theorem ReservedExteriorDomain.toV2 {D K tag i π C G}
    (h : ReservedExteriorDomain D K tag i π C G) :
    ReservedExteriorDomainV2 D K tag i π C G := by
  obtain ⟨hTrial, hTime, hBand, hPositive, hMass, hSupport, hPair, hVariation⟩ := h
  exact ⟨hTrial, hTime, hBand, hPositive, hMass, hSupport,
    fun c hc => Marked.PairedExteriorDomain.toV2 (hPair c hc), hVariation⟩

theorem reservedClassFour_of_v2 :
    ReservedGroupsClassFourPrivateForkV2Statement →
    ReservedGroupsClassFourPrivateForkStatement := by
  intro price β C G P hβ hC hG hP
  obtain ⟨A, k, hA, hk, hPrice⟩ := price β C G P hβ hC hG hP
  exact ⟨A, k, hA, hk, fun D K tag i π a hTemperature hDomain ha =>
    hPrice D K tag i π a hTemperature hDomain.toV2 ha⟩

end SKUpper
