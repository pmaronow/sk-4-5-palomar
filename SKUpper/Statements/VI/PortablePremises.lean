module

public import SKPortable.Ledger
public import SKPortable.Quantiles
public import SKPortable.RankSlices

@[expose] public section

namespace SKUpper.VI.Portable

def ShellAllowanceSumStatement : Prop := SKPortable.ShellAllowanceSumStatement
def MiddleReserveMassStatement : Prop := SKPortable.MiddleReserveMassStatement
def EndWindowCutterStatement : Prop := SKPortable.EndWindowCutterStatement
def RectangleParityScheduleStatement : Prop := SKPortable.RectangleParityScheduleStatement
def SublinearAbsorptionStatement : Prop := SKPortable.SublinearAbsorptionStatement
def StableMultiplierPowersStatement : Prop := SKPortable.StableMultiplierPowersStatement
def LinearAbsorptionStatement : Prop := SKPortable.LinearAbsorptionStatement
def StableCostPowersStatement : Prop := SKPortable.StableCostPowersStatement
def HardOverflowPowersStatement : Prop := SKPortable.HardOverflowPowersStatement

end SKUpper.VI.Portable
