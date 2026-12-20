module
public import GridBatch0
public import GridBatch1536
public import GridBatch3072
public import GridBatch4608
public import GridBatch6144
public import GridBatch7680
public import GridBatch9216
public import GridBatch10752
public import GridBatch12288
public import GridBatch13824
public import GridBatch15360
public import GridBatch16896
public import GridBatch18432
public import GridBatch19968
@[expose] public section

/-! Certified sum over all six faces. -/
namespace MAIS.CoinLine.Mixed.Geometry.Grid

private theorem sumPart0 : Budget 0 8799 2966806347825 :=
  Budget.join (mid := 5933) (a := 1773641498741) (b := 1193164849084) (by decide) (by decide) Batch0.verified Batch1536.verified

private theorem sumPart1 : Budget 8799 17106 1707324926305 :=
  Budget.join (mid := 12019) (a := 1440089809074) (b := 267235117231) (by decide) (by decide) Batch3072.verified Batch4608.verified

private theorem sumPart2 : Budget 17106 22991 4213461067710 :=
  Budget.join (mid := 20580) (a := 2119752954511) (b := 2093708113199) (by decide) (by decide) Batch6144.verified Batch7680.verified

private theorem sumPart3 : Budget 22991 28298 1469417046554 :=
  Budget.join (mid := 25030) (a := 992643497882) (b := 476773548672) (by decide) (by decide) Batch9216.verified Batch10752.verified

private theorem sumPart4 : Budget 28298 36860 2002742614212 :=
  Budget.join (mid := 31922) (a := 311545572706) (b := 1691197041506) (by decide) (by decide) Batch12288.verified Batch13824.verified

private theorem sumPart5 : Budget 36860 43701 2504749606540 :=
  Budget.join (mid := 40550) (a := 2046982350020) (b := 457767256520) (by decide) (by decide) Batch15360.verified Batch16896.verified

private theorem sumPart6 : Budget 43701 49152 374478399823 :=
  Budget.join (mid := 47173) (a := 316792989956) (b := 57685409867) (by decide) (by decide) Batch18432.verified Batch19968.verified

private theorem sumPart7 : Budget 0 17106 4674131274130 :=
  Budget.join (mid := 8799) (a := 2966806347825) (b := 1707324926305) (by decide) (by decide) sumPart0 sumPart1

private theorem sumPart8 : Budget 17106 28298 5682878114264 :=
  Budget.join (mid := 22991) (a := 4213461067710) (b := 1469417046554) (by decide) (by decide) sumPart2 sumPart3

private theorem sumPart9 : Budget 28298 43701 4507492220752 :=
  Budget.join (mid := 36860) (a := 2002742614212) (b := 2504749606540) (by decide) (by decide) sumPart4 sumPart5

private theorem sumPart10 : Budget 0 28298 10357009388394 :=
  Budget.join (mid := 17106) (a := 4674131274130) (b := 5682878114264) (by decide) (by decide) sumPart7 sumPart8

private theorem sumPart11 : Budget 28298 49152 4881970620575 :=
  Budget.join (mid := 43701) (a := 4507492220752) (b := 374478399823) (by decide) (by decide) sumPart9 sumPart6

private theorem sumPart12 : Budget 0 49152 15238980008969 :=
  Budget.join (mid := 28298) (a := 10357009388394) (b := 4881970620575) (by decide) (by decide) sumPart10 sumPart11

theorem grid_budget : Budget 0 49152 15238980008969 := sumPart12

#print axioms grid_budget
end MAIS.CoinLine.Mixed.Geometry.Grid
