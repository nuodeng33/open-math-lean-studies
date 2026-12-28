module
public import NineTable3
public import NineCheck

@[expose] public section
namespace MultiplicationBudget.Nine.Witness3
open _root_.MultiplicationBudget.Nine.Dyadic
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

theorem slope3 : ∀ j, (enclosure centre 3).slope j = secants 3 j := by decide +kernel
theorem centre3 : centreValue centre 3 = valuesAtCentre 3 := by decide +kernel
theorem err3 : rowBound (errI (preI preconditioner) secants 3) ≤ 2^511 := by decide +kernel
theorem disp3 : (dotI (preI preconditioner 3) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec3 : rowBound (preI preconditioner 3) ≤ 2^620 := by decide +kernel

theorem slope8 : ∀ j, (enclosure centre 8).slope j = secants 8 j := by decide +kernel
theorem centre8 : centreValue centre 8 = valuesAtCentre 8 := by decide +kernel
theorem err8 : rowBound (errI (preI preconditioner) secants 8) ≤ 2^511 := by decide +kernel
theorem disp8 : (dotI (preI preconditioner 8) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec8 : rowBound (preI preconditioner 8) ≤ 2^620 := by decide +kernel

theorem slope14 : ∀ j, (enclosure centre 14).slope j = secants 14 j := by decide +kernel
theorem centre14 : centreValue centre 14 = valuesAtCentre 14 := by decide +kernel
theorem err14 : rowBound (errI (preI preconditioner) secants 14) ≤ 2^511 := by decide +kernel
theorem disp14 : (dotI (preI preconditioner 14) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec14 : rowBound (preI preconditioner 14) ≤ 2^620 := by decide +kernel

theorem slope19 : ∀ j, (enclosure centre 19).slope j = secants 19 j := by decide +kernel
theorem centre19 : centreValue centre 19 = valuesAtCentre 19 := by decide +kernel
theorem err19 : rowBound (errI (preI preconditioner) secants 19) ≤ 2^511 := by decide +kernel
theorem disp19 : (dotI (preI preconditioner 19) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec19 : rowBound (preI preconditioner 19) ≤ 2^620 := by decide +kernel

theorem slope22 : ∀ j, (enclosure centre 22).slope j = secants 22 j := by decide +kernel
theorem centre22 : centreValue centre 22 = valuesAtCentre 22 := by decide +kernel
theorem err22 : rowBound (errI (preI preconditioner) secants 22) ≤ 2^511 := by decide +kernel
theorem disp22 : (dotI (preI preconditioner 22) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec22 : rowBound (preI preconditioner 22) ≤ 2^620 := by decide +kernel

theorem slope23 : ∀ j, (enclosure centre 23).slope j = secants 23 j := by decide +kernel
theorem centre23 : centreValue centre 23 = valuesAtCentre 23 := by decide +kernel
theorem err23 : rowBound (errI (preI preconditioner) secants 23) ≤ 2^511 := by decide +kernel
theorem disp23 : (dotI (preI preconditioner 23) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec23 : rowBound (preI preconditioner 23) ≤ 2^620 := by decide +kernel

theorem slope29 : ∀ j, (enclosure centre 29).slope j = secants 29 j := by decide +kernel
theorem centre29 : centreValue centre 29 = valuesAtCentre 29 := by decide +kernel
theorem err29 : rowBound (errI (preI preconditioner) secants 29) ≤ 2^511 := by decide +kernel
theorem disp29 : (dotI (preI preconditioner 29) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec29 : rowBound (preI preconditioner 29) ≤ 2^620 := by decide +kernel

end MultiplicationBudget.Nine.Witness3
