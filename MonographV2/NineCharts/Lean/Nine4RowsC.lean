module
public import NineTable4
public import NineCheck

@[expose] public section
namespace MultiplicationBudget.Nine.Witness4
open _root_.MultiplicationBudget.Nine.Dyadic
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

theorem slope1 : ∀ j, (enclosure centre 1).slope j = secants 1 j := by decide +kernel
theorem centre1 : centreValue centre 1 = valuesAtCentre 1 := by decide +kernel
theorem err1 : rowBound (errI (preI preconditioner) secants 1) ≤ 2^511 := by decide +kernel
theorem disp1 : (dotI (preI preconditioner 1) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec1 : rowBound (preI preconditioner 1) ≤ 2^620 := by decide +kernel

theorem slope15 : ∀ j, (enclosure centre 15).slope j = secants 15 j := by decide +kernel
theorem centre15 : centreValue centre 15 = valuesAtCentre 15 := by decide +kernel
theorem err15 : rowBound (errI (preI preconditioner) secants 15) ≤ 2^511 := by decide +kernel
theorem disp15 : (dotI (preI preconditioner 15) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec15 : rowBound (preI preconditioner 15) ≤ 2^620 := by decide +kernel

theorem slope16 : ∀ j, (enclosure centre 16).slope j = secants 16 j := by decide +kernel
theorem centre16 : centreValue centre 16 = valuesAtCentre 16 := by decide +kernel
theorem err16 : rowBound (errI (preI preconditioner) secants 16) ≤ 2^511 := by decide +kernel
theorem disp16 : (dotI (preI preconditioner 16) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec16 : rowBound (preI preconditioner 16) ≤ 2^620 := by decide +kernel

theorem slope17 : ∀ j, (enclosure centre 17).slope j = secants 17 j := by decide +kernel
theorem centre17 : centreValue centre 17 = valuesAtCentre 17 := by decide +kernel
theorem err17 : rowBound (errI (preI preconditioner) secants 17) ≤ 2^511 := by decide +kernel
theorem disp17 : (dotI (preI preconditioner 17) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec17 : rowBound (preI preconditioner 17) ≤ 2^620 := by decide +kernel

theorem slope18 : ∀ j, (enclosure centre 18).slope j = secants 18 j := by decide +kernel
theorem centre18 : centreValue centre 18 = valuesAtCentre 18 := by decide +kernel
theorem err18 : rowBound (errI (preI preconditioner) secants 18) ≤ 2^511 := by decide +kernel
theorem disp18 : (dotI (preI preconditioner 18) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec18 : rowBound (preI preconditioner 18) ≤ 2^620 := by decide +kernel

theorem slope21 : ∀ j, (enclosure centre 21).slope j = secants 21 j := by decide +kernel
theorem centre21 : centreValue centre 21 = valuesAtCentre 21 := by decide +kernel
theorem err21 : rowBound (errI (preI preconditioner) secants 21) ≤ 2^511 := by decide +kernel
theorem disp21 : (dotI (preI preconditioner 21) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec21 : rowBound (preI preconditioner 21) ≤ 2^620 := by decide +kernel

theorem slope25 : ∀ j, (enclosure centre 25).slope j = secants 25 j := by decide +kernel
theorem centre25 : centreValue centre 25 = valuesAtCentre 25 := by decide +kernel
theorem err25 : rowBound (errI (preI preconditioner) secants 25) ≤ 2^511 := by decide +kernel
theorem disp25 : (dotI (preI preconditioner 25) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec25 : rowBound (preI preconditioner 25) ≤ 2^620 := by decide +kernel

theorem slope26 : ∀ j, (enclosure centre 26).slope j = secants 26 j := by decide +kernel
theorem centre26 : centreValue centre 26 = valuesAtCentre 26 := by decide +kernel
theorem err26 : rowBound (errI (preI preconditioner) secants 26) ≤ 2^511 := by decide +kernel
theorem disp26 : (dotI (preI preconditioner 26) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec26 : rowBound (preI preconditioner 26) ≤ 2^620 := by decide +kernel

theorem slope27 : ∀ j, (enclosure centre 27).slope j = secants 27 j := by decide +kernel
theorem centre27 : centreValue centre 27 = valuesAtCentre 27 := by decide +kernel
theorem err27 : rowBound (errI (preI preconditioner) secants 27) ≤ 2^511 := by decide +kernel
theorem disp27 : (dotI (preI preconditioner 27) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec27 : rowBound (preI preconditioner 27) ≤ 2^620 := by decide +kernel

end MultiplicationBudget.Nine.Witness4
