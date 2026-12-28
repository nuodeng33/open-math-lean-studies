module
public import NineTable1
public import NineCheck

@[expose] public section
namespace MultiplicationBudget.Nine.Witness1
open _root_.MultiplicationBudget.Nine.Dyadic
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

theorem slope0 : ∀ j, (enclosure centre 0).slope j = secants 0 j := by decide +kernel
theorem centre0 : centreValue centre 0 = valuesAtCentre 0 := by decide +kernel
theorem err0 : rowBound (errI (preI preconditioner) secants 0) ≤ 2^511 := by decide +kernel
theorem disp0 : (dotI (preI preconditioner 0) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec0 : rowBound (preI preconditioner 0) ≤ 2^620 := by decide +kernel

theorem slope4 : ∀ j, (enclosure centre 4).slope j = secants 4 j := by decide +kernel
theorem centre4 : centreValue centre 4 = valuesAtCentre 4 := by decide +kernel
theorem err4 : rowBound (errI (preI preconditioner) secants 4) ≤ 2^511 := by decide +kernel
theorem disp4 : (dotI (preI preconditioner 4) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec4 : rowBound (preI preconditioner 4) ≤ 2^620 := by decide +kernel

theorem slope7 : ∀ j, (enclosure centre 7).slope j = secants 7 j := by decide +kernel
theorem centre7 : centreValue centre 7 = valuesAtCentre 7 := by decide +kernel
theorem err7 : rowBound (errI (preI preconditioner) secants 7) ≤ 2^511 := by decide +kernel
theorem disp7 : (dotI (preI preconditioner 7) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec7 : rowBound (preI preconditioner 7) ≤ 2^620 := by decide +kernel

theorem slope9 : ∀ j, (enclosure centre 9).slope j = secants 9 j := by decide +kernel
theorem centre9 : centreValue centre 9 = valuesAtCentre 9 := by decide +kernel
theorem err9 : rowBound (errI (preI preconditioner) secants 9) ≤ 2^511 := by decide +kernel
theorem disp9 : (dotI (preI preconditioner 9) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec9 : rowBound (preI preconditioner 9) ≤ 2^620 := by decide +kernel

theorem slope11 : ∀ j, (enclosure centre 11).slope j = secants 11 j := by decide +kernel
theorem centre11 : centreValue centre 11 = valuesAtCentre 11 := by decide +kernel
theorem err11 : rowBound (errI (preI preconditioner) secants 11) ≤ 2^511 := by decide +kernel
theorem disp11 : (dotI (preI preconditioner 11) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec11 : rowBound (preI preconditioner 11) ≤ 2^620 := by decide +kernel

theorem slope12 : ∀ j, (enclosure centre 12).slope j = secants 12 j := by decide +kernel
theorem centre12 : centreValue centre 12 = valuesAtCentre 12 := by decide +kernel
theorem err12 : rowBound (errI (preI preconditioner) secants 12) ≤ 2^511 := by decide +kernel
theorem disp12 : (dotI (preI preconditioner 12) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec12 : rowBound (preI preconditioner 12) ≤ 2^620 := by decide +kernel

theorem slope28 : ∀ j, (enclosure centre 28).slope j = secants 28 j := by decide +kernel
theorem centre28 : centreValue centre 28 = valuesAtCentre 28 := by decide +kernel
theorem err28 : rowBound (errI (preI preconditioner) secants 28) ≤ 2^511 := by decide +kernel
theorem disp28 : (dotI (preI preconditioner 28) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec28 : rowBound (preI preconditioner 28) ≤ 2^620 := by decide +kernel

end MultiplicationBudget.Nine.Witness1
