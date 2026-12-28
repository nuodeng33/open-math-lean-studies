module
public import NineTable4
public import NineCheck

@[expose] public section
namespace MultiplicationBudget.Nine.Witness4
open _root_.MultiplicationBudget.Nine.Dyadic
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1024

theorem slope2 : ∀ j, (enclosure centre 2).slope j = secants 2 j := by decide +kernel
theorem centre2 : centreValue centre 2 = valuesAtCentre 2 := by decide +kernel
theorem err2 : rowBound (errI (preI preconditioner) secants 2) ≤ 2^511 := by decide +kernel
theorem disp2 : (dotI (preI preconditioner 2) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec2 : rowBound (preI preconditioner 2) ≤ 2^620 := by decide +kernel

theorem slope5 : ∀ j, (enclosure centre 5).slope j = secants 5 j := by decide +kernel
theorem centre5 : centreValue centre 5 = valuesAtCentre 5 := by decide +kernel
theorem err5 : rowBound (errI (preI preconditioner) secants 5) ≤ 2^511 := by decide +kernel
theorem disp5 : (dotI (preI preconditioner 5) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec5 : rowBound (preI preconditioner 5) ≤ 2^620 := by decide +kernel

theorem slope6 : ∀ j, (enclosure centre 6).slope j = secants 6 j := by decide +kernel
theorem centre6 : centreValue centre 6 = valuesAtCentre 6 := by decide +kernel
theorem err6 : rowBound (errI (preI preconditioner) secants 6) ≤ 2^511 := by decide +kernel
theorem disp6 : (dotI (preI preconditioner 6) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec6 : rowBound (preI preconditioner 6) ≤ 2^620 := by decide +kernel

theorem slope10 : ∀ j, (enclosure centre 10).slope j = secants 10 j := by decide +kernel
theorem centre10 : centreValue centre 10 = valuesAtCentre 10 := by decide +kernel
theorem err10 : rowBound (errI (preI preconditioner) secants 10) ≤ 2^511 := by decide +kernel
theorem disp10 : (dotI (preI preconditioner 10) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec10 : rowBound (preI preconditioner 10) ≤ 2^620 := by decide +kernel

theorem slope13 : ∀ j, (enclosure centre 13).slope j = secants 13 j := by decide +kernel
theorem centre13 : centreValue centre 13 = valuesAtCentre 13 := by decide +kernel
theorem err13 : rowBound (errI (preI preconditioner) secants 13) ≤ 2^511 := by decide +kernel
theorem disp13 : (dotI (preI preconditioner 13) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec13 : rowBound (preI preconditioner 13) ≤ 2^620 := by decide +kernel

theorem slope20 : ∀ j, (enclosure centre 20).slope j = secants 20 j := by decide +kernel
theorem centre20 : centreValue centre 20 = valuesAtCentre 20 := by decide +kernel
theorem err20 : rowBound (errI (preI preconditioner) secants 20) ≤ 2^511 := by decide +kernel
theorem disp20 : (dotI (preI preconditioner 20) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec20 : rowBound (preI preconditioner 20) ≤ 2^620 := by decide +kernel

theorem slope24 : ∀ j, (enclosure centre 24).slope j = secants 24 j := by decide +kernel
theorem centre24 : centreValue centre 24 = valuesAtCentre 24 := by decide +kernel
theorem err24 : rowBound (errI (preI preconditioner) secants 24) ≤ 2^511 := by decide +kernel
theorem disp24 : (dotI (preI preconditioner 24) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec24 : rowBound (preI preconditioner 24) ≤ 2^620 := by decide +kernel

theorem slope30 : ∀ j, (enclosure centre 30).slope j = secants 30 j := by decide +kernel
theorem centre30 : centreValue centre 30 = valuesAtCentre 30 := by decide +kernel
theorem err30 : rowBound (errI (preI preconditioner) secants 30) ≤ 2^511 := by decide +kernel
theorem disp30 : (dotI (preI preconditioner 30) (residual valuesAtCentre)).bound ≤ 2^284 := by decide +kernel
theorem prec30 : rowBound (preI preconditioner 30) ≤ 2^620 := by decide +kernel

end MultiplicationBudget.Nine.Witness4
