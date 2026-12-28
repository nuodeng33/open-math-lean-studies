module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem column3 : (chartList (inputJet box)).map (fun a=>a.slope 3) =
    List.ofFn (fun k : Fin 33 => ji k 3) := by decide +kernel
theorem slope3 : rowBound (errI (fun k j=>I.point (r k j)) ji 3) ≤ lb := by decide +kernel
theorem residual3 : (dotI (fun j=>I.point (r 3 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row3 : rowBound (fun j=>I.point (r 3 j)) ≤ rb := by decide +kernel

theorem column7 : (chartList (inputJet box)).map (fun a=>a.slope 7) =
    List.ofFn (fun k : Fin 33 => ji k 7) := by decide +kernel
theorem slope7 : rowBound (errI (fun k j=>I.point (r k j)) ji 7) ≤ lb := by decide +kernel
theorem residual7 : (dotI (fun j=>I.point (r 7 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row7 : rowBound (fun j=>I.point (r 7 j)) ≤ rb := by decide +kernel

theorem column11 : (chartList (inputJet box)).map (fun a=>a.slope 11) =
    List.ofFn (fun k : Fin 33 => ji k 11) := by decide +kernel
theorem slope11 : rowBound (errI (fun k j=>I.point (r k j)) ji 11) ≤ lb := by decide +kernel
theorem residual11 : (dotI (fun j=>I.point (r 11 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row11 : rowBound (fun j=>I.point (r 11 j)) ≤ rb := by decide +kernel

theorem column15 : (chartList (inputJet box)).map (fun a=>a.slope 15) =
    List.ofFn (fun k : Fin 33 => ji k 15) := by decide +kernel
theorem slope15 : rowBound (errI (fun k j=>I.point (r k j)) ji 15) ≤ lb := by decide +kernel
theorem residual15 : (dotI (fun j=>I.point (r 15 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row15 : rowBound (fun j=>I.point (r 15 j)) ≤ rb := by decide +kernel

theorem column19 : (chartList (inputJet box)).map (fun a=>a.slope 19) =
    List.ofFn (fun k : Fin 33 => ji k 19) := by decide +kernel
theorem slope19 : rowBound (errI (fun k j=>I.point (r k j)) ji 19) ≤ lb := by decide +kernel
theorem residual19 : (dotI (fun j=>I.point (r 19 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row19 : rowBound (fun j=>I.point (r 19 j)) ≤ rb := by decide +kernel

theorem column23 : (chartList (inputJet box)).map (fun a=>a.slope 23) =
    List.ofFn (fun k : Fin 33 => ji k 23) := by decide +kernel
theorem slope23 : rowBound (errI (fun k j=>I.point (r k j)) ji 23) ≤ lb := by decide +kernel
theorem residual23 : (dotI (fun j=>I.point (r 23 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row23 : rowBound (fun j=>I.point (r 23 j)) ≤ rb := by decide +kernel

theorem column27 : (chartList (inputJet box)).map (fun a=>a.slope 27) =
    List.ofFn (fun k : Fin 33 => ji k 27) := by decide +kernel
theorem slope27 : rowBound (errI (fun k j=>I.point (r k j)) ji 27) ≤ lb := by decide +kernel
theorem residual27 : (dotI (fun j=>I.point (r 27 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row27 : rowBound (fun j=>I.point (r 27 j)) ≤ rb := by decide +kernel

theorem column31 : (chartList (inputJet box)).map (fun a=>a.slope 31) =
    List.ofFn (fun k : Fin 33 => ji k 31) := by decide +kernel
theorem slope31 : rowBound (errI (fun k j=>I.point (r k j)) ji 31) ≤ lb := by decide +kernel
theorem residual31 : (dotI (fun j=>I.point (r 31 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row31 : rowBound (fun j=>I.point (r 31 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert
