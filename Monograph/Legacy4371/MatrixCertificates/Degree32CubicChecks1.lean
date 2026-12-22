module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem column1 : (chartList (inputJet box)).map (fun a=>a.slope 1) =
    List.ofFn (fun k : Fin 33 => ji k 1) := by decide +kernel
theorem slope1 : rowBound (errI (fun k j=>I.point (r k j)) ji 1) ≤ lb := by decide +kernel
theorem residual1 : (dotI (fun j=>I.point (r 1 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row1 : rowBound (fun j=>I.point (r 1 j)) ≤ rb := by decide +kernel

theorem column5 : (chartList (inputJet box)).map (fun a=>a.slope 5) =
    List.ofFn (fun k : Fin 33 => ji k 5) := by decide +kernel
theorem slope5 : rowBound (errI (fun k j=>I.point (r k j)) ji 5) ≤ lb := by decide +kernel
theorem residual5 : (dotI (fun j=>I.point (r 5 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row5 : rowBound (fun j=>I.point (r 5 j)) ≤ rb := by decide +kernel

theorem column9 : (chartList (inputJet box)).map (fun a=>a.slope 9) =
    List.ofFn (fun k : Fin 33 => ji k 9) := by decide +kernel
theorem slope9 : rowBound (errI (fun k j=>I.point (r k j)) ji 9) ≤ lb := by decide +kernel
theorem residual9 : (dotI (fun j=>I.point (r 9 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row9 : rowBound (fun j=>I.point (r 9 j)) ≤ rb := by decide +kernel

theorem column13 : (chartList (inputJet box)).map (fun a=>a.slope 13) =
    List.ofFn (fun k : Fin 33 => ji k 13) := by decide +kernel
theorem slope13 : rowBound (errI (fun k j=>I.point (r k j)) ji 13) ≤ lb := by decide +kernel
theorem residual13 : (dotI (fun j=>I.point (r 13 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row13 : rowBound (fun j=>I.point (r 13 j)) ≤ rb := by decide +kernel

theorem column17 : (chartList (inputJet box)).map (fun a=>a.slope 17) =
    List.ofFn (fun k : Fin 33 => ji k 17) := by decide +kernel
theorem slope17 : rowBound (errI (fun k j=>I.point (r k j)) ji 17) ≤ lb := by decide +kernel
theorem residual17 : (dotI (fun j=>I.point (r 17 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row17 : rowBound (fun j=>I.point (r 17 j)) ≤ rb := by decide +kernel

theorem column21 : (chartList (inputJet box)).map (fun a=>a.slope 21) =
    List.ofFn (fun k : Fin 33 => ji k 21) := by decide +kernel
theorem slope21 : rowBound (errI (fun k j=>I.point (r k j)) ji 21) ≤ lb := by decide +kernel
theorem residual21 : (dotI (fun j=>I.point (r 21 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row21 : rowBound (fun j=>I.point (r 21 j)) ≤ rb := by decide +kernel

theorem column25 : (chartList (inputJet box)).map (fun a=>a.slope 25) =
    List.ofFn (fun k : Fin 33 => ji k 25) := by decide +kernel
theorem slope25 : rowBound (errI (fun k j=>I.point (r k j)) ji 25) ≤ lb := by decide +kernel
theorem residual25 : (dotI (fun j=>I.point (r 25 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row25 : rowBound (fun j=>I.point (r 25 j)) ≤ rb := by decide +kernel

theorem column29 : (chartList (inputJet box)).map (fun a=>a.slope 29) =
    List.ofFn (fun k : Fin 33 => ji k 29) := by decide +kernel
theorem slope29 : rowBound (errI (fun k j=>I.point (r k j)) ji 29) ≤ lb := by decide +kernel
theorem residual29 : (dotI (fun j=>I.point (r 29 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row29 : rowBound (fun j=>I.point (r 29 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert
