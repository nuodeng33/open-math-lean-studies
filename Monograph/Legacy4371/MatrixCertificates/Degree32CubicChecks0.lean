module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem centerList : chartList (cp box) = List.ofFn fc := by decide +kernel

theorem column0 : (chartList (inputJet box)).map (fun a=>a.slope 0) =
    List.ofFn (fun k : Fin 33 => ji k 0) := by decide +kernel
theorem slope0 : rowBound (errI (fun k j=>I.point (r k j)) ji 0) ≤ lb := by decide +kernel
theorem residual0 : (dotI (fun j=>I.point (r 0 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row0 : rowBound (fun j=>I.point (r 0 j)) ≤ rb := by decide +kernel

theorem column4 : (chartList (inputJet box)).map (fun a=>a.slope 4) =
    List.ofFn (fun k : Fin 33 => ji k 4) := by decide +kernel
theorem slope4 : rowBound (errI (fun k j=>I.point (r k j)) ji 4) ≤ lb := by decide +kernel
theorem residual4 : (dotI (fun j=>I.point (r 4 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row4 : rowBound (fun j=>I.point (r 4 j)) ≤ rb := by decide +kernel

theorem column8 : (chartList (inputJet box)).map (fun a=>a.slope 8) =
    List.ofFn (fun k : Fin 33 => ji k 8) := by decide +kernel
theorem slope8 : rowBound (errI (fun k j=>I.point (r k j)) ji 8) ≤ lb := by decide +kernel
theorem residual8 : (dotI (fun j=>I.point (r 8 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row8 : rowBound (fun j=>I.point (r 8 j)) ≤ rb := by decide +kernel

theorem column12 : (chartList (inputJet box)).map (fun a=>a.slope 12) =
    List.ofFn (fun k : Fin 33 => ji k 12) := by decide +kernel
theorem slope12 : rowBound (errI (fun k j=>I.point (r k j)) ji 12) ≤ lb := by decide +kernel
theorem residual12 : (dotI (fun j=>I.point (r 12 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row12 : rowBound (fun j=>I.point (r 12 j)) ≤ rb := by decide +kernel

theorem column16 : (chartList (inputJet box)).map (fun a=>a.slope 16) =
    List.ofFn (fun k : Fin 33 => ji k 16) := by decide +kernel
theorem slope16 : rowBound (errI (fun k j=>I.point (r k j)) ji 16) ≤ lb := by decide +kernel
theorem residual16 : (dotI (fun j=>I.point (r 16 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row16 : rowBound (fun j=>I.point (r 16 j)) ≤ rb := by decide +kernel

theorem column20 : (chartList (inputJet box)).map (fun a=>a.slope 20) =
    List.ofFn (fun k : Fin 33 => ji k 20) := by decide +kernel
theorem slope20 : rowBound (errI (fun k j=>I.point (r k j)) ji 20) ≤ lb := by decide +kernel
theorem residual20 : (dotI (fun j=>I.point (r 20 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row20 : rowBound (fun j=>I.point (r 20 j)) ≤ rb := by decide +kernel

theorem column24 : (chartList (inputJet box)).map (fun a=>a.slope 24) =
    List.ofFn (fun k : Fin 33 => ji k 24) := by decide +kernel
theorem slope24 : rowBound (errI (fun k j=>I.point (r k j)) ji 24) ≤ lb := by decide +kernel
theorem residual24 : (dotI (fun j=>I.point (r 24 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row24 : rowBound (fun j=>I.point (r 24 j)) ≤ rb := by decide +kernel

theorem column28 : (chartList (inputJet box)).map (fun a=>a.slope 28) =
    List.ofFn (fun k : Fin 33 => ji k 28) := by decide +kernel
theorem slope28 : rowBound (errI (fun k j=>I.point (r k j)) ji 28) ≤ lb := by decide +kernel
theorem residual28 : (dotI (fun j=>I.point (r 28 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row28 : rowBound (fun j=>I.point (r 28 j)) ≤ rb := by decide +kernel

theorem column32 : (chartList (inputJet box)).map (fun a=>a.slope 32) =
    List.ofFn (fun k : Fin 33 => ji k 32) := by decide +kernel
theorem slope32 : rowBound (errI (fun k j=>I.point (r k j)) ji 32) ≤ lb := by decide +kernel
theorem residual32 : (dotI (fun j=>I.point (r 32 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row32 : rowBound (fun j=>I.point (r 32 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert
