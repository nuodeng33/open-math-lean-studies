module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem column2 : (chartList (inputJet box)).map (fun a=>a.slope 2) =
    List.ofFn (fun k : Fin 33 => ji k 2) := by decide +kernel
theorem slope2 : rowBound (errI (fun k j=>I.point (r k j)) ji 2) ≤ lb := by decide +kernel
theorem residual2 : (dotI (fun j=>I.point (r 2 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row2 : rowBound (fun j=>I.point (r 2 j)) ≤ rb := by decide +kernel

theorem column6 : (chartList (inputJet box)).map (fun a=>a.slope 6) =
    List.ofFn (fun k : Fin 33 => ji k 6) := by decide +kernel
theorem slope6 : rowBound (errI (fun k j=>I.point (r k j)) ji 6) ≤ lb := by decide +kernel
theorem residual6 : (dotI (fun j=>I.point (r 6 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row6 : rowBound (fun j=>I.point (r 6 j)) ≤ rb := by decide +kernel

theorem column10 : (chartList (inputJet box)).map (fun a=>a.slope 10) =
    List.ofFn (fun k : Fin 33 => ji k 10) := by decide +kernel
theorem slope10 : rowBound (errI (fun k j=>I.point (r k j)) ji 10) ≤ lb := by decide +kernel
theorem residual10 : (dotI (fun j=>I.point (r 10 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row10 : rowBound (fun j=>I.point (r 10 j)) ≤ rb := by decide +kernel

theorem column14 : (chartList (inputJet box)).map (fun a=>a.slope 14) =
    List.ofFn (fun k : Fin 33 => ji k 14) := by decide +kernel
theorem slope14 : rowBound (errI (fun k j=>I.point (r k j)) ji 14) ≤ lb := by decide +kernel
theorem residual14 : (dotI (fun j=>I.point (r 14 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row14 : rowBound (fun j=>I.point (r 14 j)) ≤ rb := by decide +kernel

theorem column18 : (chartList (inputJet box)).map (fun a=>a.slope 18) =
    List.ofFn (fun k : Fin 33 => ji k 18) := by decide +kernel
theorem slope18 : rowBound (errI (fun k j=>I.point (r k j)) ji 18) ≤ lb := by decide +kernel
theorem residual18 : (dotI (fun j=>I.point (r 18 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row18 : rowBound (fun j=>I.point (r 18 j)) ≤ rb := by decide +kernel

theorem column22 : (chartList (inputJet box)).map (fun a=>a.slope 22) =
    List.ofFn (fun k : Fin 33 => ji k 22) := by decide +kernel
theorem slope22 : rowBound (errI (fun k j=>I.point (r k j)) ji 22) ≤ lb := by decide +kernel
theorem residual22 : (dotI (fun j=>I.point (r 22 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row22 : rowBound (fun j=>I.point (r 22 j)) ≤ rb := by decide +kernel

theorem column26 : (chartList (inputJet box)).map (fun a=>a.slope 26) =
    List.ofFn (fun k : Fin 33 => ji k 26) := by decide +kernel
theorem slope26 : rowBound (errI (fun k j=>I.point (r k j)) ji 26) ≤ lb := by decide +kernel
theorem residual26 : (dotI (fun j=>I.point (r 26 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row26 : rowBound (fun j=>I.point (r 26 j)) ≤ rb := by decide +kernel

theorem column30 : (chartList (inputJet box)).map (fun a=>a.slope 30) =
    List.ofFn (fun k : Fin 33 => ji k 30) := by decide +kernel
theorem slope30 : rowBound (errI (fun k j=>I.point (r k j)) ji 30) ≤ lb := by decide +kernel
theorem residual30 : (dotI (fun j=>I.point (r 30 j)) (fun j=>fc j + -(I.point (targetRaw κ j)))).bound ≤ eb := by decide +kernel
theorem row30 : rowBound (fun j=>I.point (r 30 j)) ≤ rb := by decide +kernel

end MultiplicationBudget.Cubic32.Cert
