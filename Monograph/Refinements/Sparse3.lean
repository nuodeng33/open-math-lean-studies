module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row3 :
    rowBound (errI (fun k j => I.point (r k j)) ji 3) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 3 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 3 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row7 :
    rowBound (errI (fun k j => I.point (r k j)) ji 7) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 7 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 7 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row11 :
    rowBound (errI (fun k j => I.point (r k j)) ji 11) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 11 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 11 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row15 :
    rowBound (errI (fun k j => I.point (r k j)) ji 15) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 15 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 15 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row19 :
    rowBound (errI (fun k j => I.point (r k j)) ji 19) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 19 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 19 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row23 :
    rowBound (errI (fun k j => I.point (r k j)) ji 23) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 23 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 23 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row27 :
    rowBound (errI (fun k j => I.point (r k j)) ji 27) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 27 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 27 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row31 :
    rowBound (errI (fun k j => I.point (r k j)) ji 31) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 31 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 31 j)) ≤ 228908110928064975364982995 := by decide +kernel

end MultiplicationBudget.Cubic32.Cert.Sharp
