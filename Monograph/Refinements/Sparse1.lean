module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row1 :
    rowBound (errI (fun k j => I.point (r k j)) ji 1) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 1 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 1 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row5 :
    rowBound (errI (fun k j => I.point (r k j)) ji 5) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 5 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 5 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row9 :
    rowBound (errI (fun k j => I.point (r k j)) ji 9) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 9 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 9 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row13 :
    rowBound (errI (fun k j => I.point (r k j)) ji 13) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 13 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 13 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row17 :
    rowBound (errI (fun k j => I.point (r k j)) ji 17) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 17 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 17 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row21 :
    rowBound (errI (fun k j => I.point (r k j)) ji 21) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 21 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 21 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row25 :
    rowBound (errI (fun k j => I.point (r k j)) ji 25) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 25 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 25 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row29 :
    rowBound (errI (fun k j => I.point (r k j)) ji 29) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 29 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 29 j)) ≤ 228908110928064975364982995 := by decide +kernel

end MultiplicationBudget.Cubic32.Cert.Sharp
