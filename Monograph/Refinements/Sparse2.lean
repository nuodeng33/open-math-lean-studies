module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row2 :
    rowBound (errI (fun k j => I.point (r k j)) ji 2) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 2 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 2 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row6 :
    rowBound (errI (fun k j => I.point (r k j)) ji 6) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 6 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 6 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row10 :
    rowBound (errI (fun k j => I.point (r k j)) ji 10) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 10 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 10 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row14 :
    rowBound (errI (fun k j => I.point (r k j)) ji 14) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 14 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 14 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row18 :
    rowBound (errI (fun k j => I.point (r k j)) ji 18) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 18 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 18 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row22 :
    rowBound (errI (fun k j => I.point (r k j)) ji 22) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 22 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 22 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row26 :
    rowBound (errI (fun k j => I.point (r k j)) ji 26) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 26 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 26 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row30 :
    rowBound (errI (fun k j => I.point (r k j)) ji 30) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 30 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 30 j)) ≤ 228908110928064975364982995 := by decide +kernel

end MultiplicationBudget.Cubic32.Cert.Sharp
