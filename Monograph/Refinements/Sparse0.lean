module

public import MatrixCertificates.Degree32CubicData

@[expose] public section

namespace MultiplicationBudget.Cubic32.Cert.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row0 :
    rowBound (errI (fun k j => I.point (r k j)) ji 0) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 0 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 0 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row4 :
    rowBound (errI (fun k j => I.point (r k j)) ji 4) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 4 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 4 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row8 :
    rowBound (errI (fun k j => I.point (r k j)) ji 8) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 8 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 8 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row12 :
    rowBound (errI (fun k j => I.point (r k j)) ji 12) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 12 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 12 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row16 :
    rowBound (errI (fun k j => I.point (r k j)) ji 16) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 16 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 16 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row20 :
    rowBound (errI (fun k j => I.point (r k j)) ji 20) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 20 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 20 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row24 :
    rowBound (errI (fun k j => I.point (r k j)) ji 24) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 24 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 24 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row28 :
    rowBound (errI (fun k j => I.point (r k j)) ji 28) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 28 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 28 j)) ≤ 228908110928064975364982995 := by decide +kernel

theorem row32 :
    rowBound (errI (fun k j => I.point (r k j)) ji 32) ≤ 580226194220600339741156 ∧
    (dotI (fun j => I.point (r 32 j)) (fun j => fc j + -(I.point (targetRaw κ j)))).bound ≤ 2136 ∧
    rowBound (fun j => I.point (r 32 j)) ≤ 228908110928064975364982995 := by decide +kernel

end MultiplicationBudget.Cubic32.Cert.Sharp
