module

public import MatrixCertificates.Degree31BoundaryData

@[expose] public section

namespace MultiplicationBudget.Boundary31.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row0 :
    rowBound (errI (fun k j => I.point (r k j)) ji 0) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 0 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 0 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row4 :
    rowBound (errI (fun k j => I.point (r k j)) ji 4) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 4 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 4 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row8 :
    rowBound (errI (fun k j => I.point (r k j)) ji 8) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 8 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 8 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row12 :
    rowBound (errI (fun k j => I.point (r k j)) ji 12) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 12 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 12 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row16 :
    rowBound (errI (fun k j => I.point (r k j)) ji 16) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 16 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 16 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row20 :
    rowBound (errI (fun k j => I.point (r k j)) ji 20) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 20 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 20 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row24 :
    rowBound (errI (fun k j => I.point (r k j)) ji 24) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 24 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 24 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row28 :
    rowBound (errI (fun k j => I.point (r k j)) ji 28) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 28 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 28 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row32 :
    rowBound (errI (fun k j => I.point (r k j)) ji 32) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 32 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 32 j)) ≤ 13073965564867713784225784289 := by decide +kernel

end MultiplicationBudget.Boundary31.Sharp
