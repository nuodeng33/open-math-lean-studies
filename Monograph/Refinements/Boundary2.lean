module

public import MatrixCertificates.Degree31BoundaryData

@[expose] public section

namespace MultiplicationBudget.Boundary31.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row2 :
    rowBound (errI (fun k j => I.point (r k j)) ji 2) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 2 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 2 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row6 :
    rowBound (errI (fun k j => I.point (r k j)) ji 6) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 6 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 6 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row10 :
    rowBound (errI (fun k j => I.point (r k j)) ji 10) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 10 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 10 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row14 :
    rowBound (errI (fun k j => I.point (r k j)) ji 14) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 14 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 14 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row18 :
    rowBound (errI (fun k j => I.point (r k j)) ji 18) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 18 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 18 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row22 :
    rowBound (errI (fun k j => I.point (r k j)) ji 22) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 22 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 22 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row26 :
    rowBound (errI (fun k j => I.point (r k j)) ji 26) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 26 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 26 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row30 :
    rowBound (errI (fun k j => I.point (r k j)) ji 30) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 30 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 30 j)) ≤ 13073965564867713784225784289 := by decide +kernel

end MultiplicationBudget.Boundary31.Sharp
