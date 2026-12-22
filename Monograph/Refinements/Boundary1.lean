module

public import MatrixCertificates.Degree31BoundaryData

@[expose] public section

namespace MultiplicationBudget.Boundary31.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row1 :
    rowBound (errI (fun k j => I.point (r k j)) ji 1) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 1 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 1 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row5 :
    rowBound (errI (fun k j => I.point (r k j)) ji 5) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 5 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 5 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row9 :
    rowBound (errI (fun k j => I.point (r k j)) ji 9) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 9 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 9 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row13 :
    rowBound (errI (fun k j => I.point (r k j)) ji 13) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 13 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 13 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row17 :
    rowBound (errI (fun k j => I.point (r k j)) ji 17) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 17 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 17 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row21 :
    rowBound (errI (fun k j => I.point (r k j)) ji 21) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 21 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 21 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row25 :
    rowBound (errI (fun k j => I.point (r k j)) ji 25) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 25 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 25 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row29 :
    rowBound (errI (fun k j => I.point (r k j)) ji 29) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 29 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 29 j)) ≤ 13073965564867713784225784289 := by decide +kernel

end MultiplicationBudget.Boundary31.Sharp
