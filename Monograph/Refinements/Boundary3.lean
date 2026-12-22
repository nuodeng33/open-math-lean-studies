module

public import MatrixCertificates.Degree31BoundaryData

@[expose] public section

namespace MultiplicationBudget.Boundary31.Sharp
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 0

theorem row3 :
    rowBound (errI (fun k j => I.point (r k j)) ji 3) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 3 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 3 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row7 :
    rowBound (errI (fun k j => I.point (r k j)) ji 7) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 7 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 7 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row11 :
    rowBound (errI (fun k j => I.point (r k j)) ji 11) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 11 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 11 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row15 :
    rowBound (errI (fun k j => I.point (r k j)) ji 15) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 15 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 15 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row19 :
    rowBound (errI (fun k j => I.point (r k j)) ji 19) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 19 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 19 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row23 :
    rowBound (errI (fun k j => I.point (r k j)) ji 23) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 23 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 23 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row27 :
    rowBound (errI (fun k j => I.point (r k j)) ji 27) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 27 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 27 j)) ≤ 13073965564867713784225784289 := by decide +kernel

theorem row31 :
    rowBound (errI (fun k j => I.point (r k j)) ji 31) ≤ 564658619451106653598995 ∧
    (dotI (fun j => I.point (r 31 j)) (fun j => fc j + -(I.point (target j)))).bound ≤ 117354 ∧
    rowBound (fun j => I.point (r 31 j)) ≤ 13073965564867713784225784289 := by decide +kernel

end MultiplicationBudget.Boundary31.Sharp
