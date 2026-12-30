import PressRecover

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable [Fintype V] {L : Submodule K (Matrix V V K)}
variable (U : Matrix V I K) (D : Matrix I V K)

variable {B : Type*} {b : I → B} (s : Set (Matrix V V K)) [CharZero K]

theorem seeAll (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (ha : ∀ A ∈ s, A ∈ L)
    (hdiag : separates (tests U D s)) (hconn : joins (tests U D s) b)
    (hx : fits b X) : X ∈ observe U D L := by
  have ht := includeTests U D ha
  exact full (unital U D) (automatic U D hu hc h1)
    (upDiag ht hdiag) (upEdge ht hconn) hx

theorem giveAll (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (ha : ∀ A ∈ s, A ∈ L)
    (hdiag : separates (tests U D s)) (hconn : joins (tests U D s) b)
    (hx : fits b X) : U*X*D ∈ L :=
  output U D hu hc h1 (seeAll U D s hu hc h1 ha hdiag hconn hx)

theorem giveLine (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (ha : ∀ A ∈ s, A ∈ L)
    (hdiag : separates (tests U D s)) (hconn : joins (tests U D s) b)
    (v : I → K) (r : B) (hv : ∀ i, b i ≠ r → v i = 0) :
    U*vecMulVec v v*D ∈ L :=
  giveAll U D s hu hc h1 ha hdiag hconn (oneLine v r hv)

end
end SignedBlocks
