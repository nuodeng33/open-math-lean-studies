import SplitPool

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

variable {B : Type*} {b : I → B} [Fintype V] [CharZero K]
variable {L : Submodule K (Matrix V V K)}
variable (U : Matrix V I K) (D : Matrix I V K) (s : Set (Matrix V V K))

theorem recover (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (ha : ∀ A ∈ s, A ∈ L ∧ fits b (D*A*U)) (z : B → K)
    (hz : ∀ i, z (b i) ≠ 0)
    (hspan : diagonal (z ∘ b) ∈ Submodule.span K ((fun A => D*A*U) '' s))
    (hdiag : separates (tests U D s)) (hconn : joins (tests U D s) b)
    (hx : fits b X) : U*X*D ∈ L := by
  have ht := initial U D hu hc h1 s ha
  have hone : 1 ∈ pool b U D L := fromUnit U D h1
  have hj := restoreFamily (b:=b) (J:=pool b U D L) U D hu hc (fun _ => Iff.rfl)
    hone s ha hspan (fun _ he => blockCenter z he.1.1) (invertibleDiag hz)
  have hh := full hone hj (upDiag ht hdiag) (upEdge ht hconn) hx
  exact hh.2

theorem recoverLine (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (ha : ∀ A ∈ s, A ∈ L ∧ fits b (D*A*U)) (z : B → K)
    (hz : ∀ i, z (b i) ≠ 0)
    (hspan : diagonal (z ∘ b) ∈ Submodule.span K ((fun A => D*A*U) '' s))
    (hdiag : separates (tests U D s)) (hconn : joins (tests U D s) b)
    (v : I → K) (r : B) (hv : ∀ i, b i ≠ r → v i = 0) :
    U * vecMulVec v v * D ∈ L :=
  recover U D s hu hc h1 ha z hz hspan hdiag hconn (oneLine v r hv)

end
end SignedBlocks
