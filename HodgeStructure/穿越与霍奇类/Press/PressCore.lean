import PressOrbit

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}
variable [Fintype V] {L : Submodule K (Matrix V V K)}
variable (U : Matrix V I K) (D : Matrix I V K)

variable {x y z : I → K}

omit [Fintype V] [DecidableEq I] in
theorem monotoneOrbit {S : Submodule K (Matrix I I K)} (hs : S ≤ J)
    (hx : cyclic S z x) : cyclic J z x :=
  fun W hz h => hx W hz (fun A ha => h A (hs ha))

theorem centralTest (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ observe U D L) :
    cyclic (observe U D L) z x ↔
      ∃ a : K, ∃ A ∈ L, brace z x = a • 1 + D*A*U :=
  (characterize (x:=x) (automatic U D hu hc h1) hz hh).symm

theorem symmetricImage [CharZero K] (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ observe U D L)
    {S : Submodule K (Matrix I I K)} (hs : S ≤ observe U D L)
    (hx : cyclic S z x) (hy : cyclic S z y) :
    U*brace x y*D ∈ L :=
  output U D hu hc h1 (allPairs (automatic U D hu hc h1) hz hh
    (monotoneOrbit hs hx) (monotoneOrbit hs hy))

theorem linearImage [CharZero K] (hu : D*U=0) (hc : closed L) (h1 : U*D ∈ L)
    (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ observe U D L)
    {s : Set (Matrix V V K)} (ha : ∀ A ∈ s, A ∈ L)
    (hx : cyclic (tests U D s) z x) :
    U*vecMulVec x x*D ∈ L :=
  output U D hu hc h1 (allRays (automatic U D hu hc h1) hz hh
    (monotoneOrbit (includeTests U D ha) hx))

end
end SignedBlocks
