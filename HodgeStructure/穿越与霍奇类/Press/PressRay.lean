import PressFinal

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

variable {x y z : I → K}

def brace (x y : I → K) : Matrix I I K := vecMulVec x y + vecMulVec y x

omit [Fintype I] in
theorem braceSelf (h : vecMulVec z z ∈ J) : brace z z ∈ J := J.add_mem h h

theorem intertwine (hs : X.transpose = X) (x y : I → K) :
    X * brace x y + brace x y * X = brace (X *ᵥ x) y + brace x (X *ᵥ y) := by
  simp only [brace,Matrix.mul_add,Matrix.add_mul,mul_vecMulVec,vecMulVec_mul,
    ←mulVec_transpose X,hs]
  abel

theorem crossId (z x y : I → K) :
    brace z x * brace z y + brace z y * brace z x =
      (z ⬝ᵥ z) • brace x y + (x ⬝ᵥ z) • brace z y +
      (y ⬝ᵥ z) • brace z x + (x ⬝ᵥ y) • brace z z := by
  simp only [brace,Matrix.add_mul,Matrix.mul_add,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    smul_add,dotProduct_comm z x,dotProduct_comm z y,dotProduct_comm y x]
  abel

theorem splice (hj : jordan J) (hz : z ⬝ᵥ z ≠ 0) (hh : brace z z ∈ J)
    (hx : brace z x ∈ J) (hy : brace z y ∈ J) : brace x y ∈ J := by
  have h := hj _ hx _ hy
  rw [crossId] at h
  have h' := J.sub_mem h (J.smul_mem (x ⬝ᵥ y) hh)
  rw [add_sub_cancel_right] at h'
  have h'' := J.sub_mem h' (J.smul_mem (y ⬝ᵥ z) hx)
  rw [add_sub_cancel_right] at h''
  have k := J.sub_mem h'' (J.smul_mem (x ⬝ᵥ z) hy)
  rw [add_sub_cancel_right] at k
  exact (J.smul_mem_iff hz).mp k

theorem first (hj : jordan J) (hh : vecMulVec z z ∈ J)
    (hX : X ∈ J) (hs : X.transpose = X) : brace z (X *ᵥ z) ∈ J := by
  have h := hj _ hX _ hh
  rw [mul_vecMulVec,vecMulVec_mul,← mulVec_transpose X,hs,add_comm] at h
  exact h

theorem extendRay (hj : jordan J) (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ J)
    (hX : X ∈ J) (hs : X.transpose = X) (hx : brace z x ∈ J) :
    brace z (X *ᵥ x) ∈ J := by
  have h := hj _ hX _ hx
  rw [intertwine hs] at h
  have ha := splice hj hz (braceSelf hh) (first hj hh hX hs) hx
  simpa only [add_sub_cancel_left] using J.sub_mem h ha

end
end SignedBlocks
