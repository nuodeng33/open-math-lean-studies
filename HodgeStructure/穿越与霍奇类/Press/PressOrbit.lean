import PressRay

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

variable {x y z : I → K}

def along (J : Submodule K (Matrix I I K)) (z : I → K) : Submodule K (I → K) where
  carrier := {x | brace z x ∈ J}
  zero_mem' := by
    change brace z 0 ∈ J
    simp [brace]
  add_mem' := by
    intro u v hu hv
    change brace z u ∈ J at hu
    change brace z v ∈ J at hv
    change brace z (u+v) ∈ J
    rw [brace,vecMulVec_add,add_vecMulVec,add_add_add_comm]
    exact J.add_mem hu hv
  smul_mem' := by
    intro c v hv
    change brace z v ∈ J at hv
    change brace z (c • v) ∈ J
    rw [brace,vecMulVec_smul,smul_vecMulVec,←smul_add]
    exact J.smul_mem c hv

def cyclic (J : Submodule K (Matrix I I K)) (z x : I → K) :=
  ∀ W : Submodule K (I → K), z ∈ W →
    (∀ A ∈ J, A.transpose = A → ∀ w ∈ W, A *ᵥ w ∈ W) → x ∈ W

theorem onward (hj : jordan J) (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ J)
    (hx : cyclic J z x) : brace z x ∈ J :=
  hx (along J z) (braceSelf hh)
    (fun _ ha hs _ hw => extendRay hj hz hh ha hs hw)

theorem inward (hz : z ⬝ᵥ z ≠ 0) (hx : brace z x ∈ J) : cyclic J z x := by
  intro W hW h
  have hs : (brace z x).transpose = brace z x := by
    ext i j
    simp [brace,vecMulVec_apply,mul_comm,add_comm]
  have hm := h (brace z x) hx hs z hW
  rw [brace,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec] at hm
  have ordinary (x : K) (w : I → K) : MulOpposite.op x • w = x • w := by
    funext i
    change w i * x = x * w i
    rw [mul_comm]
  rw [ordinary,ordinary] at hm
  have ht := W.sub_mem hm (W.smul_mem (x ⬝ᵥ z) hW)
  rw [add_sub_cancel_left] at ht
  exact (W.smul_mem_iff hz).mp ht

theorem characterize (hj : jordan J) (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ J) :
    brace z x ∈ J ↔ cyclic J z x :=
  ⟨inward hz,onward hj hz hh⟩

theorem allPairs (hj : jordan J) (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ J)
    (hx : cyclic J z x) (hy : cyclic J z y) : brace x y ∈ J :=
  splice hj hz (braceSelf hh) (onward hj hz hh hx) (onward hj hz hh hy)

theorem allRays [CharZero K] (hj : jordan J) (hz : z ⬝ᵥ z ≠ 0) (hh : vecMulVec z z ∈ J)
    (hx : cyclic J z x) : vecMulVec x x ∈ J :=
  halve (allPairs hj hz hh hx hx)

end
end SignedBlocks
