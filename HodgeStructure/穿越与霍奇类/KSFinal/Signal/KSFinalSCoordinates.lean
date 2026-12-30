import KSFinalSDepth

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (B : TraceFrame F.Z (tr ℚ N) 4)

def coefficients : F.Z →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun z i := tr ℚ N (B.w i*z.val)
  map_add' x y := by
    funext i
    simp only [Subalgebra.coe_add,Pi.add_apply,mul_add,map_add]
  map_smul' c x := by
    funext i
    simp only [Subalgebra.coe_smul,Pi.smul_apply,mul_smul_comm,map_smul,RingHom.id_apply]

theorem trace_dual (hr : Module.finrank ℚ F.Z=4) (i k : Fin 4) :
    tr ℚ N (B.b k*B.w i)=if i=k then 1 else 0 := by
  have hi : Function.Injective (coefficients F B) := by
    intro x y h
    have ht : ∀ i, tr ℚ N (B.w i*x.val)=tr ℚ N (B.w i*y.val) := congrFun h
    apply Subtype.ext
    exact (B.left _ x.property).symm.trans ((Finset.sum_congr rfl
      (fun i _ => congrArg (fun t : ℚ => t • B.b i) (ht i))).trans (B.left _ y.property))
  have hf' : Module.finrank ℚ F.Z=Module.finrank ℚ (Fin 4 → ℚ) := by simp [hr]
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf').mp hi
    (Pi.single k 1)
  have hh : ∀ i, tr ℚ N (B.w i*z.val)=(Pi.single k (1:ℚ) : Fin 4 → ℚ) i := congrFun hz
  have he := B.left _ z.property
  simp only [hh,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at he
  rw [he,show tr ℚ N (z.val*B.w i)=tr ℚ N (B.w i*z.val) from Matrix.trace_mul_comm _ _,
    hh,Pi.single_apply]

include hf in
theorem right_id (j : I) (x : Square ℚ N) :
    reduce F C hc B j (lineMask (F.E j) (F.ν j) x)=reduce F C hc B j x := by
  let D := lineMask (F.E j) (F.ν j)
  have he : D (D x)=D x := DFunLike.congr_fun (mask_idem F j) x
  rw [reduce_value,reduce_value,line_mask F C hc hf,line_mask F C hc hf,he]

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem outer_id (j : I) (x : Square ℚ N) :
    lineMask (F.E j) (F.ν j) (reduce F C hc B j x)=reduce F C hc B j x := by
  have ht := commutes_mask F C hc hf hd hn j
    (background_equivariant F C hc hf j (reduce_mem F C hc B j))
  exact (DFunLike.congr_fun ht x).trans (right_id F C hc hf B j x)

theorem idempotent (j : I) : reduce F C hc B j * reduce F C hc B j=reduce F C hc B j := by
  apply LinearMap.ext
  intro x
  change reduce F C hc B j (reduce F C hc B j x)=_
  rw [reduce_value,reduce_self F C hc hf B hd hn j,outer_id F C hc hf B hd hn j,
    reduce_avg F C hc hf B hd hn j]

theorem central_value (j : I) (x z : Square ℚ N) (hz : z∈F.Z) :
    z*reduce F C hc B j x=reduce F C hc B j x*z := by
  have hh := B.average_commutes Matrix.trace_mul_comm (reduce F C hc B j x) z hz
  rw [reduce_avg F C hc hf B hd hn j] at hh
  exact hh

theorem value_self (j : I) (x : Square ℚ N) :
    (adjoint C hc).ρ (reduce F C hc B j x)=reduce F C hc B j x := by
  have h := (adjoint C hc).mask_image (reduce F C hc B j x)
  rw [reduce_self F C hc hf B hd hn j] at h
  exact h

end Signal
end
end KSFinal
