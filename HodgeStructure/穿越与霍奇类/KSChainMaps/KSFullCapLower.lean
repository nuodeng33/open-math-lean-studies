import KSFullCapHorizontal

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {p n u : ℕ} {F : Word → M →+ N}

theorem shorter (h : order p F) (e : n≤p) (w : Word) (x : M) :
    cap A p F (horizontal A (atom n w x)) = 0 := by
  rw [horizontalAt]
  cases n with
  | zero => rw [boundaryZero,map_zero]
  | succ n =>
    rw [boundarySucc,map_sum]
    apply sum_eq_zero
    intro i _
    rw [map_zsmul,zero A h e,smul_zero]

theorem small (h : order p F) (e : n≤p) (w : Word) (x : M) :
    horizontal B (cap A p F (atom n w x)) = 0 := by
  rcases e.eq_or_lt with k|k
  · subst n
    rw [evaluate A h,ite_eq_left le_rfl,Nat.sub_self,map_zsmul,horizontalAt,
      boundaryZero,smul_zero]
  rw [zero A h k,map_zero]

theorem facesAt (h : order p F) (t : homogeneous A B u F)
    (n : ℕ) (w : Word) (x : M) :
    horizontal B (cap A p F (atom n w x)) -
      neg (u+p) • cap A p F (horizontal A (atom n w x)) =
      neg u • cap A (p+1) (delta p F) (atom n w x) := by
  rcases le_or_gt n p with k|k
  · rw [small A B h k,shorter A h k,
      zero A (deltaFocus h) (Nat.lt_succ_of_le k),smul_zero,sub_zero,smul_zero]
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show p+1≤n from k)
  have v : n=p+(r+1) := by omega
  rw [v,afterRight A B h t,beforeRight A h,signed,show p+(r+1)=p+1+r by omega,
    effect A (deltaFocus h)]

theorem faces (h : order p F) (t : homogeneous A B u F) :
    (horizontal B).comp (cap A p F) - neg (u+p) • (cap A p F).comp (horizontal A) =
      neg u • cap A (p+1) (delta p F) :=
  determine (fun n s x => facesAt A B h t n s x)

end
end KSCap