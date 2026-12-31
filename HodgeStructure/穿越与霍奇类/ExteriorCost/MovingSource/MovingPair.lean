import MovingBlock

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix
variable {N : Type*} [DecidableEq N] [Fintype N]

abbrev Pair (N : Type*) := (N → ℂ) × (N → ℂ)

def columns (i j : N) : Pair N →ₗ[ℂ] Matrix N N ℂ :=
  { toFun u := Matrix.of fun b a =>
      (if i=a then u.1 b else 0) + (if j=a then u.2 b else 0)
    map_add' u v := by
      ext b a
      simp only [Matrix.of_apply,Matrix.add_apply,Prod.fst_add,Prod.snd_add,Pi.add_apply]
      split_ifs <;> ring
    map_smul' c v := by
      ext b a
      simp only [Matrix.of_apply,Matrix.smul_apply,Prod.smul_fst,Prod.smul_snd,
        RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring }

theorem pair_action (i j : N) (u : Pair N) (M : Matrix N N ℂ) (b a : N) :
    (columns i j u*M) b a = u.1 b*M i a+u.2 b*M j a := by
  simp [Matrix.mul_apply,columns,add_mul,ite_mul,Finset.sum_add_distrib]

omit [DecidableEq N] [Fintype N] in
theorem skew_vals {M : Matrix N N ℂ} (h : M+Mᵀ=0) (i j : N) :
    M i i = 0 ∧ M j i = -M i j := by
  have hii : M i i + M i i=0 := congrFun (congrFun h i) i
  have hji : M j i + M i j=0 := congrFun (congrFun h j) i
  rw [← two_mul] at hii
  exact ⟨(mul_eq_zero.mp hii).resolve_left (by norm_num),eq_neg_of_add_eq_zero_left hji⟩

theorem pair_pivot {M : Matrix N N ℂ} {i j : N} (hm : M+Mᵀ=0) (hp : M i j ≠0)
    (u : Pair N) (hu : columns i j u*M+(columns i j u*M)ᵀ=0)
    (hz : u.2 j=0) : u=0 := by
  have hii := (skew_vals hm i j).1
  have hjj := (skew_vals hm j i).1
  have hji := (skew_vals hm i j).2
  have nz : M j i≠0 := hji ▸ neg_ne_zero.mpr hp
  have hi : u.2 i=0 := by
    have h := (skew_vals hu i j).1
    rw [pair_action,hii,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right nz
  have hj : u.1 j=0 := by
    have h := (skew_vals hu j i).1
    rw [pair_action,hjj,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hp
  have head (a : N) : u.1 a=0 := by
    have h := (skew_vals hu j a).2
    rw [pair_action,pair_action,hjj,hj,hz] at h
    simp only [mul_zero,zero_mul,add_zero,neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hp
  have tail (a : N) : u.2 a=0 := by
    have h := (skew_vals hu i a).2
    rw [pair_action,pair_action,head i,hi,hii] at h
    simp only [zero_mul,mul_zero,zero_add,neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_right nz
  exact Prod.ext (funext head) (funext tail)

omit [DecidableEq N] [Fintype N] in
theorem nonzero_entry (M : Matrix N N ℂ) (hm : M≠0) :
    ∃ i j, M i j ≠0 := by
  by_contra! h
  exact hm (Matrix.ext h)

end MovingSource
