module

public import StructureCompetition.BinaryMode.OddBound
public import StructureCompetition.BinaryMode.Defect

/-! Full product contact geometry at the odd-square bound, including repeated singular values. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n} {u : Vec 2} {v : Vec n}

def OneLoss (T : Tensor m n) := energy T = (2*(n:ℝ)-1)*(spectral T)^2

theorem slice_bound (T : Tensor m n) (u : Vec 2) (v : Vec n) :
    ‖T (u ⊗ₜ[ℝ] v)‖^2 ≤ (spectral T)^2*‖u‖^2*‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_on_product T u v) 2).trans_eq ?_
  ring

theorem tight_basis (a : OrthonormalBasis (Fin 2) ℝ (Vec 2))
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (i : Fin 2) (j : Fin n)
    (loss : OneLoss T) (zero : T (a i ⊗ₜ[ℝ] b j) = 0)
    (r : Fin 2) (s : Fin n) (other : (r,s)≠(i,j)) :
    ‖T (a r ⊗ₜ[ℝ] b s)‖^2 = (spectral T)^2 := by
  let f := fun k : Fin 2 × Fin n => (spectral T)^2 - ‖T (a k.1 ⊗ₜ[ℝ] b k.2)‖^2
  have hsum : ∑ k, f k=(spectral T)^2 := by
    unfold f
    rw [← energy_deficit,loss]
    ring
  have hz : f (i,j)=(spectral T)^2 := by simp [f,zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i,j)),hz] at hsum
  have he : ∑ k ∈ Finset.univ.erase (i,j), f k = 0 := by linarith only [hsum]
  have hp : ∀ k ∈ Finset.univ.erase (i,j), 0 ≤ f k := fun k _ =>
    deficit_nonneg T (a.orthonormal.1 k.1) (b.orthonormal.1 k.2)
  have h := (Finset.sum_eq_zero_iff_of_nonneg hp).mp he (r,s)
    (Finset.mem_erase.mpr ⟨other,Finset.mem_univ _⟩)
  exact (sub_eq_zero.mp h).symm

theorem aligned_defect (a : OrthonormalBasis (Fin 2) ℝ (Vec 2))
    (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (i : Fin 2) (j : Fin n)
    (loss : OneLoss T) (zero : T (a i ⊗ₜ[ℝ] b j)=0) (x : Vec 2) (y : Vec n) :
    (spectral T)^2*‖x‖^2*‖y‖^2 - ‖T (x ⊗ₜ[ℝ] y)‖^2 =
      (spectral T)^2*(⟪a i,x⟫*⟪b j,y⟫)^2 := by
  have column (s : Fin n) : (spectral T)^2*‖x‖^2 - ‖T (x ⊗ₜ[ℝ] b s)‖^2 =
      ⟪a i,x⟫^2*((spectral T)^2-‖T (a i ⊗ₜ[ℝ] b s)‖^2) := by
    let A := (pencil T).flip (b s)
    have hb : ∀ z, ‖A z‖^2 ≤ (spectral T)^2*‖z‖^2 := by
      intro z
      have h := slice_bound T z (b s)
      rw [b.orthonormal.1 s,one_pow,mul_one] at h
      exact h
    exact defect_formula a i hb
      (fun r hr => tight_basis a b i j loss zero r s (fun h => hr (Prod.mk.inj h).1)) x
  have row : ∀ s, s≠j → ‖pencil T x (b s)‖^2=(spectral T)^2*‖x‖^2 := by
    intro s hs
    have h := column s
    rw [tight_basis a b i j loss zero i s (fun e => hs (Prod.mk.inj e).2),
      sub_self,mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  have h := defect_formula b j (A := pencil T x) (fun z => slice_bound T x z) row y
  rw [pencil_apply,pencil_apply,column j,zero,norm_zero] at h
  exact h.trans (by ring)

theorem defect_identity (hn : 0<n) (loss : OneLoss T) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (zero : T (u ⊗ₜ[ℝ] v)=0) (x : Vec 2) (y : Vec n) :
    (spectral T)^2*‖x‖^2*‖y‖^2 - ‖T (x ⊗ₜ[ℝ] y)‖^2 =
      (spectral T)^2*(⟪u,x⟫*⟪v,y⟫)^2 := by
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨a,ha⟩ := basis_at (finrank_vec 2) 0 hu
  obtain ⟨b,hb⟩ := basis_at (finrank_vec n) j hv
  rw [←ha,←hb] at zero ⊢
  exact aligned_defect a b 0 j loss zero x y

theorem contact_iff (hn : 0<n) (ht : T≠0) (loss : OneLoss T)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (zero : T (u ⊗ₜ[ℝ] v)=0)
    {x : Vec 2} {y : Vec n} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    Contact T x y ↔ ⟪u,x⟫=0 ∨ ⟪v,y⟫=0 := by
  have h := defect_identity hn loss hu hv zero x y
  rw [hx,hy,one_pow,mul_one,mul_one] at h
  have hp := spectral_pos hn ht
  constructor
  · rintro ⟨_,_,he⟩
    rw [he,sub_self] at h
    have hz := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hp.ne')
    exact mul_eq_zero.mp (sq_eq_zero_iff.mp hz)
  intro cond
  rw [mul_eq_zero.mpr cond,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h
  exact ⟨hx,hy,(sq_eq_sq₀ (norm_nonneg _) hp.le).mp (sub_eq_zero.mp h).symm⟩

end
end StructureCompetition.BinaryMode
