module

public import StructureCompetition.BinaryMode.Qualitative
public import StructureCompetition.BinaryMode.Adapted

/-! The normalized odd-square minimizers form one orbit under changes of the three real frames. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n : ℕ}

theorem complex_conjugate (ho : Odd n) {v w : Vec n} {J K : Vec n →ₗ[ℝ] Vec n}
    (hv : ‖v‖=1) (hw : ‖w‖=1) (hj : PartialComplex J v) (hk : PartialComplex K w) :
    ∃ O : Vec n ≃ₗᵢ[ℝ] Vec n, O v=w ∧ ∀ y, O (J y) = K (O y) := by
  obtain ⟨d,hd⟩ := ho
  obtain ⟨b,hb,jb⟩ := adapted_basis hd hv hj
  obtain ⟨c,hc,kc⟩ := adapted_basis hd hw hk
  let O := b.equiv c (Equiv.refl _)
  have hO (i) : O (b i)=c i := b.equiv_apply_basis c (Equiv.refl _) i
  have hvw : O v=w := by rw [←hb,←hc,hO]
  have he : O.toLinearEquiv.toLinearMap.comp J=K.comp O.toLinearEquiv.toLinearMap := by
    apply b.toBasis.ext
    intro i
    change O (J (b i)) = K (O (b i))
    rcases i with _|⟨i|i⟩
    · rw [hb,hvw,hj.2.1,hk.2.1,map_zero]
    · rw [(jb i).1,hO,hO,(kc i).1]
    · rw [(jb i).2,map_neg,hO,hO,(kc i).2]
  exact ⟨O,hvw,fun y => LinearMap.congr_fun he y⟩

def SameOrbit (T U : Tensor n n) : Prop :=
  ∃ (D : Vec 2 ≃ₗᵢ[ℝ] Vec 2) (E F : Vec n ≃ₗᵢ[ℝ] Vec n),
    ∀ x y, U (D x ⊗ₜ[ℝ] E y)=F (T (x ⊗ₜ[ℝ] y))

theorem odd_single_orbit (ho : Odd n) {T U : Tensor n n} (ht : spectral T=1)
    (hu : spectral U=1) (h : LocalMinimum T) (g : LocalMinimum U) : SameOrbit T U := by
  obtain ⟨b,v,A,J,hv,hJ,t,_⟩ := local_exceptional ho ht h
  obtain ⟨c,w,B,K,hw,hK,u,_⟩ := local_exceptional ho hu g
  obtain ⟨O,_,hO⟩ := complex_conjugate ho hv hw hJ hK
  let R := b.equiv c (Equiv.refl _)
  have hR (i) (x : Vec 2) : ⟪c i,R x⟫=⟪b i,x⟫ := by
    have e : R (b i)=c i := b.equiv_apply_basis c (Equiv.refl _) i
    rw [←e,R.inner_map_map]
  refine ⟨R,O,(A.symm.trans O).trans B,fun x y => ?_⟩
  rw [t,u,hR,hR,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,map_add O,map_smul O,map_smul O,hO]

theorem oddTensor_local {d : ℕ} (h : n=2*d+1) : LocalMinimum (oddTensor h) := by
  have ho : Odd n := ⟨d,h⟩
  have he : energy (oddTensor h)=2*(n:ℝ)-1 := oddTensor_energy h
  have hn : oddTensor h≠0 := by
    intro hz
    have hp : (1:ℝ)≤n := by exact_mod_cast ho.pos
    rw [(energy_zero_iff _).mpr hz] at he
    linarith
  apply global_is_local
  rw [odd_classification ho hn,OneLoss,oddTensor_spectral h,one_pow,mul_one,he]

theorem odd_representative {d : ℕ} (h : n=2*d+1) {T : Tensor n n}
    (ht : spectral T=1) (hm : LocalMinimum T) : SameOrbit T (oddTensor h) :=
  odd_single_orbit ⟨d,h⟩ ht (oddTensor_spectral h) hm (oddTensor_local h)

end
end StructureCompetition.BinaryMode
