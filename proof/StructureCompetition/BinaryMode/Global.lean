module

public import StructureCompetition.BinaryMode.Sharp

/-! Characterization of global minimizers and all binary directions of contact. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n}

def GlobalMinimum (T : Tensor m n) : Prop := T≠0 ∧ ∀ U : Tensor m n, U≠0 → ratio T ≤ ratio U

def LocalMinimum (T : Tensor m n) : Prop :=
  T≠0 ∧ IsLocalMinOn ratio {U : Tensor m n | U≠0} T

theorem ratio_pos (hn : 0<n) (ht : T≠0) : 0<ratio T :=
  div_pos (spectral_pos hn ht) (frobenius_pos ht)

theorem global_is_local (h : GlobalMinimum T) : LocalMinimum T :=
  ⟨h.1,IsMinOn.isLocalMinOn (show IsMinOn ratio {U : Tensor m n | U≠0} T from h.2)⟩

theorem global_iff_ratio (hn : 0<n) (hm : n≤m) (ht : T≠0) :
    GlobalMinimum T ↔ (ratio T)^2=1/capacity m n := by
  constructor
  · intro h
    obtain ⟨U,hu,he⟩ := ratio_attained hn hm
    exact le_antisymm
      ((pow_le_pow_left₀ (ratio_pos hn ht).le (h.2 U hu) 2).trans_eq he) (lower_bound hn ht)
  intro eq
  refine ⟨ht,fun U hu => ?_⟩
  exact (sq_le_sq₀ (ratio_pos hn ht).le (ratio_pos hn hu).le).mp
    (eq.trans_le (lower_bound hn hu))

theorem global_iff_energy (hn : 0<n) (hm : n≤m) (ht : T≠0) :
    GlobalMinimum T ↔ energy T=capacity m n*(spectral T)^2 := by
  have ne := (energy_zero_iff T).not.mpr ht
  rw [global_iff_ratio hn hm ht,ratio_sq,div_eq_div_iff ne (capacity_pos hn).ne',
    one_mul,mul_comm]
  exact eq_comm

theorem ordinary_classification (hn : 0<n) (hm : n≤m) (he : ¬(m=n ∧ Odd n))
    (hs : spectral T=1) : GlobalMinimum T ↔ OrthogonalMultiplication T := by
  have ht : T≠0 := by
    intro hz
    obtain ⟨u,v,_,_,h⟩ := exists_contact hn T
    rw [hs,hz] at h
    simp at h
  rw [global_iff_energy hn hm ht,hs,one_pow,mul_one,capacity,ite_eq_right he]
  exact orthogonal_iff hn hs

theorem odd_classification (ho : Odd n) {S : Tensor n n} (ht : S≠0) :
    GlobalMinimum S ↔ OneLoss S := by
  rw [global_iff_energy ho.pos le_rfl ht,capacity,ite_eq_left ⟨rfl,ho⟩]
  rfl

theorem odd_contacts (ho : Odd n) {S : Tensor n n} (h : GlobalMinimum S) :
    ∃ u v, ‖u‖=1 ∧ ‖v‖=1 ∧ S (u ⊗ₜ[ℝ] v)=0 ∧
      ∀ x y, ‖x‖=1 → ‖y‖=1 → (Contact S x y ↔ ⟪u,x⟫=0 ∨ ⟪v,y⟫=0) := by
  obtain ⟨u,v,hu,hv,hz⟩ := zero_product ho S
  exact ⟨u,v,hu,hv,hz,fun _ _ hx hy =>
    contact_iff ho.pos h.1 ((odd_classification ho h.1).mp h) hu hv hz hx hy⟩

theorem perpendicular_unit (hn : 2≤n) {v : Vec n} (hv : ‖v‖=1) :
    ∃ w : Vec n, ‖w‖=1 ∧ ⟪v,w⟫=0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨b,h⟩ := basis_at (finrank_vec n) i hv
  exact ⟨b j,b.orthonormal.1 j,h ▸ b.orthonormal.2 (show i ≠ j from by
    intro eq
    exact zero_ne_one (congrArg Fin.val eq))⟩

theorem common_contact_factor (hn : 2≤n) (hm : n≤m) (h : GlobalMinimum T) :
    ∃ y : Vec n, ‖y‖=1 ∧ ∀ x, ‖x‖=1 → Contact T x y := by
  have hn' : 0<n := by omega
  by_cases he : m=n ∧ Odd n
  · obtain ⟨rfl,ho⟩ := he
    obtain ⟨u,v,_,hv,_,hc⟩ := odd_contacts ho h
    obtain ⟨w,hw,hvw⟩ := perpendicular_unit hn hv
    exact ⟨w,hw,fun x hx => (hc x w hx hw).mpr (.inr hvw)⟩
  have hs := (global_iff_energy hn' hm h.1).mp h
  rw [capacity,ite_eq_right he] at hs
  have e := (energy_eq_iff hn' T).mp hs
  let y := standard n ⟨0,hn'⟩
  have hy : ‖y‖=1 := (standard n).orthonormal.1 _
  exact ⟨y,hy,fun x hx => ⟨hx,hy,by rw [e,hx,hy,one_mul,one_mul]⟩⟩

end
end StructureCompetition.BinaryMode
