import QCoverMatrix

namespace QCover
abbrev Test (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
   V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K

namespace Data
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Data K V)

def orbit (A : Module.End K V) : Prop :=
  A = 1 ∨ A = D.i ∨ A = D.j ∨ A = D.i.comp D.j

/-- The four positive graph coefficients suffice on the sign summand.
Negating one group element simply negates the corresponding generator. -/
def grid : Set (V → V → V → V → K) :=
  {F | ∃ A C, D.orbit A ∧ D.orbit C ∧
    (F = (fun u v z w => D.B (A u) v * D.B (C z) w) ∨
     F = (fun u v z w => D.B (A u) z * D.B (C v) w) ∨
     F = (fun u v z w => D.B (A z) v * D.B (C u) w))}

def elementary (F : V → V → V → V → K) : Prop :=
  ∃ a b c : K, ∀ x y z w : D.M, F x y z w =
      a * D.b x y * D.b z w + b * D.b x z * D.b y w + c * D.b z y * D.b x w

variable [CharZero K]

theorem orbitEval {A : Module.End K V} (h : D.orbit A) :
    ∃ t : K, ∀ x y : D.M, D.B (A x) y = t * D.b x y := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0,fun x y => by rw [one_apply_eq_self,D.isotropic,zero_mul]⟩
  · exact ⟨0,fun x y => by rw [D.first,map_smul,LinearMap.smul_apply,D.isotropic,
      smul_zero,zero_mul]⟩
  · exact ⟨1,fun x y => by rw [D.bRule,one_mul]⟩
  · refine ⟨-D.z,fun x y => ?_⟩
    rw [LinearMap.comp_apply,D.second,map_neg,LinearMap.neg_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,neg_mul,D.bRule]

theorem compress {F : V → V → V → V → K} (hf : F ∈ Submodule.span K D.grid) :
    D.elementary F := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨A,C,hA,hC,shape⟩ := hf
    obtain ⟨a,ha⟩ := D.orbitEval hA
    obtain ⟨c,hc⟩ := D.orbitEval hC
    rcases shape with rfl|rfl|rfl
    · refine ⟨a*c,0,0,fun x y z w => ?_⟩
      simp only [ha,hc]
      ring
    · refine ⟨0,a*c,0,fun x y z w => ?_⟩
      simp only [ha,hc]
      ring
    · refine ⟨0,0,a*c,fun x y z w => ?_⟩
      simp only [ha,hc]
      ring
  | zero =>
    refine ⟨0,0,0,fun x y z w => ?_⟩
    simp
  | add f g _ _ hf hg =>
    obtain ⟨a,b,c,h⟩ := hf
    obtain ⟨l,m,n,k⟩ := hg
    refine ⟨a+l,b+m,c+n,fun x y z w => ?_⟩
    simp only [Pi.add_apply,h,k]
    ring
  | smul t f _ hf =>
    obtain ⟨a,b,c,h⟩ := hf
    refine ⟨t*a,t*b,t*c,fun x y z w => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,h]
    ring

end Data
end QCover
