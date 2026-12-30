import HaloWitness
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

theorem has_inverse {x : Mirror k A} (h : piA x = 1) :
    x * (1+1-x) = 1 := by
  apply mirror_ext
  · simp [h]
  · intro t
    simp [h]

theorem reflect_unit (x : Mirror k A) (h : IsUnit (piA x)) : IsUnit x := by
  obtain ⟨a,ha⟩ := h.exists_right_inv
  have ht : piA (x*upA a)=1 := ha
  have hv := has_inverse ht
  rw [mul_assoc] at hv
  exact ⟨⟨x,_,hv,(mul_comm _ _).trans hv⟩,rfl⟩

def expand (z : Aug k A) : Aug k (Mirror k A) where
  res :=
    { toFun := fun x => z.res (piA x)
      map_zero' := by simp
      map_add' := by intros; simp
      map_one' := by simp
      map_mul' := by intros; simp
      commutes' := by
        intro r
        rw [Algebra.algebraMap_eq_smul_one,map_smul,first_one]
        simpa only [Algebra.algebraMap_eq_smul_one] using z.res.commutes r }
  units := fun x hx => reflect_unit x (z.units _ hx)

theorem same_gate (z : Aug k A) : nils (expand z) = gate k (nils z) := by
  ext
  exact Iff.rfl

end Mirror
end
end Sections
