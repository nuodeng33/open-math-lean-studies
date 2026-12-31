import TorelliLinear

noncomputable section
namespace Torelli
open LinearMap Module

variable {E P G : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup P] [Module ℚ P] [Group G]

variable (ρ : G →* (E ≃ₗ[ℚ] E)) (π : E →ₗ[ℚ] P)

theorem move_mul (g h : G) (x : E) : ρ (g*h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

theorem move_one (x : E) : ρ 1 x = x := by
  rw [map_one]
  rfl

def orbitOf (x : E) := Set.range (fun g : G => ρ g x)

theorem in_orbit (x : E) (g : G) (y : orbitOf ρ x) : ρ g y.val ∈ orbitOf ρ x := by
  obtain ⟨_,h,rfl⟩ := y
  exact ⟨g*h,move_mul ρ g h x⟩

def shifts (x : E) (g : G) : orbitOf ρ x ≃ orbitOf ρ x where
  toFun y := ⟨_,in_orbit ρ x g y⟩
  invFun y := ⟨_,in_orbit ρ x g⁻¹ y⟩
  left_inv y := Subtype.ext (show ρ g⁻¹ (ρ g y.val) = y.val from
    by rw [← move_mul,inv_mul_cancel,move_one])
  right_inv y := Subtype.ext (show ρ g (ρ g⁻¹ y.val) = y.val from
    by rw [← move_mul,mul_inv_cancel,move_one])

theorem orbit_zero (survives : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (trivial : ∀ g x, π (ρ g x) = π x) (x : E) (h : (orbitOf ρ x).Finite) :
    π x = 0 := by
  let _ := h.fintype
  have hne : Nonempty (orbitOf ρ x) := ⟨⟨ρ 1 x,1,rfl⟩⟩
  let u := fun t : orbitOf ρ x => t.val
  have hx : ∀ i, π (u i) = π x := by
    rintro ⟨_,g,rfl⟩
    exact trivial g x
  have hs : ∑ i, u i = 0 := by
    apply survives
    intro g
    rw [map_sum]
    exact Equiv.sum_comp (shifts ρ x g) u
  have ht := congrArg π hs
  rw [map_zero,map_sum] at ht
  simp_rw [hx,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ] at ht
  exact (smul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end Torelli
