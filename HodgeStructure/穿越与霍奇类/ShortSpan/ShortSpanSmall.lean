import ShortSpanSaturate

namespace ShortSpan

open Module

variable {I G : Type*} [Fintype I] [Group G]

def action (ρ : G →* Equiv.Perm I) (g : G) : (I → ℚ) →ₗ[ℚ] I → ℚ where
  toFun x i := x (ρ g i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbit (ρ : G →* Equiv.Perm I) (a : I → ℤ) (g : G) (i : I) := a (ρ g i)

variable (ρ : G →* Equiv.Perm I) (a : I → ℤ)

theorem reindex (g h : G) (x : I → ℚ) :
    form (orbit ρ a h) (action ρ g x) = form (orbit ρ a (h*g⁻¹)) x := by
  change (∑ i, (a (ρ h i) : ℚ) * x (ρ g i)) =
    ∑ i, (a (ρ (h*g⁻¹) i) : ℚ) * x i
  rw [← Equiv.sum_comp (ρ g) (fun i => (a (ρ (h*g⁻¹) i) : ℚ) * x i)]
  simp

theorem full_stable (g : G) {x : I → ℚ} (h : x ∈ full (orbit ρ a)) :
    action ρ g x ∈ full (orbit ρ a) := by
  rw [full_test] at h ⊢
  intro j
  rw [reindex]
  exact h _

theorem short_stable {N : ℕ} (g : G) :
    short (orbit ρ a) N ≤ (short (orbit ρ a) N).comap (action ρ g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z, ⟨hz,hb⟩, rfl⟩
  change action ρ g (lift z) ∈ short (orbit ρ a) N
  exact Submodule.subset_span ⟨orbit ρ z g, ⟨full_stable ρ a g hz, fun i => hb (ρ g i)⟩, rfl⟩

def actOnFull (g : G) : full (orbit ρ a) →ₗ[ℚ] full (orbit ρ a) :=
  LinearMap.codRestrict _ ((action ρ g).domRestrict _) fun x => full_stable ρ a g x.property

def small (N : ℕ) := (short (orbit ρ a) N).comap (full (orbit ρ a)).subtype

theorem small_stable (N : ℕ) (g : G) :
    small ρ a N ≤ (small ρ a N).comap (actOnFull ρ a g) := by
  intro x hx
  exact short_stable ρ a g (show x.val ∈ short (orbit ρ a) N from hx)

theorem quotient_rank (N : ℕ) :
    finrank ℚ (full (orbit ρ a) ⧸ small ρ a N) = gap (orbit ρ a) N := by
  have he : finrank ℚ (small ρ a N) = finrank ℚ (short (orbit ρ a) N) :=
    (Submodule.comapSubtypeEquivOfLe inside).finrank_eq
  have := (small ρ a N).finrank_quotient_add_finrank
  unfold gap
  omega

end ShortSpan
