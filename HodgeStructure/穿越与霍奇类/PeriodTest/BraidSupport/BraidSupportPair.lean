import BraidSupportGraph

namespace BraidSupport

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

structure Pairing (V : Type*) [AddCommGroup V] [Module ℚ V] where
  form : V ≃ₗ[ℚ] Module.Dual ℚ V
  alt : ∀ u, form u u = 0

theorem Pairing.flip (Q : Pairing V) (u v : V) : Q.form u v = - Q.form v u := by
  have h := Q.alt (u+v)
  simp only [map_add, LinearMap.add_apply, Q.alt] at h
  linarith only [h]

theorem scaled (Q : Pairing V) (v : V) (f : Module.Dual ℚ V)
    (h : ∀ x y, Q.form (x + f x • v) (y + f y • v) = Q.form x y)
    (hv : v ≠ 0) (hf : ∃ x, f x ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Q.form v x = c * f x := by
  obtain ⟨y,hy⟩ := hf
  have he (x : V) : Q.form v x = (Q.form v y / f y) * f x := by
    have hx := h x y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Q.alt v] at hx
    rw [Q.flip x v] at hx
    rw [div_mul_eq_mul_div, eq_div_iff hy]
    linarith only [hx]
  refine ⟨_,?_,he⟩
  intro hz
  apply hv
  apply Q.form.injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  rw [he, hz, zero_mul]
  rfl

variable {Z : Type*}

theorem incoming [Nontrivial Z] {c : Z → Z → ℚ} (h : Joined c) (u : Z) :
    ∃ v, c v u ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne u
  rcases (h v u).cases_tail with he | ⟨k,_,hk⟩
  · exact (hv he.symm).elim
  · exact ⟨k,hk.2⟩

theorem span_directions (Q : Pairing V) (v : Z → V) (f : Z → Module.Dual ℚ V)
    (he : ∀ i, ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Q.form (v i) x = c * f i x)
    (hk : ∀ x, (∀ i, f i x = 0) → x = 0) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro l hl
  obtain ⟨x,rfl⟩ := Q.form.surjective l
  have hzero : x = 0 := by
    apply hk
    intro i
    have hm : v i ∈ Submodule.span ℚ (Set.range v) :=
      Submodule.subset_span (Set.mem_range_self i)
    have ha := (Submodule.mem_dualAnnihilator _).mp hl (v i) hm
    obtain ⟨c,hc,heq⟩ := he i
    apply (mul_eq_zero.mp ?_).resolve_left hc
    rw [← heq x,Q.flip,ha,neg_zero]
  rw [hzero, map_zero]
  exact Submodule.zero_mem _

end BraidSupport
