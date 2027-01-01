import PgBracket

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [Fintype A] [DecidableEq A]
  {U W : Finset A} {i a b : A} {G : Subgroup (Perm (A × B))} {f : A → Perm B}

theorem bracket_triangle (hu : Shift G U i a (f a)) (hw : Shift G W i b (f b))
    (fi : f i = 1)
    (ha : a ∈ U) (hb : b ∈ W) (ia : i ≠ a) (ib : i ≠ b)
    (meet : ∀ j ∈ U, j ∈ W → j = i) :
    tri i a b ∈ level G f := by
  obtain ⟨g,s,hg,hs,gr,ga,v⟩ := hu
  obtain ⟨h,t,hh,ht,hr,hb',w⟩ := hw
  have aw : a ∉ W := fun h' => ia (meet _ ha h').symm
  have bu : b ∉ U := fun h' => ib (meet _ h' hb).symm
  have ab : a ≠ b := fun e => aw (e ▸ hb)
  have eq : move f (tri i a b) = g*h*g⁻¹*h⁻¹ := by
    apply Equiv.ext
    rintro ⟨x,y⟩
    rw [move_apply]
    by_cases c : x = i
    · subst x
      rw [tri_at ia ib, center ht hr gr (fun j z u => meet j u z)
        (show i ≠ t i by rw [hb']; exact ib) y, v, fi]
      simp
    by_cases p : x = a
    · subst x
      have ev : g⁻¹ (a,y) = (i,(f a)⁻¹ y) := by
        apply g.injective
        rw [v]
        simp
      rw [tri, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ib.symm ab.symm]
      simp only [Perm.mul_apply]
      rw [hr.inv (a,y) (Finset.mem_compl.mpr aw), ev, w]
      exact (gr _ (Finset.mem_compl.mpr bu)).symm
    by_cases q : x = b
    · subst x
      rw [tri, Perm.mul_apply, swap_apply_right, swap_apply_right, fi]
      have v' := center hs gr hr meet (show i ≠ s i by rw [ga]; exact ia) ((f b)⁻¹ y)
      rw [w] at v'
      apply (g*h*g⁻¹*h⁻¹)⁻¹.injective
      simpa [mul_assoc] using v'
    rw [outer hs ht gr hr meet c (by rw [ga]; exact p) (by rw [hb']; exact q)]
    rw [tri, Perm.mul_apply, swap_apply_of_ne_of_ne p q, swap_apply_of_ne_of_ne c p]
    simp
  change move f _ ∈ G
  rw [eq]
  exact G.mul_mem (G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg)) (G.inv_mem hh)

end Crown
