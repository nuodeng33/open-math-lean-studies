import BraidSupportBracket

namespace BraidSupport

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V]
  {Q : Pairing V} {v : Z → V} {H : Submodule ℚ (Module.End ℚ V)}

/-- Stability under commutation with the indicated rank-one operators. -/
def Stable (Q : Pairing V) (v : Z → V) (H : Submodule ℚ (Module.End ℚ V)) : Prop :=
  ∀ i T, T ∈ H → E Q (v i) * T - T * E Q (v i) ∈ H

theorem along_edge (hs : Stable Q v H) {i j : Z}
    (hi : E Q (v i) ∈ H) (hji : Q.form (v j) (v i) ≠ 0) :
    F Q (v j) (v i) ∈ H ∧ E Q (v j) ∈ H := by
  have hf := hs j _ hi
  rw [bracket_E, H.smul_mem_iff hji] at hf
  have he := hs j _ hf
  rw [bracket_F, Q.alt, zero_smul, zero_add, H.smul_mem_iff hji,
    F_self, H.smul_mem_iff (show (2 : ℚ) ≠ 0 by decide)] at he
  exact ⟨hf, he⟩

theorem all_E (hs : Stable Q v H)
    (hj : Joined (fun i j => Q.form (v j) (v i)))
    (i : Z) (hi : E Q (v i) ∈ H) (j : Z) : E Q (v j) ∈ H := by
  induction hj i j with
  | refl => exact hi
  | tail _ e ih => exact (along_edge hs ih e.2).2

theorem all_F (hs : Stable Q v H)
    (hj : Joined (fun i j => Q.form (v j) (v i)))
    (he : ∀ i, E Q (v i) ∈ H) (i j : Z) : F Q (v j) (v i) ∈ H := by
  induction hj i j with
  | refl =>
    rw [F_self]
    exact H.smul_mem _ (he _)
  | @tail a b _ e ih =>
    have hstep : Q.form (v b) (v a) ≠ 0 := e.2
    have hx := hs b _ ih
    rw [bracket_F] at hx
    have hsub := H.sub_mem hx (H.smul_mem (Q.form (v b) (v i))
      (along_edge hs (he a) hstep).1)
    rw [add_sub_cancel_right, H.smul_mem_iff hstep] at hsub
    exact hsub

theorem spread_F (hspan : Submodule.span ℚ (Set.range v) = ⊤)
    (u : V) (h : ∀ i, F Q u (v i) ∈ H) (y : V) : F Q u y ∈ H := by
  have hy : y ∈ Submodule.span ℚ (Set.range v) := by rw [hspan]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero =>
    rw [show F Q u 0 = 0 by ext; simp [F_val]]
    exact H.zero_mem
  | add x y _ _ hx hy =>
    rw [show F Q u (x + y) = F Q u x + F Q u y by
      ext; simp only [F_val, map_add, LinearMap.add_apply]; module]
    exact H.add_mem hx hy
  | smul a x _ hx =>
    rw [show F Q u (a • x) = a • F Q u x by
      ext; simp only [F_val, map_smul, LinearMap.smul_apply]; module]
    exact H.smul_mem _ hx

end BraidSupport
