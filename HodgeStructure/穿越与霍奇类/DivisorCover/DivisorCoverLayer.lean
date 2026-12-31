import DivisorCoverTri

noncomputable section
namespace DivisorCover
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {p r : ℕ} {c : Sym (Fin r) p → K} {height : Sym (Fin r) p → ℕ}

theorem full_iff {I : Type*} {x y : I → V} {c : I → K} {a : I → ℕ}
    (h : triangular K ⊥ a c x y) (hc : ∀ i, c i ≠ 0) :
    span K (Set.range y) = ⊤ ↔ span K (Set.range x) = ⊤ := by
  have t := same_span h hc
  rw [bot_sup_eq,bot_sup_eq] at t
  rw [t]

def allowed (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    {r p : ℕ} (a : Sym (Fin r) p → ℕ) (c : Sym (Fin r) p → K) :=
  ∃ x : Sym (Fin r) p → V, ∀ y, triangular K ⊥ a c x y → span K (Set.range y) = ⊤

theorem any_errors [FiniteDimensional K V] (hc : ∀ i, c i ≠ 0) :
    allowed K V height c ↔ finrank K V ≤ (r+p-1).choose p := by
  rw [← exact_count]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,(full_iff (y:=fun i => c i • x i) (x:=x) (a:=height) ?_ hc).mp
      (hx (fun i => c i • x i) ?_)⟩ <;> intro i <;> simp
  · rintro ⟨x,hx⟩
    exact ⟨x,fun y h => (full_iff h hc).mpr hx⟩

end DivisorCover
