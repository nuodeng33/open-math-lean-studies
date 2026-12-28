module

public import StructureCompetition.PencilSelection.Stability

/-!
# Upper dimensions for varying squared spaces

ONE-DIRECTION-SHARED.md §1. Each new column already in the old
product span saves one dimension in the new product span.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Sized (V : Reg) (n : ℕ) : Prop := FiniteDimensional ℝ V ∧ finrank ℝ V ≤ n

variable {V U : Reg} {f : ℝ[X]} {m n : ℕ}

lemma Sized.subset (h : Sized V n) (he : U ≤ V) : Sized U n := by
  have := h.1
  exact ⟨finiteDimensional_of_le he,(Submodule.finrank_mono he).trans h.2⟩

lemma Sized.addColumn (h : Sized V n) (p : ℝ[X]) : Sized (augment V p) (n+1) := by
  have := h.1
  exact ⟨inferInstance,(rank_augment_le _).trans (Nat.add_le_add_right h.2 1)⟩

def mixed (V : Reg) (f : ℝ[X]) : Reg := V.map (LinearMap.mulLeft ℝ f)

lemma mixed_mem {p : ℝ[X]} (h : p ∈ V) : f*p ∈ mixed V f :=
  Submodule.mem_map.mpr ⟨p,h,rfl⟩

theorem square_augment_le :
    augment V f * augment V f ≤ augment (V*V ⊔ mixed V f) (f*f) := by
  apply Submodule.mul_le.mpr
  intro p hp q hq
  obtain ⟨x,hx,a,rfl⟩ := mem_augment.mp hp
  obtain ⟨y,hy,b,rfl⟩ := mem_augment.mp hq
  rw [show (x+a • f)*(y+b • f) = x*y + a • (f*y) + b • (f*x) + (a*b) • (f*f) by
    simp only [smul_eq_C_mul,map_mul]; ring]
  let S := V*V ⊔ mixed V f
  exact (augment S (f*f)).add_mem (old_mem (S.add_mem (S.add_mem
    (mem_sup_left (mul_mem_mul hx hy)) (S.smul_mem a (mem_sup_right (mixed_mem hy))))
      (S.smul_mem b (mem_sup_right (mixed_mem hx)))))
    ((augment S (f*f)).smul_mem _ (new_mem _ _))

theorem square_size (h : Sized V m) (hs : Sized (V*V) n)
    (k : ℕ) (hk : k ≤ finrank ℝ ↥((V*V) ⊓ mixed V f)) :
    Sized (augment V f * augment V f) (n+m+1-k) := by
  have := h.1
  have := hs.1
  have hm : Sized (mixed V f) m :=
    ⟨by unfold mixed; infer_instance,(Submodule.finrank_map_le _ _).trans h.2⟩
  have := hm.1
  have hu : Sized (V*V ⊔ mixed V f) (n+m-k) := by
    refine ⟨inferInstance,?_⟩
    have ht := finrank_sup_add_finrank_inf_eq (V*V) (mixed V f)
    have hx := hs.2
    have hy := hm.2
    omega
  have hk' : k ≤ n+m := by
    have ht := finrank_sup_add_finrank_inf_eq (V*V) (mixed V f)
    have hx := hs.2
    have hy := hm.2
    omega
  rw [show n+m+1-k = n+m-k+1 by omega]
  exact (hu.addColumn _).subset square_augment_le

theorem square_step (h : Sized V m) (hs : Sized (V*V) n) (hv : 1 ∈ V)
    (hf : f ∈ V*V) : Sized (augment V f * augment V f) (n+m) := by
  by_cases he : f = 0
  · simpa [he,augment] using
      (show Sized (V*V) (n+m) from ⟨hs.1,hs.2.trans (Nat.le_add_right _ _)⟩)
  have := h.1
  have := hs.1
  have : FiniteDimensional ℝ (mixed V f) := by unfold mixed; infer_instance
  have hx : f ∈ mixed V f := by simpa using (mixed_mem (f := f) hv)
  have hk : (V*V) ⊓ mixed V f ≠ ⊥ := by
    intro hk
    have hp : f ∈ (V*V) ⊓ mixed V f := ⟨hf,hx⟩
    rw [hk,Submodule.mem_bot] at hp
    exact he hp
  exact square_size h hs 1 (Module.finrank_pos_iff.mpr (nontrivial_iff_ne_bot.mpr hk))

theorem first_size : Sized first 3 :=
  (show Sized initial 2 from ⟨inferInstance,rank_initial.le⟩).addColumn _

theorem first_square_size : Sized (first*first) 5 := by
  have h : Sized (ℝ ∙ (1:ℝ[X])) 1 := ⟨inferInstance,(finrank_span_singleton one_ne_zero).le⟩
  have hm : Sized ((ℝ ∙ (1:ℝ[X])) * (ℝ ∙ (1:ℝ[X]))) 1 := by
    rw [← Submodule.one_eq_span,Submodule.mul_one,Submodule.one_eq_span]
    exact h
  have hs : Sized (initial*initial) 3 := square_size h hm 0 (Nat.zero_le _)
  exact square_step ⟨inferInstance,rank_initial.le⟩ hs initial_one
    (by rw [pow_two]; exact mul_mem_mul initial_X initial_X)

lemma tilted_square (t : ℝ) : tilted t ∈ first*first := by
  have hx : (X^2:ℝ[X]) ∈ first := new_mem _ _
  have hl : (X:ℝ[X]) ∈ first := old_mem initial_X
  rw [tilted,show (X^4:ℝ[X]) = X^2*X^2 by ring,show (X^3:ℝ[X]) = X^2*X by ring]
  exact (first*first).add_mem (mul_mem_mul hx hx) (mul_C_mem _ (mul_mem_mul hx hl))

theorem drift_size (t : ℝ) : Sized (drift t) 4 := first_size.addColumn _

theorem drift_square_size (t : ℝ) : Sized (drift t * drift t) 8 :=
  square_step first_size first_square_size (old_mem initial_one) (tilted_square t)

end
end StructureCompetition.PencilSelection
