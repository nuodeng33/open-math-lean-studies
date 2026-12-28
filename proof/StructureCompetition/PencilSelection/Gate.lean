module

public import StructureCompetition.PencilSelection.Fourth

/-!
# One unrestricted extension of the prefix

Each new readout differs from one product by an old vector.
Any new vector independent modulo the old space generates the
whole extension, irrespective of the size of its scaling.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

variable {S R : Reg} {f : ℝ[X]}

theorem one_gate (h : Program S 1 R) : ∃ x ∈ S, ∃ y ∈ S, R = augment S (x*y) := by
  cases h with
  | gate g hx hy =>
    cases g
    exact ⟨_,hx,_,hy,rfl⟩

theorem gate_product (h : Program S 1 R) (hf : f ∈ R) : oneProduct S f := by
  obtain ⟨x,hx,y,hy,rfl⟩ := one_gate h
  obtain ⟨v,hv,c,rfl⟩ := mem_augment.mp hf
  refine ⟨C c * x,mul_C_mem _ hx,y,hy,?_⟩
  rwa [smul_eq_C_mul,mul_assoc,add_sub_cancel_right]

theorem gate_square (h : Program S 1 R) (ho : (1:ℝ[X]) ∈ S) : R ≤ S*S := by
  obtain ⟨x,hx,y,hy,rfl⟩ := one_gate h
  exact augment_le (within_square ho) (mul_mem_mul hx hy)

theorem gate_generated (h : Program S 1 R) (hf : f ∈ R) (hne : f ∉ S) :
    R = augment S f := by
  obtain ⟨x,hx,y,hy,rfl⟩ := one_gate h
  refine le_antisymm (augment_le le_sup_left ?_) (augment_le le_sup_left hf)
  obtain ⟨v,hv,c,rfl⟩ := mem_augment.mp hf
  have hc : c ≠ 0 := by intro he; apply hne; simpa [he] using hv
  let M := augment S (v+c • (x*y))
  have hz : v+c • (x*y) ∈ M := new_mem _ _
  simpa only [add_sub_cancel_left,inv_smul_smul₀ hc] using
    M.smul_mem c⁻¹ (M.sub_mem hz (old_mem hv))

variable {B : ℕ → Data} {V4 V5 : ℕ → Reg} {p : ℕ → ℝ[X]}

lemma A_outside : A ∉ origin.v := by
  rw [origin_v]
  exact above_bound (bounded_V P) (by rw [A_degree]; decide)

structure Chosen (B : ℕ → Data) (p : ℕ → ℝ[X]) : Prop where
  near : Near B
  limit : CoeffLimit p A
  real : ∀ᶠ n in atTop, oneProduct (B n).v (p n)

theorem Chosen.square (h : Chosen B p) :
    ∀ᶠ n in atTop, p n ∈ (B n).v*(B n).v := by
  filter_upwards [h.real] with n hn
  obtain ⟨x,hx,y,hy,he⟩ := hn
  have hb := within_square (e_v (B n) (D_one _)) he
  simpa only [sub_add_cancel] using
    ((B n).v*(B n).v).add_mem hb (mul_mem_mul hx hy)

theorem choose_fifth (hn : NormalPrefix P V4)
    (h₅ : ∀ᶠ n in atTop, Program (V4 n) 1 (V5 n)) (ha : Approaches V5 A) :
    ∃ B p, Chosen B p ∧ V4 =ᶠ[atTop] (fun n => (B n).v) ∧
      V5 =ᶠ[atTop] (fun n => augment (B n).v (p n)) := by
  obtain ⟨B,hb,he⟩ := normal_data hn
  obtain ⟨p,hp,hm⟩ := ha
  have hz := hb.track_v.stable.fresh hp A_outside
  refine ⟨B,p,⟨hb,hp,?_⟩,he,?_⟩
  · filter_upwards [he,h₅,hm] with n h h5 hmem
    rw [← h]
    exact gate_product h5 hmem
  · filter_upwards [he,h₅,hm,hz] with n h h5 hmem hf
    rw [← h] at hf ⊢
    exact gate_generated h5 hmem hf

end
end StructureCompetition.PencilSelection
