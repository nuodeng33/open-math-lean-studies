module

public import StructureCompetition.PencilSelection.Gate

/-!
# The square of the fifth space

ONE-DIRECTION-SHARED.md §4 and THREE-SHARED.md §§3 and 5.
The six additional pivots at the limit are 25, 26, 28, 32, 36, 48.
The proof allows the fifth generator and all earlier registers to vary.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

def Data.wide (D : Data) (a : ℝ[X]) : Table :=
  ⟨D.v*D.v,[a*a,a*D.t,a*D.h,a*D.q,a*X^2,a*X]⟩

abbrev wideDegrees := 48::36::32::28::26::25::fullDegrees

variable {B : ℕ → Data} {D : Data} {V4 V5 : ℕ → Reg} {p : ℕ → ℝ[X]} {f : ℝ[X]}

theorem Chosen.wideFit (h : Chosen B p) :
    Fitted (fun n => (B n).wide (p n)) (origin.wide A) wideDegrees := by
  have h₀ := fitted_base (h.near.square_track.congr (V := fun n => (B n).v*(B n).v)
    EventuallyEq.rfl (show V*V = origin.v*origin.v by rw [origin_v]))
  have hx : (A*X).natDegree = 25 := by rw [natDegree_mul_X,A_degree]; exact A_monic.ne_zero
  have hs : (A*X^2).natDegree = 26 := by rw [natDegree_mul_X_pow,A_degree]; exact A_monic.ne_zero
  have hq : (A*origin.q).natDegree = 28 := by
    rw [origin_q,natDegree_mul_X_pow,A_degree]
    exact A_monic.ne_zero
  have hh : (A*H).natDegree = 32 := by
    rw [A_monic.natDegree_mul (monic_H P),A_degree,degree_H]
  have ht : (A*T).natDegree = 36 := by
    rw [A_monic.natDegree_mul (monic_T P),A_degree,degree_T]
  have ha : (A*A).natDegree = 48 := by rw [A_monic.natDegree_mul A_monic,A_degree]
  have h₁ := h₀.step (h.limit.mul (limit_const X)) hx (by decide) (by decide)
  have h₂ := h₁.step (h.limit.mul (limit_const (X^2))) hs (by decide) (by decide)
  have h₃ := h₂.step (h.limit.mul h.near.quartic) hq (by decide) (by decide)
  have h₄ := h₃.step (h.limit.mul h.near.octic) hh (by decide) (by decide)
  have h₅ := h₄.step (h.limit.mul h.near.fourth) ht (by decide) (by decide)
  exact h₅.step (h.limit.mul h.limit) ha (by decide) (by decide)

theorem wide_le (D : Data) (a : ℝ[X]) :
    (D.wide a).space ≤ augment D.v a * augment D.v a := by
  have hh := square_mono (show D.v ≤ augment D.v a from le_sup_left)
  have hm (g : ℝ[X]) (hg : g ∈ D.v) : a*g ∈ augment D.v a * augment D.v a :=
    mul_mem_mul (new_mem _ _) (old_mem hg)
  have h₁ := augment_le hh (hm _ (e_v D (D_X D)))
  have h₂ := augment_le h₁ (hm _ (e_v D (D_S D)))
  have h₃ := augment_le h₂ (hm _ (e_v D (D_Q D)))
  have h₄ := augment_le h₃ (hm _ (u_v D (D_H D)))
  have h₅ := augment_le h₄ (hm _ (D_T D))
  exact augment_le h₅ (mul_mem_mul (new_mem _ _) (new_mem _ _))

theorem Valid.wide_size (h : Valid D) (hf : f ∈ D.v*D.v) :
    Sized (augment D.v f * augment D.v f) 23 :=
  square_step (((drift_size D.τ).addColumn _).addColumn _) h.v_size (e_v D (D_one D)) hf

theorem Chosen.wide_eq (h : Chosen B p) :
    ∀ᶠ n in atTop, ((B n).wide (p n)).space =
      augment (B n).v (p n) * augment (B n).v (p n) := by
  refine h.wideFit.track.eq ?_ (Eventually.of_forall fun _ => wide_le _ _)
  filter_upwards [h.near.valid,h.square] with n hv hf
  exact hv.wide_size hf

theorem Chosen.wide_origin (h : Chosen B p) :
    (origin.wide A).space = augment V A * augment V A := by
  have ha : A ∈ origin.v*origin.v := by rw [origin_v]; exact A_square
  exact (h.wideFit.track.size.eq (origin_valid.wide_size ha) (wide_le _ _)).trans
    (by rw [origin_v])

theorem fifth_square_limit (hn : NormalPrefix P V4)
    (h5 : ∀ᶠ n in atTop, Program (V4 n) 1 (V5 n))
    (ha : Approaches V5 A) (hf : Approaches (fun n => V5 n * V5 n) f) :
    f ∈ augment V A * augment V A := by
  obtain ⟨B,p,h,_,he⟩ := choose_fifth hn h5 ha
  have ht : Tracked (fun n => V5 n*V5 n) (augment V A * augment V A) wideDegrees := by
    refine h.wideFit.track.congr ?_ h.wide_origin
    filter_upwards [he,h.wide_eq] with n hn hg
    rw [hn,hg]
  exact ht.stable.closed hf

end
end StructureCompetition.PencilSelection
