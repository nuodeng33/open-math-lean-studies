module

public import LogRank.EchoMass

/-! Bound all rows with a large one-sided label in a fixed real
space. The space can be chosen after seeing the entire selected table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y]

def attends (g : Y → Bool) (W : Submodule ℝ (Y → ℝ)) (s : ℕ) (w : Bool) :=
  ∃ v ∈ W, Fintype.card Y ≤ s*(univ.filter fun y => 0 < v y).card ∧
    ∀ y, 0 < v y → g y = w

def visible (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (s : ℕ) (w : Bool) :=
  univ.filter fun x => attends (f x) W s w

def price (r s k : ℕ) := 2*s*(length r s+1)^k

theorem positive (hc : Stable f d a) (hr : (bitMatrix f).rank ≤ r)
    {W : Submodule ℝ (Y → ℝ)} (hk : finrank ℝ W ≤ k)
    (hs : 0 < s) (w : Bool) :
    (visible f W s w).card * (bitMatrix f).rank ^ a ≤ price r s k * Fintype.card X := by
  let _ := hc.right
  let U := visible f W s w
  let A := U.image f
  have hi : Fintype.card ↥A ≤ 2^r := by
    let e (g : A) : Set.range f := ⟨g.val,
      (mem_image.mp g.property).imp (fun _ h => h.2)⟩
    have hj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun v : Set.range f => v.val) h)
    exact (Fintype.card_le_of_injective e hj).trans ((row_card f).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
  have hh (g : A) : attends g.val W s w := by
    obtain ⟨x,hx,he⟩ := mem_image.mp g.property
    rw [← he]
    exact (mem_filter.mp hx).2
  choose v hv hb he using hh
  let M := Matrix.of v
  have hm : M.rank ≤ k := by
    rw [← finrank_span_range_row]
    apply le_trans _ hk
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hv i
  obtain ⟨L,J,hl,hu,hp⟩ := predict hr (M := M) hi hm hs w hb
  apply le_trans _ (Nat.mul_le_mul_right (Fintype.card X) (Nat.mul_le_mul_left (2*s) hl))
  apply covered hc _ hp
  intro x hx
  exact hu x ⟨⟨_,mem_image_of_mem f hx⟩,he _⟩

end LogRank.Echo
