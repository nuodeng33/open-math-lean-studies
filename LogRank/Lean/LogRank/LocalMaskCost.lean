module

public import LogRank.MaskScale

/-! An explicit distribution-free sufficient condition. It is
imposed on a sparse set of cells of a single sampled grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {f : X → Y → Bool} {u r : ℕ}

def Cheap (u : ℕ) (f : X → Y → Bool) (z : X → Z → ℝ) (x : X) (y : Y) :=
  ∃ (d : ℕ) (v : words Z d → ℝ), v ⬝ᵥ v ≤ 1 + u ∧ (features z 1 x d *ᵥ v) x = 1 ∧
    ∀ j, f j y ≠ f x y → (features z 1 x d *ᵥ v) j = 0

omit [Fintype X] [Fintype Y] in
theorem Cheap.cert {x : X} {y : Y} (hu : 0 < u) (h : Cheap u f z x y) :
    localMask z 1 x (fun i => signedBit (f i y)) ((4*(u:ℝ))⁻¹) := by
  obtain ⟨d,v,hv,hx,hs⟩ := h
  have hp : 0 < (u:ℝ) := by exact_mod_cast hu
  refine Or.inr ⟨by positivity,d,v,?_,hx,fun i h => hs i (fun he => h (congrArg _ he))⟩
  have he : 4*(4*(u:ℝ))⁻¹ = (u:ℝ)⁻¹ := by field_simp
  rw [he,inv_mul_le_iff₀ hp]
  linarith only [hv]

def Rich (u : ℕ) (f : X → Y → Bool) :=
  ∃ (a : ℕ) (z : X → Fin a → ℝ), a ≤ 2^u ∧ (∀ x, z x ⬝ᵥ z x ≤ u) ∧
    Fintype.card X * Fintype.card Y ≤ 2^u * population (Cheap u f z)

theorem Rich.sparse {g : Fin (2^screen u) → Fin (2^screen u) → Bool}
    (h : Rich u g) (hu : 32 ≤ u) (hr : height r ≤ u) :
    Sparse g (Grid.side (2*r) (screen u)) := by
  obtain ⟨a,z,ha,hz,he⟩ := h
  have hp : 0 < u := by omega
  refine ⟨a,5*u,40*u^2,2^u,2^(8*u),z,1,((4*(u:ℝ))⁻¹),Cheap u g z,by norm_num,
    by positivity,?_,rep_cost hp,fun _ _ h => h.cert hp,by positivity,he,
    width_ok hu hr,?_,?_⟩
  · intro x
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (hz x) (Nat.cast_nonneg (α := ℝ) u)]
  · rw [Fintype.card_fin]
    exact screen_width hu
  rw [Fintype.card_fin]
  exact screen_price hu ha

def RichLists (u : ℕ) (f : X → Y → Bool) :=
  ∀ (l : Fin (2^screen u) → X) (r : Fin (2^screen u) → Y),
    let g := fun i j => f (l i) (r j)
    Rich u g ∨ Rich u (Function.swap g)

theorem rich_lists_protocol (hu : 32 ≤ u) (hr : height (bitMatrix f).rank ≤ u)
    (h : RichLists u f) : Computes f (2^21*u^7) := by
  by_cases hz : (bitMatrix f).rank = 0
  · apply (computes_rank_succ f).weaken
    rw [hz,Nat.zero_add]
    have : 0 < u := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : Rule f (bitMatrix f).rank (screen u) :=
    fun l r => (h l r).imp (fun h => h.sparse hu hr) (fun h => h.sparse hu hr)
  exact (sparse_protocol he (Nat.pos_of_ne_zero hz) (screen_pos (by omega : 0 < u))
    le_rfl).weaken (task_bits hu hr)

end LogRank.Angle
