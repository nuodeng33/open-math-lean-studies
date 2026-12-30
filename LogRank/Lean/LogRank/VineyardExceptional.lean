module

public import LogRank.VineyardTable
public import LogRank.EchoSelect

/-! The same selected rows distinguish almost all actual columns of a communication-hard subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {f : X → Y → Bool} {U : Finset X} {S : Finset ↥U}
    {u : ↥U → I → ℝ} {a : ℕ}

def exceptions (f : X → Y → Bool) {U : Finset X} (S : Finset ↥U) :=
  univ.filter fun y => ∀ x ∈ S, ∀ x' ∈ S, f x y = f x' y

def reading (f : X → Y → Bool) (U : Finset X) (y : Y) (i : ↥U) := Paths.signed f i y

omit [Fintype Y] in
theorem Model.affine (h : Model f k n D θ U u S) (y : Y) :
    ∃ (b : I → ℝ) (t : ℝ), ∀ x ∈ S, reading f U y x = t + u x ⬝ᵥ b := by
  obtain ⟨b,_,he⟩ := h.sign
  exact ⟨b y,0,fun x _ => by rw [zero_add,he]; rfl⟩

theorem Model.trace (h : Model f k n D θ U u S) {y : Y} (hy : y ∉ exceptions f S) :
    Trace u S (reading f U y) := by
  refine ⟨h.affine y,fun x _ => ?_,?_⟩
  · cases hh : f x y <;> simp [reading,Paths.signed,hh]
  have hn : ¬ ∀ x ∈ S, ∀ x' ∈ S, f x y = f x' y := fun hc =>
    hy (mem_filter.mpr ⟨mem_univ _,hc⟩)
  push Not at hn
  obtain ⟨i,hi,j,hj,hij⟩ := hn
  refine ⟨i,hi,j,hj,?_⟩
  cases hr : f i y <;> cases hs : f j y <;> simp_all [reading,Paths.signed] <;> norm_num

omit [Fintype X] in
theorem exception_rank (f : X → Y → Bool) {U : Finset X} (S : Finset ↥U) :
    stableRank (block f (ambient S) (exceptions f S)) ≤ 1 := by
  obtain h | h := S.eq_empty_or_nonempty
  · subst S
    refine max_le le_rfl ((rank_le_card_height _).trans ?_)
    rw [Fintype.card_coe,stable_ambient_card,card_empty]
    omega
  obtain ⟨x,hx⟩ := h
  let y : ↥(exceptions f S) → ℝ := fun j => bitMatrix f x j
  have he : bitMatrix (block f (ambient S) (exceptions f S)) =
      vecMulVec (fun _ => (1:ℝ)) y := by
    ext i j
    obtain ⟨p,hp,hv⟩ := mem_ambient.mp i.property
    have hh : f i j = f x j := by
      rw [← hv]
      exact (mem_filter.mp j.property).2 p hp x hx
    simp [vecMulVec_apply,y,block,hh]
  rw [stableRank,he]
  exact max_le le_rfl (rank_vecMulVec_le _ _)

end LogRank.Vineyard
