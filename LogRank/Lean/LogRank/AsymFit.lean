module

public import LogRank.AsymStart

/-! Separate the loss of marked cells from the dimension of the common row space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Matrix Jet Rounds Compression Grade Blend
set_option exponentiation.threshold 10000

variable [Fintype X] [Fintype Y] [Nonempty Y]

/-- All n reductions pay the short base for retention. Only the resulting
alphabet and row radius are passed to the terminal test at the large base. -/
theorem fit (h : Capacity n k v b) (hr : (commMatrix f).rank+1 ≤ b^n) :
    ∃ (Z : Type) (_ : Fintype Z) (w : X → Z → ℝ) (P : X → Finset Y) (C : ℕ),
      Counts b (2*k*n) (fun _ => univ) P ∧
      C ≤ v^n ∧ Fitted f w P (v^n) 10 (lastLength n k) C := by
  obtain ⟨d,z,hz⟩ := start h hr
  obtain ⟨V,inst,u,z',U,hC,_,hu,hW,_,hen,hrep⟩ :=
    iterate_split h.pos h.base h.power h.support ((Paths.signed_rank _).trans hr)
      le_rfl h.length hz
  rw [Nat.zero_add] at hen
  refine ⟨Alphabet z',inferInstance,activeRows z',U,_,hC,h.letters,?_⟩
  refine ⟨(hW.card h.two hu).trans (Nat.pow_le_pow_left h.larger _),?_,?_⟩
  · exact fun x => (active_rows_en z' x).trans ((hen x).trans h.radius)
  intro x y hy
  obtain ⟨a,ha,he,hv⟩ := active_represents (hrep x y hy).represents
  exact ⟨a,ha,he.trans (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h.larger) _) _),hv⟩

end LogRank.Asym
