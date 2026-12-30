module

public import LogRank.TurnsPad
public import LogRank.TurnsSend

/-! Worst-case depth when the number of speaker changes is bounded in the original protocol tree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

/-- A symmetric hard table of exactly the prescribed real rank works
against all binary trees of either starting order. -/
theorem tree_hard (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : X → X → Bool),
      Function.swap f = f ∧ (commMatrix f).rank = r ∧
      detCommComplexity f ≤ 2*height r+1 ∧
      ∀ P : Protocol X X, P.eval = f → switches P ≤ k →
        ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*P.depth := by
  obtain ⟨X,_,_,f,ht,hf,hd,hh⟩ := hard_rank hk hr
  refine ⟨X,inferInstance,inferInstance,f,ht,hf,hd,?_⟩
  intro P he hc
  have hp := of_switches hc (le_refl P.depth)
  rw [he] at hp
  obtain ⟨w,hw,hl,_⟩ := hh (List.replicate k P.depth) List.length_replicate.le hp
  rwa [← (List.mem_replicate.mp hw).2]

/-- A common depth for all tables with rank exactly r. Each table can
choose its own tree. Its branching may depend on the full transcript. -/
def Handles (k r d : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool), (commMatrix f).rank = r →
    ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d ∧ switches P ≤ k

def cost (k r : ℕ) := sInf {d | Handles k r d}

theorem price_handles (hk : 1 ≤ k) (r : ℕ) : Handles k r (price k r+1) := by
  obtain ⟨l,hl,hu,hs⟩ := realizes hk r
  rw [← hs,← hl]
  intro X Y _ _ f hr
  exact hu.tree hr.le

theorem cost_le (hk : 1 ≤ k) (r : ℕ) : cost k r ≤ price k r + 1 :=
  Nat.sInf_le (s:={d | Handles k r d}) (price_handles hk r)

theorem optimal (hk : 1 ≤ k) (r : ℕ) : Handles k r (cost k r) :=
  Nat.sInf_mem (s:={d | Handles k r d}) ⟨_,price_handles hk r⟩

theorem cost_floor (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*cost k r := by
  obtain ⟨X,_,_,f,_,hf,_,hh⟩ := tree_hard hk hr
  obtain ⟨P,he,hd,hc⟩ := optimal hk r X X f hf
  exact (hh P he hc).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity))

end LogRank.Turns
