module

public import LogRank.DriftActual
public import LogRank.RillRunInitial
public import LogRank.BlendInfimum
public import LogRank.Growth

/-! Initialize the observations directly on an arbitrary finite Boolean table without losing input labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

open LogRankConjecture Blend Refine
variable [Fintype X] [Fintype Y] {g : X → Y → Bool} {m K q n l : ℕ}

theorem initial (hr : (commMatrix g).rank ≤ r) (hk : 1 ≤ k)
    (hm : r+1 ≤ 2^m) :
    ∃ (i : ℕ) (z : X → Fin i → ℝ) (f : X → Y → Key (Fin i) (2*k) → ℝ),
      i ≤ r+1 ∧ (∀ x, en (z x) ≤ 1) ∧ (∀ x, listRank (f x) ≤ r+1) ∧
      ∀ x y, Normalized g z (fun _ => univ) 2 m k x y (f x y) ∧ Low (fun _ => 1) k (f x y) := by
  have hr' := (Paths.signed_rank g).trans (Nat.add_le_add_right hr 1)
  obtain ⟨i,a,w,hd,ha,hw,ht⟩ := (initial_price g).short
  have hp (x : X) (y : Y) : Fits g a (fun _ => 1) 2 m k k x y := by
    apply fits_start
    apply Represents.extend (k := 1) hk
    refine ⟨place (letter (Fin i)) (w y),place_out _ _ (no_letter (Fin i)),?_,?_⟩
    · rw [en_place]
      apply (hw y).trans
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (Nat.add_le_add_right hr 1).trans hm) _
    intro j
    rw [read_letters,sub_dotProduct,ht,ht]
  choose f hF h using fun x =>
    Grade.normalize (T := fun _ => univ) (by decide : 2 ≤ 2) x (fun y _ => hp x y)
  exact ⟨i,a,f,hd.trans_le hr',ha,fun x => (hF x).trans hr',h⟩

def demand (r : ℕ) := (r+1)^2+(r+1)

def widthBill (r K : ℕ) := 2*height (demand r)+16001*height K

set_option exponentiation.threshold 17000 in
theorem width_bound (r K : ℕ) :
    (demand r+1)^2*K^16001 ≤ 2^(widthBill r K) := by
  rw [widthBill,pow_add,mul_comm 2 (height _),pow_mul 2 (height _) 2,
    mul_comm 16001 (height _),pow_mul 2 (height K) 16001]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (lt_two_height (demand r)) _)
    (Nat.pow_le_pow_left (lt_two_height K).le 16001)

end LogRank.Drift
