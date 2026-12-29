module

public import RankCompetition.TR05.JetEdgeCredit
public import RankCompetition.TR05.JetEdgeClimb
public import RankCompetition.TR05.JetTriangleLiftPlenty

/-!
Two alternatives from the dimension estimates. No lower-format identifiability is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Edge

open Module RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open Replicate Plane
variable {d t k r : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}
variable {a b c j l w u z M P : ℕ}

/-- The total dimension bound suffices if there are at least two extra
axes or the one extra axis and the third-largest axis have enough room. -/
theorem choose_range (hn : ∀ j, 2 ≤ n j)
    (hT : (∑ j ∈ T, (n j-1)) = u)
    (hm : ∀ j ∈ T, n j ≤ a)
    (h₀ : 32 ≤ a ∨ 96 ≤ b) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : a+b-1 ≤ c) (hl : c < a+b-2+u)
    (hx : 5 ≤ T.card*a) :
    let P := a+b+c-2+u
    (P ≤ a*b*c ∧ a*b*c/P+1 ≤ a*b/2 ∧
      ∃ z, 0<z ∧ z ≤ T.card ∧ P*(P+z*a) ≤ z*(a*b*c)) ∨
      P^2*c ≤ (∏ j ∈ T, n j)*(a*b*c) := by
  intro P
  have hv : 0 < T.card := by by_contra! h;rw [show T.card=0 by omega,zero_mul] at hx;omega
  have h₁ : u ≤ T.card*(a-1) := by
    rw [← hT]
    simpa using sum_le_sum (s:=T) (f:=fun j => n j-1) (g:=fun _ => a-1)
      (fun j hj => Nat.sub_le_sub_right (hm j hj) _)
  have hd : u^2 ≤ 2*(∏ j ∈ T, n j)+(a-1)*u := by
    rw [← hT]
    exact Twin.pair_estimate (fun i _ => hn i) (fun j hj => by have := hm j hj;omega)
  by_cases h : b ≤ u
  · right
    have ht : 2 ≤ T.card := by
      by_contra! he
      have := Nat.mul_le_mul_right (a-1) (show T.card≤1 by omega)
      omega
    apply many h₀ ha hab h _ hl hd
    rw [← hT]
    exact Triangle.Lift.twice hn ht
  rcases (or_assoc.mpr (floor_option ha hab (by omega) (by omega) hl)) with hp|⟨rfl,hu⟩
  · left
    have h₂ : 3 ≤ a*b := le_trans (by decide : 3≤2*2) (Nat.mul_le_mul ha (ha.trans hab))
    have h₃ : P ≤ a*b*c := by
      have := Nat.mul_le_mul_right c h₂
      unfold P;omega
    refine ⟨h₃,floor_start (by omega) (by unfold P;omega) hp,?_⟩
    exact margin h₀ ha hab hc (by omega) hl hv h₁ hx
  exact Or.inr (triple_large (by omega) hu hl hd)

end RankCompetition.TR05.Jet.Edge
