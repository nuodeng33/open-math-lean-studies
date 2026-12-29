module

public import LogRank.BoardClimb

/-! A fixed mixed test determines the entire one-coordinate restriction up to one bit at all but two coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}

def delta (g : Row s X → B → Bool) (z w : B) (j : Fin s) (p : Fin 4 → X) :=
  bitMatrix g (j,p) z - bitMatrix g (j,p) w

theorem unit_interval (z w : B) (j : Fin s) (p : Fin 4 → X) :
    -1 ≤ delta g z w j p ∧ delta g z w j p ≤ 1 := by
  unfold delta
  rw [bitMatrix_apply,bitMatrix_apply]
  split_ifs <;> norm_num

def label (x₀ : X) (g : Row s X → B → Bool) := (answers (bitMatrix g) (mixed s x₀)).col

theorem increments {z w : B} {x₀ : X} (he : label x₀ g z = label x₀ g w)
    (j : Fin s) (i : Fin 4) (x : X) (p : Fin 4 → X) :
    delta g z w j (Function.update p i x) - delta g z w j (Function.update p i x₀) =
    delta g z w j (axis x₀ i x) - delta g z w j (fun _ => x₀) := by
  have hh := congrFun he ((j,p),i,x)
  simp only [label,answers,col,transpose_apply,of_apply,mixed,LinearMap.coe_mk,AddHom.coe_mk] at hh
  unfold delta
  linarith only [hh]

theorem bit_separation (u v x y : Bool) (h : (u ^^ v) ≠ (x ^^ y)) :
    let a := (if u then (1:ℝ) else 0) - (if v then 1 else 0)
    let b := (if x then (1:ℝ) else 0) - (if y then 1 else 0)
    a+1 ≤ b ∨ b+1 ≤ a := by
  cases u <;> cases v <;> cases x <;> cases y <;> simp at h <;> norm_num

theorem axis_equal {z w : B} {x₀ : X} (he : label x₀ g z = label x₀ g w)
    (j : Fin s) (i : Fin 4) (hi : ¬ Rise (delta g z w j) i) (x : X) :
    (g (j,axis x₀ i x) z ^^ g (j,axis x₀ i x) w) =
    (g (j,fun _ => x₀) z ^^ g (j,fun _ => x₀) w) := by
  by_contra hn
  have h : delta g z w j (axis x₀ i x) + 1 ≤ delta g z w j (fun _ => x₀) ∨
      delta g z w j (fun _ => x₀) + 1 ≤ delta g z w j (axis x₀ i x) :=
    bit_separation _ _ _ _ hn
  apply hi
  rcases h with hl | hr
  · exact ⟨x,x₀,fun p => by linarith! only [hl,increments he j i x p]⟩
  exact ⟨x₀,x,fun p => by linarith! only [hr,increments he j i x p]⟩

end LogRank.Switchboard
