module

public import LogRank.GateAverage

/-! Each fixed leaf costs at most one in the numerator. All other
leaves may have arbitrary independent Boolean distributions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

def bias (u : Leaf n → Bool → Bool) : ℝ :=
  avg fun z : Leaf n → Bool => sign (tree n (fun k => u k (z k)))

theorem bias_succ (u : Leaf (n+1) → Bool → Bool) :
    bias u = mix (bias (sub u 0)) (bias (sub u 1)) (bias (sub u 2)) (bias (sub u 3)) := by
  let v (i : Fin 4) (z : Leaf n → Bool) := tree n (fun k => sub u i k (z k))
  apply Eq.trans _ (avg_quad v)
  apply avg_equiv (split Bool)
  intro z
  rw [tree]
  rfl

theorem bias_le (u : Leaf n → Bool → Bool) : |bias u| ≤ 1 := by
  have hp {Z : Type} [Fintype Z] [Nonempty Z] (g : Z → Bool) :
      |avg (fun z => sign (g z))| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · apply (avg_const Z (-1)).symm.le.trans
      exact avg_le fun z => by unfold sign; split <;> norm_num
    apply le_trans _ (avg_const Z 1).le
    exact avg_le fun z => by unfold sign; split <;> norm_num
  exact hp (fun z : Leaf n → Bool => tree n fun k => u k (z k))

theorem sum_leaf (f : Leaf (n+1) → ℝ) :
    ∑ i, f i = ∑ i : Fin 4, ∑ j, sub f i j := by
  let e : Fin 4 × Leaf n ≃ Leaf (n+1) := Fin.consEquiv (fun _ => Fin 4)
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  rfl

theorem bias_zero (u : Leaf 0 → Bool → Bool) :
    bias u = avg (fun b => sign (u Fin.elim0 b)) := by
  let e : (Leaf 0 → Bool) ≃ Bool := ⟨fun z => z Fin.elim0,fun b _ => b,
    fun z => funext fun i => congrArg z (Subsingleton.elim _ i),fun _ => rfl⟩
  apply avg_equiv e
  intro z
  rw [tree]
  rfl

theorem influence (u : Leaf n → Bool → Bool) :
    (3:ℝ)^n * |bias u| ≤ ∑ i, |avg (fun b => sign (u i b))| := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,bias_zero]
    exact single_le_sum (f := fun i => |avg (fun b => sign (u i b))|)
      (fun _ _ => abs_nonneg _) (mem_univ Fin.elim0)
  | succ n ih =>
    have hh := contraction (bias_le (sub u 0)) (bias_le (sub u 1))
      (bias_le (sub u 2)) (bias_le (sub u 3))
    rw [sum_leaf,Fin.sum_univ_four,pow_succ,mul_assoc,bias_succ]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (3:ℝ)^n)).trans
    rw [mul_add,mul_add,mul_add]
    exact add_le_add (add_le_add (add_le_add (ih (sub u 0)) (ih (sub u 1)))
      (ih (sub u 2))) (ih (sub u 3))

end LogRank.FourTree
