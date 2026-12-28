module

public import LogRank.FastInvTally

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} {N n : ℕ}

theorem inv_cons {F : Tape I (n+1) → ℝ} (h : Invariant F) (a : I) :
    Invariant (fun y => F (Match.cons a y)) := by
  intro y σ
  have he : Match.cons a (y ∘ σ) =
      Match.cons a y ∘ Equiv.Perm.decomposeFin.symm (0,σ) := by
    funext i
    cases i using Fin.cases <;> simp
  exact (congrArg F he).trans (h _ _)

variable [Fintype I]

theorem csum_cons (F : Tape I (n+1) → ℂ) :
    ∑ y, F y = ∑ a, ∑ x, F (Match.cons a x) := by
  rw [← Equiv.sum_comp (prependSlot I n) F, Fintype.sum_prod_type]
  rfl

theorem wick_perm (x y : Tape I n) (σ : Perm (Fin n)) :
    wick N x (y ∘ σ) = wick N x y := by simp only [wick,mono_perm]

theorem wick_eval (hn : n ≤ N) {F : Tape I n → ℝ} (hF : Invariant F) (x : Tape I n) :
    ∑ y, (F y:ℂ) * wick N x y = (n.factorial:ℂ) * F x := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique,wick_product hn hn]
    simp only [countAt,Finset.univ_eq_empty,Finset.sum_empty,ite_true,Nat.factorial_zero,
      Nat.cast_one,prod_const_one,mul_one,one_mul,Subsingleton.elim x default]
  | succ n ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    let f (y : Tape I (n+1)) := (F y:ℂ) * wick N (Match.cons a x) y / countAt y a
    have hf (y : Tape I (n+1)) (σ : Perm (Fin (n+1))) : f (y ∘ σ) = f y := by
      have he : countAt (y ∘ σ) a = countAt y a :=
        Equiv.sum_comp σ (fun i => if a = y i then 1 else (0:ℕ))
      simp only [f,he,hF y σ,wick_perm]
    have hg (y : Tape I (n+1)) :
        (F y:ℂ) * wick N (Match.cons a x) y = ∑ i, if a = y i then f y else 0 := by
      by_cases hp : ∀ i, a ≠ y i
      · simp [hp,wick_miss hn x y a hp]
      push Not at hp
      obtain ⟨i,hi⟩ := hp
      have hpos : 0 < countAt y a := by
        apply sum_pos' (fun _ _ => Nat.zero_le _)
        exact ⟨i,mem_univ _,by rw [ite_eq_left hi]; exact Nat.zero_lt_one⟩
      have hc : (countAt y a:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      trans f y * (countAt y a:ℂ)
      · exact (div_mul_cancel₀ _ hc).symm
      rw [countAt,Nat.cast_sum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split <;> simp
    have hs (i : Fin (n+1)) : ∑ y, (if a = y i then f y else 0) =
        (n.factorial:ℂ) * F (Match.cons a x) := by
      let σ := Equiv.swap i 0
      let e := σ.symm.arrowCongr (Equiv.refl I)
      rw [← Equiv.sum_comp e (fun y => if a = y i then f y else 0)]
      have he (y : Tape I (n+1)) : e y = y ∘ σ := rfl
      simp only [he,hf,Function.comp_apply,show σ i = 0 by simp [σ]]
      rw [csum_cons]
      simp only [Match.cons_zero,← ite_sum_zero,Fintype.sum_ite_eq]
      rw [← ih (by omega) (inv_cons hF a) x]
      refine sum_congr rfl fun y _ => ?_
      have hp : 0 < countAt (Match.cons a y) a := by simp [countAt_cons]
      unfold f
      rw [wick_cons hn]
      have hc : (countAt (Match.cons a y) a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    change ∑ y, (F y:ℂ) * wick N (Match.cons a x) y =
      ((n+1).factorial:ℂ) * F (Match.cons a x)
    simp only [hg]
    rw [sum_comm]
    simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ,
      Nat.cast_mul,mul_assoc]

end LogRank.Square.Fast
