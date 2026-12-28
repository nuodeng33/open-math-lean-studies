module

public import LogRank.FastInvForms

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {N n h : ℕ}

def adjoin (F : (Option I → ℂ) → ℂ) (X : I → (Option I → ℂ) → ℂ) :
    Option I → (Option I → ℂ) → ℂ
  | none => F
  | some i => X i

theorem adjoin_form {F : (Option I → ℂ) → ℂ} {X : I → (Option I → ℂ) → ℂ}
    (hf : Form n F) (hx : ∀ i, Form n (X i)) : ∀ i, Form n (adjoin F X i)
  | none => hf
  | some i => hx i

theorem adjoin_energy (F : (Option I → ℂ) → ℂ) (X : I → (Option I → ℂ) → ℂ) :
    vsq N (adjoin F X) = sqMean N F + vsq N X := by
  rw [vsq,Fintype.sum_option]
  rfl

theorem sqMean_zero (N : ℕ) (I : Type) [Fintype I] :
    sqMean N (fun _ : I → ℂ => 0) = 0 := by simp [sqMean]

theorem adjoin_dark (F : (Option I → ℂ) → ℂ) :
    putVar (adjoin F (fun _ _ => 0)) = fun g => g none * F g := by
  funext g
  rw [putVar,Fintype.sum_option]
  simp [adjoin]

theorem adjoin_light (X : I → (Option I → ℂ) → ℂ) :
    putVar (adjoin (fun _ => 0) X) = fun g => ∑ i, g (some i) * X i g := by
  funext g
  rw [putVar,Fintype.sum_option]
  simp [adjoin]

theorem dark_bound {F : (Option I → ℂ) → ℂ} (hn : n+h ≤ N) (hf : Form n F) :
    Form (n+h) (fun g => g none ^ h * F g) ∧
    sqMean N (fun g => g none ^ h * F g) ≤ (N:ℝ)^h * sqMean N F := by
  induction h with
  | zero => simpa using hf
  | succ h ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have he : (fun g => g none ^ (h+1) * F g) =
        putVar (adjoin (fun g => g none ^ h * F g) (fun _ _ => 0)) := by
      rw [adjoin_dark]
      simp only [pow_succ',mul_assoc]
    rw [he]
    have hp := adjoin_form h₁ (fun _ => Form.zero _)
    refine ⟨put_form hp, (put_bound hn hp).trans ?_⟩
    rw [adjoin_energy,show vsq N (fun (_ : I) (_ : Option I → ℂ) => 0) = 0 by
      simp only [vsq,sqMean_zero,sum_const_zero],add_zero,pow_succ',mul_assoc]
    exact mul_le_mul (by exact_mod_cast hn) h₂ (sqMean_nn _) (by positivity)

def light (g : Option I → ℂ) (i : I) := g (some i)

def cover (X : Tape I h → (Option I → ℂ) → ℂ) (g : Option I → ℂ) :=
  ∑ y, mono y (light g) * X y g

theorem cover_next (X : Tape I (h+1) → (Option I → ℂ) → ℂ) :
    cover X = putVar (adjoin (fun _ => 0)
      (fun i => cover (fun y => X (Match.cons i y)))) := by
  funext g
  rw [adjoin_light,cover,csum_cons]
  simp only [mono_cons,light,cover,mul_assoc,mul_sum]

theorem cover_bound {X : Tape I h → (Option I → ℂ) → ℂ}
    (hn : n+h ≤ N) (hx : ∀ y, Form n (X y)) :
    Form (n+h) (cover X) ∧ sqMean N (cover X) ≤ (N:ℝ)^h * vsq N X := by
  induction h with
  | zero =>
    have he : cover X = X default := by funext g; simp [cover,mono]
    simpa only [he,Nat.add_zero,vsq,Fintype.sum_unique,pow_zero,one_mul,le_refl,and_true] using hx default
  | succ h ih =>
    have hs (i : I) := ih (by omega) (fun y => hx (Match.cons i y))
    have hp := adjoin_form (Form.zero _) (fun i => (hs i).1)
    rw [cover_next]
    refine ⟨put_form hp,(put_bound hn hp).trans ?_⟩
    rw [adjoin_energy,sqMean_zero,zero_add,pow_succ',mul_assoc]
    refine mul_le_mul (by exact_mod_cast hn) ?_ (vsq_nn _) (by positivity)
    rw [vsq,vsq,Match.sum_cons,mul_sum]
    exact sum_le_sum fun i _ => (hs i).2

def coat (X : Tape I h → (Option I → ℂ) → ℂ) (g : Option I → ℂ) :=
  g none ^ h * cover X g

theorem coat_bound {X : Tape I h → (Option I → ℂ) → ℂ}
    (hn : n+h+h ≤ N) (hx : ∀ y, Form n (X y)) :
    sqMean N (coat X) ≤ (N:ℝ)^(h+h) * vsq N X := by
  obtain ⟨ha,hb⟩ := cover_bound (by omega : n+h ≤ N) hx
  refine (dark_bound hn ha).2.trans ?_
  rw [pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end LogRank.Square.Fast
