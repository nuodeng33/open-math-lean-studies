module

public import LogRank.EvenLengths

/-! Two active gate inputs combine two identity minors. The other two
inputs are set to true and false by fixed pairs of row and column labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open FourTree

variable {n q : ℕ}

private theorem tensor_gate (a b : Bool) : gate a b true false = (a && b) := by
  cases a <;> cases b <;> rfl

private theorem tensor_step (w : Fin 4 → Word n q) (y : Fin 4 → Label n q) :
    address (n+1) q ((FourTree.split _).symm w) ((FourTree.split _).symm y) =
      gate (address n q (w 0) (y 0)) (address n q (w 1) (y 1))
        (address n q (w 2) (y 2)) (address n q (w 3) (y 3)) := by
  have he (i : Fin 4) :
      sub (fun j => (FourTree.split _).symm w j ((FourTree.split _).symm y j)) i =
        fun j => w i j (y i j) := by
    change (fun j => sub ((FourTree.split _).symm w) i j
      (sub ((FourTree.split _).symm y) i j)) = _
    rw [← split_app,← split_app,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [address,tree,he]

private theorem tensor_pair (w₀ w₁ f : Word n q) (y₀ y₁ a : Label n q)
    (hf : address n q f a = false) :
    address (n+1) q ((FourTree.split _).symm ![w₀,w₁,fun _ _ => true,f])
      ((FourTree.split _).symm ![y₀,y₁,a,a]) =
    (address n q w₀ y₀ && address n q w₁ y₁) := by
  rw [tensor_step]
  change gate (address n q w₀ y₀) (address n q w₁ y₁)
    (tree n (fun _ => true)) (address n q f a) = _
  rw [tree_true,hf,tensor_gate]

private theorem tensor_minor (n q : ℕ) (hq : 0 < q) :
    ∃ (I : Type) (_ : Fintype I) (w : I → Word n q) (y : I → Label n q),
      Fintype.card I = q^(2^n) ∧
      (∀ i j, address n q (w i) (y j) = true ↔ i = j) ∧
      ∃ (f : Word n q) (a : Label n q), address n q f a = false := by
  induction n with
  | zero =>
    refine ⟨Fin q, inferInstance, fun i _ j => decide (i = j), fun j _ => j,
      by simp, ?_, fun _ _ => false, fun _ => ⟨0,hq⟩, rfl⟩
    intro i j
    exact decide_eq_true_iff
  | succ n ih =>
    obtain ⟨I,hI,w,y,hcard,he,f,a,hf⟩ := ih
    refine ⟨I × I, inferInstance,
      fun i => (FourTree.split _).symm ![w i.1,w i.2,fun _ _ => true,f],
      fun j => (FourTree.split _).symm ![y j.1,y j.2,a,a], ?_, ?_, ?_⟩
    · rw [Fintype.card_prod,hcard,pow_succ 2 n,pow_mul,sq]
    · intro i j
      rw [tensor_pair _ _ _ _ _ _ hf,Bool.and_eq_true,he,he,Prod.ext_iff]
    exact ⟨(FourTree.split _).symm ![f,f,fun _ _ => true,f],
      (FourTree.split _).symm ![a,a,a,a],
      (tensor_pair f f f a a a hf).trans (by rw [hf]; rfl)⟩

theorem tensor_floor (n q : ℕ) (hq : 0 < q) :
    q^(2^n) ≤ (bitMatrix (address n q)).rank := by
  classical
  obtain ⟨I,hI,w,y,hcard,he,_⟩ := tensor_minor n q hq
  have hi : (bitMatrix (address n q)).submatrix w y = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply,bitMatrix_apply,he,Matrix.one_apply]
  have hr := (bitMatrix (address n q)).rank_submatrix_le w y
  rwa [hi,Matrix.rank_one,hcard] at hr

end LogRank.ParityGrid
