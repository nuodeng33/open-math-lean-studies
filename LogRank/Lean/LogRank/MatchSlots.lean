module

public import LogRank.MatchBasic

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L : Type} {g : ℕ}

def cons (a : H) (x : Fin g → H) : Fin (g+1) → H := Fin.cons a x
def tail (x : Fin (g+1) → H) : Fin g → H := fun i => x i.succ

@[simp] theorem cons_zero (a : H) (x : Fin g → H) : cons a x 0 = a := Fin.cons_zero _ _
@[simp] theorem cons_succ (a : H) (x : Fin g → H) (j : Fin g) :
    cons a x j.succ = x j := Fin.cons_succ _ _ _
@[simp] theorem tail_cons (a : H) (x : Fin g → H) : tail (cons a x) = x :=
  funext (cons_succ a x)
@[simp] theorem cons_tail (x : Fin (g+1) → H) : cons (x 0) (tail x) = x :=
  Fin.cons_self_tail _

theorem sum_cons [Fintype H] (A : (Fin (g+1) → H) → ℝ) :
    ∑ z, A z = ∑ a, ∑ x, A (cons a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (g+1) => H)) A, Fintype.sum_prod_type]
  rfl

theorem sum_words_cons [Fintype H] [Fintype L] (A : Words H L (g+1) → ℝ) :
    ∑ z, A z = ∑ x : Fin g → H, ∑ y : Fin g → L, ∑ a, ∑ b, A (cons a x, cons b y) := by
  rw [Fintype.sum_prod_type, sum_cons]
  simp_rw [sum_cons (H := L) (g := g)]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [sum_comm (s := @univ L _) (t := @univ (Fin g → L) _)]
  rw [sum_comm]

def put (i : Fin (g+1)) (a : H) (x : Fin g → H) : Fin (g+1) → H :=
  i.insertNth a x

theorem sum_put [Fintype H] (i : Fin (g+1)) (A : (Fin (g+1) → H) → ℝ) :
    ∑ z, A z = ∑ x : Fin g → H, ∑ a, A (put i a x) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (g+1) => H) i) A,
    Fintype.sum_prod_type, sum_comm]
  rfl

@[simp] theorem put_here (i : Fin (g+1)) (a : H) (x : Fin g → H) :
    put i a x i = a := Fin.insertNth_apply_same _ _ _

@[simp] theorem put_there (i : Fin (g+1)) (a : H) (x : Fin g → H) (j : Fin g) :
    put i a x (i.succAbove j) = x j := Fin.insertNth_apply_succAbove _ _ _ _

theorem swap_cons_put (i : Fin (g+1)) (a b : H) (x : Fin g → H) :
    cons a (put i b x) ∘ Equiv.swap 0 i.succ = cons b (put i a x) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp
  refine i.succAboveCases ?_ (fun j => ?_) l
  · simp
  simp [Equiv.swap_apply_def, Fin.succAbove_ne]

theorem av_perm_succ (F : Perm (Fin (g+1)) → ℝ) :
    av F = av (fun i : Fin (g+1) => av (fun σ : Perm (Fin g) =>
      F (Equiv.Perm.decomposeFin.symm (i,σ)))) := by
  rw [← av_equiv Equiv.Perm.decomposeFin.symm F, av_prod]

theorem shuffle_head (F : (Fin (g+1) → H) → ℝ) (x : Fin (g+1) → H) :
    shuffle F x = av (fun i : Fin (g+1) =>
      shuffle (fun z => F (cons (x i) z)) (tail (x ∘ Equiv.swap 0 i))) := by
  rw [shuffle, av_perm_succ]
  apply av_congr
  intro i
  apply av_congr
  intro σ
  apply congrArg F
  funext k
  refine Fin.cases ?_ (fun l => ?_) k <;> simp [tail]

theorem shuffle_smul (r : ℝ) (F : (Fin g → H) → ℝ) (x : Fin g → H) :
    shuffle (fun z => r * F z) x = r * shuffle F x :=
  av_smul _ _

theorem shuffle_pull (F : (Fin (g+1) → H) → ℝ) (x : Fin (g+1) → H) :
    shuffle F x = av (fun i : Fin (g+1) => shuffle
      (fun z => F (cons (x 0) z ∘ Equiv.swap 0 i)) (tail x)) := by
  rw [shuffle_inv, av_perm_succ]
  apply av_congr
  intro i
  rw [shuffle_inv]
  apply av_congr
  intro σ
  apply congrArg F
  funext k
  obtain ⟨l, rfl⟩ := (Equiv.Perm.decomposeFin.symm (i,σ)).surjective k
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun m => ?_) l <;> simp [tail]

end LogRank.Match
