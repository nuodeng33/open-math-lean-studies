module

public import LogRank.ArcReadSlot

/-! Readings with two groups of positive slots.  The two groups share a common tail
when a single corrected slot is expanded at the front. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}


def tailPair (H K : Op Z d) (x : Tape (Key Z d) n) (y : Tape (Key Z d) m) : Coef Z d :=
  mix (mixChain fun i => H.col (x i)) (mixChain fun i => K.col (y i))

def both (H K : Op Z d) (f : Coef Z d) (n m : ℕ) : ℝ :=
  ∑ x : Tape (Key Z d) n, ∑ y : Tape (Key Z d) m, (f ⬝ᵥ tailPair H K x y)^2

theorem tailPair_left (H K : Op Z d) (x : Tape (Key Z d) n) (y : Tape (Key Z d) m)
    (a : Key Z d) :
    tailPair H K (Match.cons a x) y = mix (H.col a) (tailPair H K x y) := by
  simp only [tailPair,chain_step,Match.cons_zero,Match.cons_succ,mix_assoc]

theorem tailPair_right (H K : Op Z d) (x : Tape (Key Z d) n) (y : Tape (Key Z d) m)
    (a : Key Z d) :
    tailPair H K x (Match.cons a y) = mix (K.col a) (tailPair H K x y) := by
  simp only [tailPair,chain_step,Match.cons_zero,Match.cons_succ]
  rw [← mix_assoc,mix_comm _ (K.col a),mix_assoc]

theorem both_first (H K : Op Z d) (f : Coef Z d) (n : ℕ) :
    both H K f n 0 = en (read H f n) := by
  simp only [both,Fintype.sum_unique,tailPair,mixChain,mix_one,read,en_sum]

theorem both_second (H K : Op Z d) (f : Coef Z d) (m : ℕ) :
    both H K f 0 m = en (read K f m) := by
  simp only [both,Fintype.sum_unique,tailPair,mixChain,one_mix,read,en_sum]

theorem both_left (H K : Op Z d) (f : Coef Z d) (n m : ℕ) :
    both H K f (n+1) m =
      ∑ x : Tape (Key Z d) n, ∑ y : Tape (Key Z d) m,
        en (testSlot H f (tailPair H K x y)) := by
  rw [both,Match.sum_cons,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [en_sum,testSlot,tailPair_left]

theorem both_right (H K : Op Z d) (f : Coef Z d) (n m : ℕ) :
    both H K f n (m+1) =
      ∑ x : Tape (Key Z d) n, ∑ y : Tape (Key Z d) m,
        en (testSlot K f (tailPair H K x y)) := by
  rw [both]
  refine sum_congr rfl fun x _ => ?_
  rw [Match.sum_cons,sum_comm]
  simp only [en_sum,testSlot,tailPair_right]

theorem both_double (H K : Op Z d) (f : Coef Z d) (n m : ℕ) :
    both H K f (n+2) m =
      ∑ x : Tape (Key Z d) n, ∑ y : Tape (Key Z d) m,
        en (testSlot (probePair H) f (tailPair H K x y)) := by
  rw [both_left,Match.sum_cons,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [en_sum,Fintype.sum_prod_type]
  simp only [testSlot_pair]
  simp only [en_sum,testSlot,tailPair_left]
  rw [sum_comm]

private theorem paired_zero (hH : ∀ i, H (empty Z d) i = 0)
    (hK : ∀ i, K (empty Z d) i = 0)
    (h : ∀ a : Key Z d, n + m ≤ a.val.length → f a = 0)
    (x : Tape (Key Z d) n) (y : Tape (Key Z d) m) :
    f ⬝ᵥ tailPair H K x y = 0 := by
  induction n generalizing f with
  | zero =>
    rw [zero_add] at h
    rw [tailPair,mixChain,one_mix]
    exact congrFun (read_degree K hK f h) y
  | succ n ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    change f ⬝ᵥ tailPair H K (Match.cons i x) y = _
    rw [tailPair_left]
    change testSlot H f (tailPair H K x y) i = _
    rw [testSlot_eq]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : a = empty Z d
    · exact mul_eq_zero_of_left (ha ▸ hH i) _
    have hdeg : DegreeLE f (n+m) := fun b hb => h b (by omega)
    have ha' : 0 < a.val.length := List.length_pos_iff.mpr fun e => ha (Subtype.ext e)
    exact mul_eq_zero_of_right _ (ih (f := slice f a)
      (fun b hb => slice_shrink hdeg a b (by omega)) x)

theorem both_zero (hH : ∀ i, H (empty Z d) i = 0) (hK : ∀ i, K (empty Z d) i = 0)
    (hf : DegreeLE f k) (h : k < n + m) :
    both H K f n m = 0 := by
  unfold both
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  rw [paired_zero hH hK (fun a ha => hf a (by omega)) x y]
  norm_num

end LogRank.Square.Fast.Arc
