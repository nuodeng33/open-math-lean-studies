import KSFinalMsExchange

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def delta (i j : I) : ℤ := if i=j then 1 else 0

omit [Fintype I] in
theorem occ_delta (t : Index I n) (r : I) :
    (occurrences t r:ℤ)=∑ p, delta (t p) r := by
  simp only [occurrences,delta,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

omit [Fintype I] in
theorem occ_update (t : Index I n) (p : Fin n) (i j : I) (h : t p=i) (r : I) :
    (occurrences (Function.update t p j) r:ℤ) =
      (occurrences t r:ℤ) + delta j r - delta i r := by
  rw [occ_delta,occ_delta,← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ (fun a => delta (t a) r) (Finset.mem_univ p),
    Function.update_self,h]
  have he : ∑ a∈Finset.univ.erase p, delta (Function.update t p j a) r =
      ∑ a∈Finset.univ.erase p, delta (t a) r := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  rw [he]
  ring

def mask (l k : I) (x : Tensors I n) : Tensors I n :=
  fun t => if occurrences t l≤occurrences t k then x t else 0

def compareAfter (i j l k : I) (t : Index I n) : Prop :=
  (occurrences t l:ℤ)+delta j l-delta i l ≤
    (occurrences t k:ℤ)+delta j k-delta i k

open scoped Classical in
theorem move_mask (i j l k : I) (x : Tensors I n) (t : Index I n) :
    move i j (mask l k x) t = if compareAfter i j l k t then move i j x t else 0 := by
  rw [move_sum,move_sum,Finset.sum_apply,Finset.sum_apply,
    ← show (∑ _p : Fin n, (0:ℚ))=0 from Finset.sum_const_zero,← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : t p=i
  · rw [put,ite_eq_left h,put,ite_eq_left h,mask]
    have he : occurrences (Function.update t p j) l≤occurrences (Function.update t p j) k ↔
        compareAfter i j l k t := by
      rw [← Int.ofNat_le,occ_update t p i j h,occ_update t p i j h]
      rfl
    simp only [he]
  simp [put,h]

theorem move_split (i j l k : I) (x : Tensors I n) :
    size (move i j x)=size (move i j (mask l k x)) + size (move i j (x-mask l k x)) := by
  have hh : move i j (x-mask l k x) = move i j x - move i j (mask l k x) :=
    map_sub (linearTensor _) _ _
  rw [hh,size,size,size,dot,dot,dot,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [Pi.sub_apply,move_mask]
  split <;> ring

end Mass
end
end KSFinal
