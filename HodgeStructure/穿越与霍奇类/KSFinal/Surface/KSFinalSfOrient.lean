import KSFinalSfFuse

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def favors (b : Bool) (z : ℤ) := if b then z<0 else 0<z

def Aligned (f t : Value a) := ∀ i b, t i=multiplier b → favors b (f i)

def mass (f : Value a) := ∑ k, (f k).natAbs

def reduce (f : Value a) (i : Key a) (b : Bool) := f-unit i b

variable {k i : Key a} {f t : Value a} {b : Bool}

theorem reduce_apply (f : Value a) (k : Key a) (b : Bool) :
    reduce f k b k=f k-multiplier b := by rw [reduce,Pi.sub_apply,unit_self]

theorem reduce_other (f : Value a) (h : k≠i) (b : Bool) :
    reduce f k b i=f i := by rw [reduce,Pi.sub_apply,unit_other h,sub_zero]

theorem reduce_restore (f : Value a) (k : Key a) (b : Bool) :
    reduce f k b+unit k b=f := sub_add_cancel _ _

theorem reduce_mass (hk : favors b (f k)) : mass (reduce f k b)+1=mass f := by
  rw [mass,mass,← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun i => (f i).natAbs) (Finset.mem_univ k),
    add_assoc,reduce_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [reduce_other f (Finset.mem_erase.mp hj).1.symm]
  cases b <;> simp only [favors,multiplier,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem reduce_sign (hk : favors b (f k)) {s : Bool} (hs : favors s (reduce f k b i)) :
    favors s (f i) := by
  by_cases h : k=i
  · subst i
    rw [reduce_apply] at hs
    cases b <;> cases s <;> simp [favors,multiplier] at * <;> omega
  rwa [reduce_other f h] at hs

theorem reduce_align (hk : favors b (f k)) (h : Aligned (reduce f k b) t) : Aligned f t :=
  fun i s hs => reduce_sign hk (h i s hs)

theorem sign_zero (ht : Test t) (ha : Aligned f t) (hz : f k=0) : t k=0 := by
  have h0 := ha k false
  have h1 := ha k true
  rw [hz] at h0 h1
  have hk := ht.1 k
  simp [favors,multiplier] at h0 h1
  rw [abs_eq_max_neg] at hk
  omega

theorem aligned_nonneg (ht : Test t) (ha : Aligned f t) (hk : favors b (f k)) :
    0≤t k * multiplier b := by
  have h0 := ha k false
  have h1 := ha k true
  have h2 := ht.1 k
  rw [abs_eq_max_neg] at h2
  cases b <;> simp [favors,multiplier] at * <;> omega

end Surface
end
end KSFinal
