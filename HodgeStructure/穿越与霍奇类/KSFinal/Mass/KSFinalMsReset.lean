import KSFinalMsAdjoint

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def reset (t : Index I n) (p q : Fin n) (i : I) : Index I n :=
  Function.update (Function.update t p i) q i

def fibre (p q : Fin n) (k : I) : Finset (Index I n) :=
  Finset.univ.filter fun t : Index I n => t p=k ∧ t q=k

def contract (u : I→ℚ) (p q : Fin n) (x : Tensors I n) : Tensors I n :=
  fun t => ∑ i, u i * x (reset t p q i)

omit [Fintype I] [DecidableEq I] in
theorem reset_first (t : Index I n) (p q : Fin n) (i : I) :
    reset t p q i p=i := by
  by_cases h : p=q
  · subst q;simp [reset]
  simp [reset,h]

omit [Fintype I] [DecidableEq I] in
theorem reset_last (t : Index I n) (p q : Fin n) (i : I) :
    reset t p q i q=i := by simp [reset]

omit [Fintype I] [DecidableEq I] in
theorem reset_twice (t : Index I n) (p q : Fin n) (i j : I) :
    reset (reset t p q i) p q j=reset t p q j := by
  funext r
  by_cases h : r=p
  · subst r;rw [reset_first,reset_first]
  by_cases h' : r=q
  · subst r;rw [reset_last,reset_last]
  simp [reset,h,h']

theorem in_fibre (t : Index I n) (p q : Fin n) (i : I) :
    reset t p q i∈fibre p q i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,reset_first _ _ _ _,reset_last _ _ _ _⟩

theorem self_reset {t : Index I n} {p q : Fin n} {i : I} (h : t∈fibre p q i) :
    reset t p q i=t := by
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp h
  funext r
  by_cases he : r=p
  · subst r;rw [reset_first,h1]
  by_cases he' : r=q
  · subst r;rw [reset_last,h2]
  simp [reset,he,he']

omit [DecidableEq I] in
theorem contract_reset (u : I→ℚ) (p q : Fin n) (x : Tensors I n) (t : Index I n) (k : I) :
    contract u p q x (reset t p q k)=contract u p q x t := by
  simp only [contract,reset_twice]

theorem sum_reset (p q : Fin n) (i j : I) (f : Index I n→ℚ) :
    ∑ t∈fibre p q i, f t = ∑ t∈fibre p q j, f (reset t p q i) := by
  apply Finset.sum_bij' (fun t _ => reset t p q j) (fun t _ => reset t p q i)
    (fun t _ => in_fibre _ _ _ _) (fun t _ => in_fibre _ _ _ _)
  · exact fun t ht => (reset_twice _ _ _ _ _).trans (self_reset ht)
  · exact fun t ht => (reset_twice _ _ _ _ _).trans (self_reset ht)
  intro t ht
  rw [reset_twice,self_reset ht]

end Mass
end
end KSFinal
