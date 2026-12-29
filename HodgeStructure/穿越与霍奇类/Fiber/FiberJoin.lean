import FiberSigns
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace TraceLimit
open Matrix Finset Equiv

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}

omit [DecidableEq ι] [Fintype ι] in
def rep (j : Fin n) (z : ι) (f : {k // k ≠ j} → ι) (k : Fin n) :=
  if h : k = j then z else f ⟨k,h⟩

omit [DecidableEq ι] [Fintype ι] in
theorem outside {j k : Fin n} (h : k ≠ j) (z y : ι) (f : {k // k ≠ j} → ι) :
    rep j z f k = rep j y f k := by simp [rep,h]

omit [DecidableEq ι] in
theorem expand (j : Fin n) (g : (Fin n → ι) → R) :
    (∑ f, g f) = ∑ f : {k // k ≠ j} → ι, ∑ z, g (rep j z f) := by
  rw [← (Equiv.funSplitAt j ι).symm.sum_comp, Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun z _ => ?_
  congr 1
  funext k
  by_cases h : k = j
  · subst k
    simp [rep]
  · simp [rep,h]

omit [DecidableEq ι] in
theorem join (D : Matrix ι ι R) (σ : Perm (Fin n)) (i j : Fin n)
    (hi : σ i = j) (hij : i ≠ j)
    (f : {k // k ≠ j} → ι) :
    let u := rep j (f ⟨i,hij⟩) f
    (∑ z : ι, ∏ k, D (rep j z f (σ k)) (rep j z f k)) =
      (D*D) (u (σ j)) (u i) *
      ∏ k ∈ (univ.erase j).erase i, D (u (σ k)) (u k) := by
  intro u
  have hn : σ j ≠ j := fun e => hij (σ.injective (hi.trans e.symm))
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  let v := rep j z f
  let h := fun k => D (v (σ k)) (v k)
  change (∏ k, h k) = _
  rw [← mul_prod_erase univ h (mem_univ j),
    ← mul_prod_erase (univ.erase j) h (mem_erase.mpr ⟨hij,mem_univ i⟩),← mul_assoc]
  apply congrArg₂ (·*·)
  · simp [h,v,hi,u,rep,hn,hij]
  · refine prod_congr rfl fun k hk => ?_
    obtain ⟨hki,hk'⟩ := mem_erase.mp hk
    have hkj := (mem_erase.mp hk').1
    have hsk : σ k ≠ j := fun e => hki (σ.injective (e.trans hi.symm))
    simp [h,v,u,rep,hkj,hsk]

end TraceLimit
