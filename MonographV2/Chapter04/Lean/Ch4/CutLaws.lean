import Ch4.Samples

/-! Closure of finite sign partitions under arithmetic and finite logical
operations. A zero polynomial imposes no cuts. -/
namespace MultiplicationBudget.PairDecision
open Polynomial
noncomputable section

variable {ι : Type} {P Q : ℝ → Prop} {f g : ℝ → ℝ}

theorem Cuts.trivial (p : Prop) : Cuts (fun _ => p) := ⟨∅,fun _ _ _ => Iff.rfl⟩

theorem Cuts.and (h : Cuts P) (k : Cuts Q) : Cuts (fun x => P x ∧ Q x) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  exact ⟨s ∪ t,fun x y he => and_congr (h _ _ (he.restrict Finset.subset_union_left))
    (k _ _ (he.restrict Finset.subset_union_right))⟩

theorem Cuts.or (h : Cuts P) (k : Cuts Q) : Cuts (fun x => P x ∨ Q x) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  exact ⟨s ∪ t,fun x y he => or_congr (h _ _ (he.restrict Finset.subset_union_left))
    (k _ _ (he.restrict Finset.subset_union_right))⟩

theorem Cuts.not (h : Cuts P) : Cuts (fun x => ¬P x) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun x y he => not_congr (h x y he)⟩

theorem Cuts.forall_finite [Fintype ι] {R : ℝ → ι → Prop}
    (h : ∀ i, Cuts (fun x => R x i)) : Cuts (fun x => ∀ i, R x i) := by
  choose s hs using h
  refine ⟨Finset.univ.biUnion s,?_⟩
  intro x y he
  apply forall_congr'
  intro i
  exact hs i x y (he.restrict (fun a ha => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))

theorem Cuts.exists_finite [Fintype ι] {R : ℝ → ι → Prop}
    (h : ∀ i, Cuts (fun x => R x i)) : Cuts (fun x => ∃ i, R x i) := by
  choose s hs using h
  refine ⟨Finset.univ.biUnion s,?_⟩
  intro x y he
  apply exists_congr
  intro i
  exact hs i x y (he.restrict (fun a ha => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))

def Poly (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ x, f x = p.eval x

theorem Poly.const (a : ℝ) : Poly (fun _ => a) := ⟨C a,fun _ => (eval_C).symm⟩
theorem Poly.id : Poly (fun x => x) := ⟨X,fun _ => (eval_X).symm⟩

theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p+q,fun _ => by simp only [h,k,eval_add]⟩

theorem Poly.sub (h : Poly f) (k : Poly g) : Poly (fun x => f x - g x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p-q,fun _ => by simp only [h,k,eval_sub]⟩

theorem Poly.mul (h : Poly f) (k : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨p*q,fun _ => by simp only [h,k,eval_mul]⟩

theorem Poly.pow (h : Poly f) (n : ℕ) : Poly (fun x => f x ^ n) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p^n,fun _ => by simp only [h,eval_pow]⟩

theorem Poly.neg (h : Poly f) : Poly (fun x => -f x) := by
  obtain ⟨p,h⟩ := h
  exact ⟨-p,fun _ => by simp only [h,eval_neg]⟩

theorem Poly.lt (h : Poly f) (k : Poly g) : Cuts (fun x => f x < g x) := by
  obtain ⟨p,hp⟩ := h.sub k
  refine ⟨p.roots.toFinset,?_⟩
  intro x y he
  change ∀ x, f x - g x = p.eval x at hp
  change (f x < g x ↔ f y < g y)
  rw [← sub_neg (a:=f x) (b:=g x), ← sub_neg (a:=f y) (b:=g y), hp x, hp y]
  exact ⟨he.neg p,he.swap.neg p⟩

theorem Poly.le (h : Poly f) (k : Poly g) : Cuts (fun x => f x ≤ g x) := by
  simp only [←not_lt]
  exact (k.lt h).not

theorem Poly.eq (h : Poly f) (k : Poly g) : Cuts (fun x => f x = g x) := by
  simpa only [le_antisymm_iff] using (h.le k).and (k.le h)

theorem Poly.ne (h : Poly f) (k : Poly g) : Cuts (fun x => f x ≠ g x) :=
  (h.eq k).not

#print axioms Cuts.trivial
#print axioms Cuts.and
#print axioms Cuts.or
#print axioms Cuts.not
#print axioms Cuts.forall_finite
#print axioms Cuts.exists_finite
#print axioms Poly
#print axioms Poly.const
#print axioms Poly.id
#print axioms Poly.add
#print axioms Poly.sub
#print axioms Poly.mul
#print axioms Poly.pow
#print axioms Poly.neg
#print axioms Poly.lt
#print axioms Poly.le
#print axioms Poly.eq
#print axioms Poly.ne
end
end MultiplicationBudget.PairDecision
