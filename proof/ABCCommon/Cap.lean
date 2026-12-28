module

public import ABCCommon.Early

/-! Automatic degree and redundancy bounds for the original register. No intermediate cutoff is imposed. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

def Cap (V : Space ℝ) (n : ℕ) : Prop := ∀ p ∈ V, p.natDegree ≤ n

lemma Cap.mono (hv : Cap V m) (h : m ≤ n) : Cap V n := fun p hp => (hv p hp).trans h

lemma Cap.add (hv : Cap V m) (hp : p.natDegree ≤ n) : Cap (addRow V p) (max m n) := by
  intro q hq
  obtain ⟨y,hy,c,rfl⟩ := splitRow hq
  exact (natDegree_add_le ..).trans (max_le_max (hv _ hy) ((natDegree_smul_le ..).trans hp))

lemma Cap.step (hv : Cap V n) (hf : f ∈ V) (hg : g ∈ V) : Cap (addRow V (f*g)) (2*n) := by
  have h := natDegree_mul_le (p := f) (q := g)
  exact (hv.add h).mono (by have := hv _ hf; have := hv _ hg; omega)

lemma cap_input : Cap (inputs ℝ) 1 := by
  intro p hp
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hp
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_smul_le ..).trans (by simp)) ((natDegree_smul_le ..).trans (by simp)))

lemma Grow.cap (run : Grow n V) : Cap V (2^n) := by
  induction run with
  | start => exact cap_input
  | @step n W f g _ hf hg ih =>
    rw [pow_succ']
    exact ih.step hf hg

lemma full_deg (hm : Cap V m) (hq : q ∈ addRow V p) (h : m < q.natDegree) :
    p.natDegree = q.natDegree := by
  obtain ⟨v,hv,c,rfl⟩ := splitRow hq
  have hl := hm _ hv
  have ht := natDegree_add_le v (c • p)
  have hc : c ≠ 0 := by
    rintro rfl
    simp at h
    omega
  rw [natDegree_smul p hc] at ht
  rw [natDegree_add_eq_right_of_natDegree_lt (show v.natDegree < (c • p).natDegree by
    rw [natDegree_smul p hc];omega),natDegree_smul p hc]

lemma cut (hm : Cap V m) (hp : m < p.natDegree) (hq : q ∈ addRow V p)
    (h : q.natDegree < p.natDegree) : q ∈ V := by
  obtain ⟨v,hv,c,rfl⟩ := splitRow hq
  by_cases hn : c = 0
  · simpa [hn]
  rw [natDegree_add_eq_right_of_natDegree_lt
    ((hm v hv).trans_lt (hp.trans_eq (natDegree_smul p hn).symm)),natDegree_smul p hn] at h
  exact False.elim (lt_irrefl _ h)

lemma deg_product (h : 0 < (f*g).natDegree) :
    (f*g).natDegree = f.natDegree + g.natDegree := by
  apply natDegree_mul
  · intro hz; simp [hz] at h
  intro hz; simp [hz] at h

lemma effective (hf : f ∈ V) (hg : g ∈ V) (h : f*g ∉ V) :
    0 < f.natDegree ∧ 0 < g.natDegree := by
  have aux : ∀ x y : ℝ[X], y ∈ V → x*y ∉ V → 0 < x.natDegree := by
    intro x y hy out
    by_contra! hz
    apply out
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)]
    exact cMul _ hy
  exact ⟨aux f g hg h,aux g f hf (by rwa [mul_comm])⟩

end
end MultiplicationBudget.ABCCommon
