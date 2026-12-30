import KSFinalCuFrontier

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I : Type*} [DecidableEq I] {b : I → ℕ} {m : ℤ}

theorem opposite {S : I → Set ℤ} (w : Use (Allow S) b m) : Use (Allow S) b (-m) := by
  induction w with
  | nil => rw [neg_zero]; exact .nil
  | take p =>
    apply Use.take
    rcases p with h|h
    · exact .inr (by rwa [neg_neg])
    exact .inl h
  | add _ _ p q => rw [neg_add]; exact p.add q
  | grow _ e p => exact p.grow e

theorem toward {P : I → ℤ → Prop} (w : Use P b m) (h : 0 < m) :
    ∃ i x c, P i x ∧ 0 < x ∧ c + one i ≤ b ∧ Use P c (m-x) := by
  induction w with
  | nil => exact False.elim (lt_irrefl _ h)
  | @take i x p =>
    exact ⟨i,x,0,p,h,by rw [zero_add],by rw [sub_self]; exact .nil⟩
  | @add b c u v p q a d =>
    by_cases pos : 0 < u
    · obtain ⟨i,x,l,hx,hp,e,r⟩ := a pos
      refine ⟨i,x,l+c,hx,hp,?_,?_⟩
      · rw [add_right_comm]
        exact add_le_add_left e _
      rw [add_sub_right_comm]
      exact r.add q
    obtain ⟨i,x,l,hx,hp,e,r⟩ := d (by omega)
    refine ⟨i,x,b+l,hx,hp,?_,?_⟩
    · rw [add_assoc]
      exact add_le_add_right e _
    rw [add_sub_assoc]
    exact p.add r
  | grow _ e a =>
    obtain ⟨i,x,c,hx,hp,d,r⟩ := a h
    exact ⟨i,x,c,hx,hp,d.trans e,r⟩

variable [Fintype I]

def size (b : I → ℕ) := ∑ i, b i

theorem tick (b : I → ℕ) (i : I) : size (b + one i) = size b + 1 := by
  simp [size,one,sum_add_distrib]

omit [DecidableEq I] in
theorem size_le {c b : I → ℕ} (h : c ≤ b) : size c ≤ size b :=
  sum_le_sum (fun i _ => h i)

theorem descend {S : I → Set ℤ} {N : ℕ}
    (bd : ∀ i x, x ∈ S i → x.natAbs ≤ N)
    (w : Use (Allow S) b m) (h : 0 < m) (l : m ≤ N) :
    ∃ (n : ℤ) (c : I → ℕ), 0 ≤ n ∧ n ≤ N ∧ c ≤ b ∧ size c < size b ∧
      Use (Allow S) c n ∧ ∀ d, d ≤ c → Use (Allow S) d n →
        ∃ e, e ≤ b ∧ Use (Allow S) e m ∧ size e = size d + 1 := by
  obtain ⟨i,x,c,p,q,r,v⟩ := toward w h
  have u : x.natAbs ≤ N := by
    rcases p with a|a
    · exact bd i x a
    simpa using bd i _ a
  have s : size c < size b := by
    have := size_le r
    rw [tick] at this
    omega
  have cb : c ≤ b := by
    intro k
    have := r k
    rw [Pi.add_apply] at this
    exact (Nat.le_add_right _ _).trans this
  refine ⟨|m-x|,c,abs_nonneg _,by rw [abs_le]; omega,cb,s,?_,?_⟩
  · rcases le_total 0 (m-x) with a|a
    · rwa [abs_of_nonneg a]
    rw [abs_of_nonpos a]
    exact opposite v
  intro d dc z
  have z' : Use (Allow S) d (m-x) := by
    rcases le_total 0 (m-x) with a|a
    · rwa [abs_of_nonneg a] at z
    rw [abs_of_nonpos a] at z
    simpa using opposite z
  exact ⟨d+one i,(add_le_add dc le_rfl).trans r,
    by simpa using z'.add (Use.take p),tick _ _⟩

end CarrierUnion
end KSFinal
