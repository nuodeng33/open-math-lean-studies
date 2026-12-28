module

public import ABCCommon.Exchange

/-! A convenient predicate for two ordered final degrees, equivalent to genuine fifth-gate data. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

def Via (V : Space ℝ) (m n : ℕ) (W : Space ℝ) : Prop :=
  ∃ f ∈ V, ∃ g ∈ V, f.Monic ∧ g.Monic ∧ f.natDegree = m ∧ g.natDegree = n ∧
    W = addRow V (f*g)

lemma via (hf : f ∈ V) (hg : g ∈ V) (df : f.natDegree = m) (dg : g.natDegree = n)
    (hm : 0 < m) (hn : 0 < n) : Via V m n (addRow V (f*g)) := by
  obtain ⟨F,hF,G,hG,mF,mG,dF,dG,eq⟩ := normalize_product hf hg (by omega) (by omega)
  exact ⟨F,hF,G,hG,mF,mG,dF.trans df,dG.trans dg,eq⟩

lemma via_order (hf : f ∈ V) (hg : g ∈ V)
    (degree : (f.natDegree = m ∧ g.natDegree = n) ∨
       (f.natDegree = n ∧ g.natDegree = m)) (hm : 0 < m) (hn : 0 < n) :
    Via V m n (addRow V (f*g)) := by
  rcases degree with ⟨a,b⟩|⟨a,b⟩
  · exact via hf hg a b hm hn
  rw [mul_comm]
  exact via hg hf b a hm hn

lemma Via.grow (h : Via V m n W) (run : Grow k V) : Grow (k+1) W := by
  obtain ⟨f,hf,g,hg,_,_,_,_,rfl⟩ := h
  exact run.step hf hg

lemma Via.le (h : Via V m n W) : V ≤ W := by
  obtain ⟨f,hf,g,hg,_,_,_,_,rfl⟩ := h
  exact le_sup_left

lemma Via.cap (h : Via V m n W) (c : Cap V k) (hk : k ≤ m+n) : Cap W (m+n) := by
  obtain ⟨f,hf,g,hg,fm,gm,df,dg,rfl⟩ := h
  have eq := fm.natDegree_mul gm
  exact (c.add (n := m+n) (by omega)).mono (by omega)

lemma Via.cut (h : Via V m n W) (c : Cap V k) (hk : k < m+n)
    (hp : p ∈ W) (hd : p.natDegree < m+n) : p ∈ V := by
  obtain ⟨f,hf,g,hg,fm,gm,df,dg,rfl⟩ := h
  have eq := fm.natDegree_mul gm
  exact ABCCommon.cut c (by omega) hp (by omega)

lemma Via.pivot (h : Via V m n W) : ∃ p ∈ W, p.Monic ∧ p.natDegree = m+n ∧
    W = addRow V p := by
  obtain ⟨f,hf,g,hg,fm,gm,df,dg,rfl⟩ := h
  exact ⟨f*g,newRow _ _,fm.mul gm,by rw [fm.natDegree_mul gm,df,dg],rfl⟩

lemma Via.split (h : Via V m n W) (c : Cap V k) (hk : k < m+n) (hp : p ∈ W) :
    p ∈ V ∨ p.natDegree = m+n := by
  obtain ⟨F,_,_,hd,rfl⟩ := h.pivot
  by_cases hi : p.natDegree < m+n
  · exact .inl (h.cut c hk hp hi)
  exact .inr ((full_deg c hp (by omega)).symm.trans hd)

end
end MultiplicationBudget.ABCCommon
