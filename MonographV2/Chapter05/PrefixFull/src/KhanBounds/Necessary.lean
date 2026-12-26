module

public import KhanBounds.Endgame

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

/-- One last gate must satisfy both the remainder test and the
ordinary history test on the very same ordered factors. -/
structure Last (D : Finset ℕ) (n e r a b z : ℕ) : Prop where
  ok : Choice D a b z
  low : z ≤ r
  read : r ∈ insert z D
  operand : a ≤ r
  major : r+e+rank D a+rank D (r-a) ≤ n^2+2*n+2
  minor : r+e+rank D b+rank D (r-b) ≤ n^2+2*n+2
  total : r+e+rank D r+fee D n a b z ≤ n^2+2*n+2

variable {K : Type} [Field K] [CharZero K] {V : Space K} {p f g u : K[X]}
  {D : Finset ℕ} {s : Finset K} {a b e z n m r : ℕ}

omit [CharZero K] in
lemma new_pivot_le (piv : Pivots V D) (fz : u.natDegree ∉ D)
    (hp : p ∈ adjoin V u) (out : p ∉ V) : u.natDegree ≤ p.natDegree := by
  obtain ⟨v,hv,c,rfl⟩ := split_mem hp
  have hc : c ≠ 0 := fun h => out (by simpa [h] using hv)
  have e := natDegree_smul u hc
  by_cases hv0 : v = 0
  · rw [hv0,zero_add,e]
  have ne : v.natDegree ≠ (c • u).natDegree :=
    fun h => fz ((h.trans e) ▸ piv.mem hv hv0)
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [natDegree_add_eq_right_of_natDegree_lt lt,e]
  rw [natDegree_add_eq_left_of_natDegree_lt gt]
  exact e.symm.trans_le gt.le

lemma terminal (tr : Track D n e) (piv : Pivots V D) (df : Defined (generated s) V)
    (pay : s.card + e + n ≤ n^2) (unit : (1:K[X]) ∈ V) (h₁ : f ∈ V)
    (h₂ : g ∈ V) (ord : g.natDegree ≤ f.natDegree) (fresh : f*g ∉ V)
    (hp : p ∈ adjoin V (f*g)) (out : p ∉ V) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (big : n^2+n ≤ r) : ∃ z, Last D n e r f.natDegree g.natDegree z := by
  obtain ⟨F,G,hF,hG,eF,eG,hout,eq⟩ := normalize_pair unit h₁ h₂ fresh
  rw [eq] at hp
  obtain ⟨v,u,hv,hz,zle,mon,eu,ez,rows,adj,pnext⟩ :=
    monic_remainder piv hout tr.fixed.1
  have ok := Choice.of_pair hF hG piv (by omega) hv hz zle
  obtain ⟨t,paid,dt⟩ := pay_fee hF hG piv hv df tr.card tr.fixed.1 rfl mon eu ez rows adj
  have hlow : (F*G-v).natDegree ≤ r := by
    rw [←ez,←hd]
    apply new_pivot_le piv (by rwa [ez]) _ out
    rwa [←adj]
  have cnt := readout_low dt pnext hp hd hi
  rw [Finset.card_insert_of_notMem hz,tr.card,rank_insert hz,
    ite_eq_right hlow.not_gt] at cnt
  have nn : p ≠ 0 := fun he => out (he ▸ V.zero_mem)
  have rd := pnext.mem hp nn
  rw [hd] at rd
  obtain ⟨ha,ca⟩ := last_le tr piv df pay unit hF hG hp out hd hi big
  rw [mul_comm] at hp
  obtain ⟨_,cb⟩ := last_le tr piv df pay unit hG hF hp out hd hi big
  rw [←eF,←eG]
  exact ⟨_,ok,hlow,rd,ha,ca,cb,by omega⟩

theorem necessary (h : IndependentPoint b (n+1) r) (hn : 2 ≤ n) (big : n^2+n ≤ r) :
    ∃ D e a b z, Track D n e ∧ Last D n e r a b z := by
  obtain ⟨K,_,_,p,k,V,hk,hp,hit,hd,hi⟩ := h.history
  have eq : k = n+1 := by
    by_contra ne
    have h₁ := Nat.pow_le_pow_left (show k ≤ n by omega) 2
    have h₂ := (history_budget hp).upper hit hi
    omega
  subst k
  cases hp with
  | @step _ V f g old hf hg _ fresh =>
    have prev := history_budget old
    have out : p ∉ V := by
      intro mem
      have := prev.upper mem hi
      omega
    obtain ⟨D,e,s,tr,piv,df,pay⟩ := prev.data
    rcases le_total g.natDegree f.natDegree with le|le
    · obtain ⟨z,last⟩ := terminal tr piv df pay (unit_mem old) hf hg le fresh hit out hd hi big
      exact ⟨_,_,_,_,_,tr,last⟩
    rw [mul_comm] at fresh hit
    obtain ⟨z,last⟩ := terminal tr piv df pay (unit_mem old) hg hf le fresh hit out hd hi big
    exact ⟨_,_,_,_,_,tr,last⟩

end
end MultiplicationBudget.KhanBounds
