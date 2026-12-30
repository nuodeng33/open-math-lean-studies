import KSFinalMsWitness65

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [Fintype I] in
theorem occ_prep (t : Index I n) (k i : I) :
    occurrences (prep k t) i = (if k=i then 1 else 0) + occurrences t i := by
  rw [← Int.ofNat_inj,Int.natCast_add,occ_delta,occ_delta,Fin.sum_univ_succ]
  simp only [prep,Fin.cons_zero,Fin.cons_succ,delta,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

omit [Fintype I] in
theorem occ_relabel (t : Index I n) (π : Equiv.Perm (Fin n)) (i : I) :
    occurrences (t ∘ π) i=occurrences t i := by
  rw [← Int.ofNat_inj,occ_delta,occ_delta]
  exact Fintype.sum_equiv π _ _ fun _ => rfl

theorem deficient_after (t : Index I (n+2)) (k : I) (p q : Fin (n+2))
    (ht : t∈fibre p q k) (π : Equiv.Perm (Fin (n+2))) (hp : π p=0)
    (hq : π q=(0:Fin (n+1)).succ) (m : ℕ) (h : deficient m k t) :
    ∃ i, occurrences (suffix (t ∘ π.symm)) i<m := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp ht
  let s := t ∘ π.symm
  have he1 : s 0=k := by rw [show s=t ∘ π.symm from rfl,← hp,Function.comp_apply,
    Equiv.symm_apply_apply,h1]
  have he2 : s (0:Fin (n+1)).succ=k := by rw [show s=t ∘ π.symm from rfl,← hq,
    Function.comp_apply,Equiv.symm_apply_apply,h2]
  have hh : prep k (prep k (suffix s))=s := by
    rw [reset_suffix,self_reset]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he1,he2⟩
  have hs : occurrences (prep k (prep k (suffix s))) i = occurrences t i := by
    rw [hh]
    exact occ_relabel t π.symm i
  rw [occ_prep,occ_prep] at hs
  refine ⟨i,?_⟩
  change occurrences (suffix s) i<m
  by_cases hn : k=i <;> simp only [hn,ite_true,ite_false] at hs hi <;> omega

theorem branch_exists (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I (n+2)) (hx : x≠0) (m l : ℕ)
    (hn : n+2=Fintype.card I*m+2*l)
    (hb : balanced m x) (hm : 1<m) (hl : l<Fintype.card I) :
    ∃ π : Equiv.Perm (Fin (n+2)),
      first u (relabel π x)≠0 ∧ ¬ balanced m (first u (relabel π x)) := by
  obtain ⟨p,q,hp,t,ht,hd,he⟩ := forced_output u hu k x hx m l hn hb hm hl
  obtain ⟨π,h1,h2⟩ := send_two p q hp
  obtain ⟨i,hi⟩ := deficient_after t k p q ht π h1 h2 m hd
  have hz : first u (relabel π x) (suffix (t ∘ π.symm)) ≠ 0 := by
    rw [relabel_first u _ _ p q π h1 h2]
    exact he
  refine ⟨π,fun hh => hz (congrFun hh _),?_⟩
  intro hh
  have := hh _ hz i
  omega

end Mass
end
end KSFinal
