import PrefixReverseLow
open MultiplicationBudget
open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds
namespace MF25.PrefixFreedom
noncomputable section
variable {K:Type} [Field K] {V:Space K} {D:Finset ℕ}
 theorem pivot_ext (piv:Pivots V D) {p q:K[X]} (hp:p∈V) (hq:q∈V)
    (h:∀ j∈D,p.coeff j=q.coeff j) : p=q := by
  apply sub_eq_zero.mp
  by_contra hn
  have hm:=piv.mem (V.sub_mem hp hq) hn
  exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,coeff_sub,h _ hm,sub_self])
 theorem pivot_fill (piv:Pivots V D) (n:ℕ) : ∀ v:ℕ→K,
    ∃ w∈V,w.natDegree≤n ∧ ∀ j∈D,j≤n→w.coeff j=v j := by
  induction n with
  | zero =>
    intro v
    by_cases h:0∈D
    · obtain ⟨u,hu,hn,hd⟩:=(piv 0).mp h
      refine ⟨(v 0/u.leadingCoeff) • u,V.smul_mem _ hu,(natDegree_smul_le ..).trans_eq hd,?_⟩
      have hcoef : u.coeff 0 = u.leadingCoeff:=by rw [←hd,coeff_natDegree]
      intro j _ hj
      have he:j=0:=by omega
      rw [he,smul_eq_C_mul,coeff_C_mul,hcoef,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hn)]
    · refine ⟨0,V.zero_mem,by simp,?_⟩
      intro j hj hj0
      exact (h ((show j=0 by omega) ▸ hj)).elim
  | succ n ih =>
    intro v
    by_cases h:n+1∈D
    · obtain ⟨u,hu,hn,hd⟩:=(piv (n+1)).mp h
      let a:=(v (n+1)/u.leadingCoeff) • u
      have ha:a∈V:=V.smul_mem _ hu
      have haD:a.natDegree≤n+1:=(natDegree_smul_le ..).trans_eq hd
      have hcoef:u.coeff (n+1)=u.leadingCoeff:=by rw [←hd,coeff_natDegree]
      have haq:a.coeff (n+1)=v (n+1):=by unfold a;rw [smul_eq_C_mul,coeff_C_mul,hcoef,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hn)]
      obtain ⟨w,hw,hwd,hc⟩:=ih (fun j=>v j-a.coeff j)
      refine ⟨w+a,V.add_mem hw ha,(natDegree_add_le ..).trans (max_le (hwd.trans (by omega)) haD),?_⟩
      intro j hj hjn
      rcases eq_or_lt_of_le hjn with rfl|hlt
      · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<n+1),zero_add,haq]
      · rw [coeff_add,hc _ hj (by omega)];ring
    · obtain ⟨w,hw,hd,hc⟩:=ih v
      refine ⟨w,hw,hd.trans (by omega),fun j hj hjn=>hc _ hj ?_⟩
      by_contra! bad
      exact h ((show j=n+1 by omega) ▸ hj)
variable [CharZero K]
 structure PositiveBasis (S:IntermediateField ℚ K) (V:Space K) (n:ℕ) where
  row : Fin n→K[X]
  mem : ∀ i,row i∈V
  fieldRow : ∀ i,Over S (row i)
  delta : ∀ x:ℕ, 0<x → (∃ p∈V,p.natDegree=x) →
    ∃ i, ∀ j, (row j).coeff x = if j=i then 1 else 0
  repr : ∀ p:K[X],p∈V→∃ c:K,∃ a:Fin n→K,p=C c+∑ i,a i • row i
 theorem positive_basis {S:IntermediateField ℚ K} {n:ℕ} (piv:Pivots V D)
    (defn:Defined S V) (h0:0∈D) (hD:D.card=n+1) (unit:(1:K[X])∈V) : Nonempty (PositiveBasis S V n) := by
  classical
  let E:=D.erase 0
  have hE:E.card=n:=by simpa only [E,hD,Nat.add_sub_cancel] using Finset.card_erase_of_mem h0
  let e:Fin n≃↥E:=(Finset.equivFinOfCardEq hE).symm
  have existsRow (i:Fin n):∃ b∈V,∀ j∈D,b.coeff j=(if j=(e i).val then 1 else 0):=by
    obtain ⟨b,hb,_bd,hc⟩:=pivot_fill piv (D.sup id) (fun j=>if j=(e i).val then 1 else 0)
    exact ⟨b,hb,fun j hj=>hc j hj (Finset.le_sup (f:=id) hj)⟩
  choose b hb hrow using existsRow
  have ob (i:Fin n):Over S (b i):=defn.known piv (hb i) fun j hj _=>by
    rw [hrow i j hj]
    split
    · exact S.one_mem
    · exact S.zero_mem
  have nz (i:Fin n):(e i).val≠0:=(Finset.mem_erase.mp (e i).property).1
  have hd : ∀ x:ℕ, 0<x → (∃ p∈V,p.natDegree=x) →
      ∃ i, ∀ j, (b j).coeff x = if j=i then 1 else 0 := by
    rintro x hx ⟨p,hp,he⟩
    have pn : p≠0 := by intro hn;rw [hn,natDegree_zero] at he;omega
    have hxD : x∈D := he ▸ piv.mem hp pn
    have hxE : x∈E := Finset.mem_erase.mpr ⟨hx.ne',hxD⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hxE⟩
    have hei : (e i).val = x := congrArg Subtype.val hi
    refine ⟨i,fun j => ?_⟩
    rw [hrow j x hxD]
    by_cases hji : j=i
    · subst j
      simp [hei]
    have hn : x≠(e j).val := fun h => hji (e.injective (Subtype.ext (h.symm.trans hei.symm)))
    simp [hji,hn]
  refine ⟨⟨b,hb,ob,hd,?_⟩⟩
  intro p hp
  let a:Fin n→K:=fun i=>p.coeff (e i).val
  refine ⟨p.coeff 0,a,?_⟩
  apply pivot_ext piv hp (V.add_mem (scalar_mem unit _) (V.sum_mem fun i _=>V.smul_mem _ (hb i)))
  intro j hj
  rw [coeff_add,finsetSum_coeff]
  simp only [smul_eq_C_mul,coeff_C_mul]
  by_cases hj0:j=0
  · subst j
    rw [coeff_C,ite_eq_left rfl]
    have hzero (i:Fin n):(b i).coeff 0=0:=by rw [hrow i 0 h0,ite_eq_right (Ne.symm (nz i))]
    simp only [hzero,mul_zero,Finset.sum_const_zero,add_zero]
  have hjE:j∈E:=Finset.mem_erase.mpr ⟨hj0,hj⟩
  obtain ⟨i,hi⟩:=e.surjective ⟨j,hjE⟩
  have hej:(e i).val=j:=congrArg Subtype.val hi
  rw [coeff_C,ite_eq_right hj0,zero_add,Finset.sum_eq_single i]
  · rw [hrow i j hj,ite_eq_left hej.symm,mul_one]
    exact (congrArg p.coeff hej).symm
  · intro k _ hki
    have hne:j≠(e k).val:=by
      intro he
      apply hki
      apply e.injective
      exact Subtype.ext (he.symm.trans hej.symm)
    rw [hrow k j hj,ite_eq_right hne,mul_zero]
  · intro he;exact (he (Finset.mem_univ _)).elim
#print axioms positive_basis
end
end MF25.PrefixFreedom
