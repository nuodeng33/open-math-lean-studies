module

public import KhanSieve.Drop

/-! Some actual product attains the largest pivot. Doubling forces both inputs to be second-largest. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

variable {K : Type} [Field K] {V W : Space K} {p w f g F G : K[X]}

lemma positive_degree (h : 0 < p.natDegree) : p ≠ 0 := by
  intro he
  rw [he,natDegree_zero] at h
  omega

theorem history_max (hist : History b k V) (hw : w ∈ V) (big : 1 < w.natDegree) :
    ∃ f ∈ V, ∃ g ∈ V, 0 < f.natDegree ∧ 0 < g.natDegree ∧
      f*g ∈ V ∧ w.natDegree ≤ (f*g).natDegree := by
  induction hist generalizing w with
  | start => have := inputs_degree_le_one w hw;omega
  | @step k V p q old hp hq _ fresh ih =>
    rcases le_or_gt w.natDegree (p*q).natDegree with hi|hi
    · exact ⟨p,old_mem hp,q,old_mem hq,input_pos hq fresh,
        input_pos hp (by rwa [mul_comm]),new_mem _ _,hi⟩
    obtain ⟨v,hv,c,he⟩ := split_mem hw
    have ht : (c • (p*q)).natDegree < w.natDegree := (natDegree_smul_le ..).trans_lt hi
    have hl := natDegree_add_le v (c • (p*q))
    have he' : w.natDegree ≤ v.natDegree := by rw [← he] at hl;omega
    obtain ⟨f,hf,g,hg,pf,pg,mem,le⟩ := ih hv (by omega)
    exact ⟨f,old_mem hf,g,old_mem hg,pf,pg,old_mem mem,he'.trans le⟩

lemma scalar_unit (hp : p ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (t • p).Monic := by
  have hl := leadingCoeff_ne_zero.mpr hp
  refine ⟨_,inv_ne_zero hl,?_⟩
  rw [Monic.def,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hl]

lemma high_witness (hist : History b k V) (piv : Pivots V D)
    (h : Shape D q) (hd : q.x = 2*q.y) :
    ∃ f ∈ V, ∃ g ∈ V, f.Monic ∧ g.Monic ∧
      f.natDegree = q.y ∧ g.natDegree = q.y ∧ f*g ∈ V := by
  obtain ⟨w,hw,_,he⟩ := (piv _).mp h.x
  have ho := h.order
  obtain ⟨f,hf,g,hg,pf,pg,hp,le⟩ := history_max hist hw (by omega)
  have nzf := positive_degree pf
  have nzg := positive_degree pg
  have top := h.top (piv.mem hp (mul_ne_zero nzf nzg))
  rw [natDegree_mul nzf nzg] at top le
  have hf' : f.natDegree ≤ q.y := by
    by_contra! hn
    have := h.unique_high (piv.mem hf nzf) hn
    omega
  have hg' : g.natDegree ≤ q.y := by
    by_contra! hn
    have := h.unique_high (piv.mem hg nzg) hn
    omega
  obtain ⟨a,ha,ma⟩ := scalar_unit nzf
  obtain ⟨c,hc,mc⟩ := scalar_unit nzg
  refine ⟨_,V.smul_mem a hf,_,V.smul_mem c hg,ma,mc,(natDegree_smul f ha).trans (by omega),
    (natDegree_smul g hc).trans (by omega),?_⟩
  rw [smul_mul_assoc,mul_smul_comm]
  exact V.smul_mem _ (V.smul_mem _ hp)

end
end MultiplicationBudget.KhanSieve
