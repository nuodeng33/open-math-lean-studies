module

public import StructureCompetition.BinaryForms.Neighbors

/-! The derivative at an omitted site determines the signs on each pair of consecutive gaps. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {p q s b : ℝ} {S : Finset ℝ} {f : ℝ → ℝ} {d : ℕ} {P : ℝ[X]} {w : ℝ → ℝ}

theorem Lift.neighbor (h : Lift d P b S w) (hd : 0<d) (hc : 3≤S.card) (hs : s∈S)
    (hn : (rest S s).Nonempty) :
    (-1:ℝ)^d*traceForm d P ((rest S s).min' hn) = traceForm d P ((rest S s).max' hn) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have eq := Finset.card_image_of_injOn (chart_inj h.loc s)
  exact (h.shift s).endpoint (by rwa [eq]) (chart_top hs) hn

theorem Lift.skip (h : Lift d P b S w) (hd : 0<d) (hc : 3≤S.card)
    (hp : Gap S (p,s)) (hq : Gap S (s,q)) : traceForm d P p=traceForm d P q := by
  have h₀ := rest_card h.loc hp.right
  have hn : (rest S s).Nonempty := Finset.card_pos.mp (by rw [h₀];omega)
  have he := h.neighbor hd hc hp.right hn
  rw [next_min h.loc hq hn,prev_max h.loc hp hn,antipodal] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)) he.symm

theorem Lift.wrap (h : Lift d P b S w) (hd : 0<d) (hc : 3≤S.card) (hg : S.Nonempty)
    (hp : Gap S (p,S.max' hg)) : traceForm d P p=(-1:ℝ)^d * traceForm d P (S.min' hg) := by
  have h₀ := rest_card h.loc hp.right
  have hn : (rest S (S.max' hg)).Nonempty := Finset.card_pos.mp (by rw [h₀];omega)
  have he := h.neighbor hd hc hp.right hn
  rw [wrap_min h.loc hg hp hn,prev_max h.loc hp hn,antipodal,antipodal] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)) he.symm

theorem penultimate (hn : S.Nonempty) (hc : 2≤S.card) :
    ∃ p, Gap S (p,S.max' hn) := by
  let x := S.max' hn
  let T := S.erase x
  have ht : T.Nonempty := by
    apply Finset.card_pos.mp
    rw [show T=S.erase x from rfl,Finset.card_erase_of_mem (S.max'_mem hn)]
    omega
  have hm := T.max'_mem ht
  refine ⟨T.max' ht,Finset.mem_of_mem_erase hm,S.max'_mem hn,
    S.lt_max'_of_mem_erase_max' hn hm,?_⟩
  intro y hy he
  by_contra! h
  have hy' : y∈T := Finset.mem_erase.mpr ⟨h.ne,hy⟩
  exact he.not_ge (T.le_max' _ hy')

theorem last_extends {t : ℝ} (hl : ∀ x∈S, x<t) {u : ℝ × ℝ} (h : Gap S u) :
    Gap (insert t S) u := by
  have hn : S.Nonempty := ⟨_,h.left⟩
  rw [←gap_mem,gap_last hn hl]
  exact Finset.mem_insert_of_mem (gap_mem.mpr h)

theorem adjacent_products (S : Finset ℝ) (hs : ∀ s∈S, |f s|=1)
    (hr : ∀ p s q, Gap S (p,s) → Gap S (s,q) → f p=f q) :
    ∃ e : ℝ, |e|=1 ∧ ∀ u, Gap S u → f u.1*f u.2=e := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨1,abs_one,fun _ h => (Finset.notMem_empty _ h.left).elim⟩
  | insert t S hl ih =>
    by_cases h : S.Nonempty
    · let m := S.max' h
      have met : Gap (insert t S) (m,t) := by
        rw [←gap_mem,gap_last h hl]
        exact Finset.mem_insert_self _ _
      refine ⟨f m*f t,by rw [abs_mul,hs _ met.left,hs _ met.right,one_mul],fun u hu => ?_⟩
      rw [←gap_mem,gap_last h hl,Finset.mem_insert] at hu
      rcases hu with rfl|hu
      · rfl
      have hv := gap_mem.mp hu
      have hc := Finset.one_lt_card.mpr ⟨_,hv.left,_,hv.right,hv.lt.ne⟩
      obtain ⟨p,hp⟩ := penultimate h hc
      obtain ⟨e,_,he⟩ := ih (fun s hs' => hs s (Finset.mem_insert_of_mem hs'))
        (fun p s q g k => hr p s q (last_extends hl g) (last_extends hl k))
      have hh := hr _ _ _ (last_extends hl hp) met
      exact (he u hv).trans ((he _ hp).symm.trans (by dsimp only;rw [hh,mul_comm]))
    have h₀ := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    refine ⟨1,abs_one,fun u hu => ?_⟩
    have hx : u.1=t := Finset.mem_singleton.mp hu.left
    have hy : u.2=t := Finset.mem_singleton.mp hu.right
    exact (hu.lt.ne (hx.trans hy.symm)).elim

end
end StructureCompetition.BinaryForms
