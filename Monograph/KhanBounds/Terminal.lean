module

public import KhanBounds.Payment

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

variable {K : Type} [Field K] [CharZero K] {V : Space K} {f g p v : K[X]}
  {S : IntermediateField ℚ K} {D : Finset ℕ} {s : Finset K} {r : ℕ}

/-- A final factor is completely determined by the rows whose shifted
degree does not exceed the output degree, once the rest is known. -/
lemma last_factor (h : Defined S V) (piv : Pivots V D) (hg : g ∈ V) (hf : Over S f)
    (fn : f ≠ 0) (hv : Over S v) (cap : (v+f*g).natDegree ≤ r)
    (paid : ∀ j ∈ D, f.natDegree+j ≤ r → g.coeff j ∈ S) : Over S g := by
  apply over_of_killed
  intro u h₀
  by_contra ne
  have hz : act u v = 0 := by
    ext i
    rw [coeff_act,coeff_zero]
    exact scalar_zero u h₀ (hv i)
  have small := degree_act u cap
  rw [act_add,hz,zero_add,act_mul u hf,natDegree_mul fn ne] at small
  apply leadingCoeff_ne_zero.mpr ne
  rw [←coeff_natDegree,coeff_act]
  exact scalar_zero u h₀ (paid _ (piv.mem (h S le_rfl u g hg) ne) small)

omit [CharZero K] in
lemma absorb_first (unit : (1:K[X]) ∈ V) (hf : Clean V f) (hg : g ∈ V) (hp : p ∈ adjoin V (f*g)) :
    ∃ v ∈ V, ∃ q ∈ V, p = v+f*q ∧ v.coeff f.natDegree = 0 := by
  obtain ⟨v,hv,a,rfl⟩ := split_mem hp
  let b := v.coeff f.natDegree
  refine ⟨v-b • f,V.sub_mem hv (V.smul_mem _ hf.mem),
    a • g + C b,V.add_mem (V.smul_mem _ hg) (scalar_mem unit _),?_,?_⟩
  · simp only [smul_eq_C_mul]
    ring
  simp [smul_eq_C_mul,hf.normal.coeff_natDegree,b]

def bottom (D : Finset ℕ) (a r : ℕ) := D.filter (fun j => a+j ≤ r)

lemma readout (h : Defined (generated s) V) (piv : Pivots V D) (hp : p ∈ V)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r+1 ≤ s.card+D.card := by
  classical
  let t := s ∪ D.image p.coeff
  have ht := h.mono (generated_mono (show s ⊆ t from Finset.subset_union_left))
  have hx : Over (generated t) p := ht.known piv hp fun j hj _ =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem p.coeff hj))
  exact (param_bound hi fun i => hx i.val).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _))

theorem last_count (h : Defined (generated s) V) (piv : Pivots V D)
    (unit : (1:K[X]) ∈ V) (hf : Clean V f) (hg : g ∈ V) (hp : p ∈ adjoin V (f*g))
    (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r+1 ≤ s.card + (lower D f.natDegree).card + (D.card-1) +
      (bottom D f.natDegree r).card := by
  classical
  obtain ⟨v,hv,q,hq,rfl,hz⟩ := absorb_first unit hf hg hp
  let A := (lower D f.natDegree).image f.coeff
  let B := (D.erase f.natDegree).image v.coeff
  let C := (bottom D f.natDegree r).image q.coeff
  let t := s ∪ A ∪ B ∪ C
  have hs : s ⊆ t := Finset.Subset.trans
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) Finset.subset_union_left
  have ht := h.mono (generated_mono hs)
  have fp := hf.known ht piv fun _ hj => in_generated (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f.coeff hj))))
  have vp : Over (generated t) v := by
    apply ht.known piv hv
    intro j hj _
    by_cases he : j = f.natDegree
    · rw [he,hz]
      exact (generated t).zero_mem
    exact in_generated (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem v.coeff (Finset.mem_erase.mpr ⟨he,hj⟩))))
  have qp := last_factor ht piv hq fp hf.normal.ne_zero vp hd.le fun j hj le =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem q.coeff
      (Finset.mem_filter.mpr ⟨hj,le⟩)))
  have xp : Over (generated t) (v+f*q) := by
    intro j
    rw [coeff_add]
    exact (generated t).add_mem (vp j) (fp.mul qp j)
  have bound := param_bound hi fun i => xp i.val
  have bc : B.card ≤ D.card - 1 := Finset.card_image_le.trans_eq
    (Finset.card_erase_of_mem (piv.mem hf.mem hf.normal.ne_zero))
  exact bound.trans ((Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add
      ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)) bc))
    Finset.card_image_le))

end
end MultiplicationBudget.KhanBounds
