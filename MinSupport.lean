module

public import Optimality

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

def supp (z : Code m) := Finset.univ.filter fun i => 0 < z i

@[simp] theorem mem_supp (i : Fin m) : i ∈ supp z ↔ 0 < z i := by simp [supp]

def extend (J : Finset (Fin m)) (c : J → ℝ) : Code m :=
  fun i => if h : i ∈ J then c ⟨i,h⟩ else 0

@[simp] theorem extend_apply {J : Finset (Fin m)} (c : J → ℝ) (j : J) :
    extend J c j = c j := by simp [extend]

def synth (U : Dict E m) (J : Finset (Fin m)) (c : J → ℝ) : E :=
  ∑ j, c j • (U j : E)

theorem fit_extend {J : Finset (Fin m)} (c : J → ℝ) :
    fit U (extend J c) = synth U J c := by
  unfold fit synth
  rw [← Finset.sum_subset (Finset.subset_univ J) (f := fun i => extend J c i • (U i:E))
    (fun i _ hi => by simp [extend, hi]),
    ← Finset.sum_coe_sort J]
  simp

theorem extend_restrict (hz : 0 ≤ z) :
    extend (supp z) (fun j => z j) = z := by
  funext i
  by_cases hi : i ∈ supp z
  · simp [extend,hi]
  have he : z i = 0 := le_antisymm (not_lt.mp (mt (mem_supp _).mpr hi)) (hz i)
  simp [extend,hi,he]

theorem reduce_support (hl : 0 < lam) (hz : Minimizes lam y U z)
    {w : Code m} (hw : fit U w = 0) (hs : ∀ i, i ∉ supp z → w i = 0)
    (hp : ∃ j, 0 < w j) :
    ∃ z', Minimizes lam y U z' ∧ (supp z').card < (supp z).card := by
  have hs' (i) (h : 0 < w i) : i ∈ supp z := by
    by_contra hn
    exact h.ne' (hs i hn)
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image (supp w) (fun i => z i / w i)
    ⟨j,(mem_supp j).mpr hj⟩
  have hk' := (mem_supp k).mp hk
  let t := z k / w k
  have ht : 0 < t := div_pos ((mem_supp k).mp (hs' k hk')) hk'
  let z' : Code m := fun i => z i - t * w i
  have hn : 0 ≤ z' := by
    intro i
    apply sub_nonneg.mpr
    rcases le_or_gt (w i) 0 with hi|hi
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hi).trans (hz.1 i)
    exact (le_div_iff₀ hi).mp (hm i ((mem_supp i).mpr hi))
  have hs'' : supp z' ⊆ supp z := by
    intro i hi
    by_contra hx
    have hp' := (mem_supp _).mp hi
    apply hx
    apply (mem_supp _).mpr
    simpa [z',hs i hx] using hp'
  have hf : fit U z' = fit U z := by
    calc fit U z' = fit U z - t • fit U w := by
           simp only [fit,z',sub_smul,mul_smul,Finset.sum_sub_distrib,Finset.smul_sum]
         _ = _ := by rw [hw,smul_zero,sub_zero]
  refine ⟨z', (kkt_iff hl hn).mpr ?_, Finset.card_lt_card ⟨hs'',?_⟩⟩
  · rw [hf]
    exact ⟨(kkt hl hz).1,fun i hi =>
      (kkt hl hz).2 i ((mem_supp _).mp (hs'' ((mem_supp _).mpr hi)))⟩
  · intro h
    have hp' := (mem_supp _).mp (h (hs' k hk'))
    simpa [z',t,div_mul_cancel₀ _ hk'.ne'] using hp'

/-- Minimal positive support is linearly independent, even for dependent
    dictionaries with duplicates and zero code. -/
theorem independent_optimum (hl : 0 < lam) (y : E) (U : Dict E m) :
    ∃ z, Minimizes lam y U z ∧ LinearIndependent ℝ (fun i : supp z => (U i : E)) := by
  classical
  have h : ∃ n, ∃ z, Minimizes lam y U z ∧ (supp z).card = n := by
    obtain ⟨z,hz⟩ := min_exists hl y U
    exact ⟨_,z,hz,rfl⟩
  obtain ⟨z,hz,hn⟩ := Nat.find_spec h
  refine ⟨z,hz,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc j
  have aux (w : Code m) (hw : fit U w = 0) (hs : ∀ i, i ∉ supp z → w i = 0) :
      w j ≤ 0 := by
    by_contra! hp
    obtain ⟨z',hz',hs'⟩ := reduce_support hl hz hw hs ⟨j,hp⟩
    exact (not_lt_of_ge (Nat.find_min' h ⟨z',hz',rfl⟩)) (hs'.trans_eq hn)
  let w := extend (supp z) c
  have hw : fit U w = 0 := (fit_extend c).trans hc
  have hs (i) (hi : i ∉ supp z) : w i = 0 := by simp [w,extend,hi]
  have hneg : fit U (-w) = 0 := by
    rw [show fit U (-w) = -fit U w from by simp [fit],hw,neg_zero]
  have h₁ := aux w hw hs
  have h₂ := aux (-w) hneg (fun i hi => by simp [hs i hi])
  simpa [w] using le_antisymm h₁ (neg_nonpos.mp (show -w j ≤ 0 from h₂))

#print axioms independent_optimum
end Dictionary
