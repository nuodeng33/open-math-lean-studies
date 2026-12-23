module

public import StructureCompetition.IsolatedGaps.Table

/-! Cost of the last normalized product and the whole final readout, including arbitrary scale. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {V : Reg} {p q Z : ℝ[X]} {D : Finset ℕ} {e : ℕ → ℝ[X]}
  {s : Finset ℝ} {j : ℕ}

lemma final_readout (he : GateRows V D e) (hr : Recorded s D e)
    (hk : Known s p) (hz : Z ∈ augment V p) :
    ∃ t : Finset ℝ, Known t Z ∧ t.card ≤ s.card+D.card+1 := by
  obtain ⟨w,hw,x,rfl⟩ := mem_augment.mp hz
  let u := recordRows s D w
  have hs : s ⊆ u := incl_record ..
  have ha : Known u w := (hr.mono hs).recover he hw (fun _ hi => record_known _ _ hi)
  let t := insert x u
  have ht : u ⊆ t := Finset.subset_insert _ _
  have hx : x ∈ scalars t := scalar_recorded (Finset.mem_insert_self ..)
  rw [smul_eq_C_mul]
  refine ⟨t,(ha.mono ht).add ((hk.mono (hs.trans ht)).scale hx),?_⟩
  exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (record_size ..) _)

lemma last_cost (he : GateRows V (insert j D₀) e) (hr : Recorded s (insert j D₀) e)
    (hp : GateInput V p) (hq : GateInput V q) (hz : Z ∈ augment V (p*q)) :
    ∃ t : Finset ℝ, Known t Z ∧
      t.card ≤ s.card+price (insert j D₀) p.natDegree q.natDegree+10 := by
  obtain ⟨u,hu,hk,hc⟩ := hr.product he hp hq
  obtain ⟨t,ht,hd⟩ := final_readout he (hr.mono hu) hk hz
  have hh : (insert j D₀).card ≤ 9 :=
    (Finset.card_insert_le ..).trans_eq (by decide)
  exact ⟨t,ht,by unfold price;omega⟩

lemma exit_at (he : GateRows V (insert j D₀) e) (hb : j ≤ 52)
    (hp : GateInput V p) (hq : GateInput V q) (hl : q.natDegree ≤ p.natDegree)
    (hz : Z ∈ augment V (p*q)) (hd : Z.natDegree = 56) :
    ExitAt j p.natDegree q.natDegree := by
  have hu : bounded V 52 := by
    apply he.bounded
    intro i hi
    rcases Finset.mem_insert.mp hi with h|h
    · omega
    rw [mem_first_rows] at h
    omega
  have ht := high_output hu hz (by omega)
  rw [hp.monic.natDegree_mul hq.monic] at ht
  exact ⟨he.shape _ hp.mem hp.monic.ne_zero,he.shape _ hq.mem hq.monic.ne_zero,
    hq.positive,hl,ht.symm.trans hd⟩

end

end StructureCompetition.IsolatedGaps
