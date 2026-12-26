import StructureCompetition.PencilSelection.GateCeiling
/-! Chapter 6: necessary history restrictions for *actual* eight-product programs
on generic degree-56 coefficient vectors, before the monic/centered change of slice.
No claim that every surviving discrete history is dominant.  Faithful generalization
of RecordedScalars.forty_five_parameters, RecordedColumns.Recorded.finish, and
GateCeiling.GateHistory.length_seven from the frozen original program replay. -/
namespace MF25.ChapterSix.RealHistory
open Polynomial StructureCompetition.PencilSelection Submodule Module
open scoped Polynomial
noncomputable section
variable {s : Finset ℝ} {p q : ℝ[X]} {V W : Reg} {D : Finset ℕ}
variable {e f : ℕ → ℝ[X]} {d k z : ℕ} {l : GateWord}

theorem independent_cost {n : ℕ}
    (hi : AlgebraicIndependent ℚ (fun j : Fin n => p.coeff j.val))
    (h : Known s p) : n ≤ s.card := by
  let v (j : Fin n) := p.coeff j.val
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (Set.range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (s : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic (h i.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb

theorem actual_end_test (h : Funded V D k) (hp : p ∈ V) (hd : p.natDegree = d)
    (hpos : 0 < d) (hi : AlgebraicIndependent ℚ (fun i : Fin (d+1) => p.coeff i.val)) :
    d ∈ D ∧ d+1 ≤ k+(D.filter (fun i=>i≤d)).card := by
  obtain ⟨e,s,hg,hr,hk⟩ := h
  have hn : p ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
  refine ⟨hd ▸ hg.shape p hp hn, ?_⟩
  let A := D.filter (fun i=>i≤d)
  have he : Known (recordRows s A p) p := by
    refine (hr.mono (incl_record ..)).recover hg hp ?_
    intro i hi
    rcases le_or_gt i d with hu|hu
    · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu⟩)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    exact (scalars _).zero_mem
  exact (independent_cost hi he).trans ((record_size ..).trans (Nat.add_le_add_right hk _))

/-- A new pivot above the chosen target degree cannot change that target slice.
This is about the actual register spaces, not a formal multiplicative degree cap. -/
theorem pivot_slice_stable (h : GateRows V D e) (h' : GateRows W (insert z D) f)
    (hle : V ≤ W) (hz : p.natDegree < z) : p ∈ W ↔ p ∈ V := by
  refine ⟨fun hp => ?_,fun hp => hle hp⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h.enter hn
  have h₃ := h'.shape _ (W.sub_mem hp (hle (h.proj_mem p))) h₁
  have h₄ := (Finset.mem_insert.mp h₃).resolve_right h₂
  change (rowRemainder D e p).natDegree = z at h₄
  have hh := h.rem_degree p
  omega

def Room56 (l : GateWord) (r : ℕ) : Prop :=
  56 ≤ gateHeight (gatePivots l) * 2^r ∧ l.length^2 ≤ gateSpent l + l.length + 9

theorem pre_room (h : GateHistory l V) {a b z r : ℕ} (hm : Move (gatePivots l) a b z)
    (hr : Room56 ((a,b,z)::l) r) : Room56 l (r+1) := by
  obtain ⟨hd,hk⟩ := hr
  rw [gatePivots] at hd
  rw [gateSpent,List.length_cons,add_sq] at hk
  refine ⟨?_,by have := h.ceiling hm;omega⟩
  rw [pow_succ',←mul_assoc]
  exact hd.trans (Nat.mul_le_mul_right _ hm.doubles)

theorem length_eight (h : GateHistory l V) (hl : l.length ≤ 8)
    (hp : p ∈ V) (hd : p.natDegree = 56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) :
    l.length = 8 ∧ Room56 l 0 := by
  obtain ⟨hz,hk⟩ := actual_end_test h.funded hp hd (by decide) hi
  have hc := Finset.card_filter_le (gatePivots l) (fun i => i ≤ 56)
  rw [h.card] at hc
  have hs := h.spent_le
  have he : l.length = 8 := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show l.length ≤ 7 by omega) 2
    omega
  refine ⟨he,?_,?_⟩
  · rw [pow_zero,mul_one]
    exact Finset.le_sup (f := id) hz
  rw [he] at hc ⊢
  omega

/-- If all 57 raw coordinates are independent, the actual last new pivot is at most 56,
even if older gates had degrees higher than 56. -/
theorem last_at_most {a b z : ℕ} (h : GateHistory ((a,b,z)::l) W) (hl : l.length ≤ 7)
    (hp : p ∈ W) (hd : p.natDegree = 56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) : z ≤ 56 := by
  by_contra! hz
  cases h with
  | push prev _ _ _ _ _ _ paid =>
    obtain ⟨e,_,old,_,_⟩ := prev.funded
    obtain ⟨f,_,new',_,_⟩ := paid
    have hprev := (pivot_slice_stable old new' le_sup_left (hd.trans_lt hz)).mp hp
    have hh := (length_eight prev (by omega) hprev hd hi).1
    omega

theorem original_program_history56 (h : Program initial 8 V) (hp : p ∈ V)
    (hd : p.natDegree = 56)
    (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) :
    ∃ a b z l, GateHistory ((a,b,z)::l) V ∧ l.length=7 ∧ z≤56 ∧
      Room56 ((a,b,z)::l) 0 ∧ 56∈gatePivots ((a,b,z)::l) ∧
      57≤gateSpent ((a,b,z)::l) + ((gatePivots ((a,b,z)::l)).filter (fun i=>i≤56)).card := by
  obtain ⟨l,hh,hn⟩ := recorded_history h
  obtain ⟨hlen,hr⟩ := length_eight hh hn hp hd hi
  obtain ⟨hd₁,hd₂⟩ := actual_end_test hh.funded hp hd (by decide) hi
  cases l with
  | nil => simp at hlen
  | cons x l =>
    obtain ⟨a,b,z⟩ := x
    rw [List.length_cons] at hlen
    exact ⟨a,b,z,l,hh,by omega,last_at_most hh (by omega) hp hd hi,hr,hd₁,hd₂⟩

#print axioms pivot_slice_stable
#print axioms pre_room
#print axioms original_program_history56
end
end MF25.ChapterSix.RealHistory
