module

public import StructureCompetition.IsolatedGaps.Header

/-! Exact monic readouts determine the three coefficients and the full reduced tail. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l : Level} {Y Q b : ℝ[X]} {z β g v δ h : ℝ} {P : Prefix}

theorem monic_member (hy : Y.coeff l.degree = 1) (hq : Q.coeff l.degree = 1) :
    Y ∈ augment (old P l) Q ↔ Y-Q ∈ old P l := by
  constructor
  · intro hm
    obtain ⟨x,hx,t,eq⟩ := mem_augment.mp hm
    have ht : t = 1 := by
      have hh := old_bounded P l _ hx
      have hg := cap_gap l
      rw [← eq,coeff_add,smul_eq_C_mul,coeff_C_mul,hq,mul_one,
        coeff_eq_zero_of_natDegree_lt (show x.natDegree < l.degree by omega),zero_add] at hy
      exact hy
    rw [← eq,ht,one_smul,add_sub_cancel_right]
    exact hx
  intro hm
  simpa using (augment (old P l) Q).add_mem (old_mem hm) (new_mem _ _)

lemma above_eq (hm : Y-Q ∈ old P l) {i : ℕ} (hi : cap l < i) : Y.coeff i = Q.coeff i := by
  have hz := coeff_eq_zero_of_natDegree_lt ((old_bounded P l _ hm).trans_lt hi)
  rw [coeff_sub] at hz
  exact sub_eq_zero.mp hz

theorem Head.read (hy : Head l Y z β g) (hq : Head l Q v δ h)
    (hm : Y ∈ augment (old P l) Q) : z = v ∧ β = δ ∧ g = h := by
  have hu := (monic_member hy.top hq.top).mp hm
  have hh := cap_gap l
  exact ⟨hy.2.1.symm.trans ((above_eq hu (by omega)).trans hq.2.1),
    hy.2.2.1.symm.trans ((above_eq hu (by omega)).trans hq.2.2.1),
    hy.2.2.2.symm.trans ((above_eq hu (by omega)).trans hq.2.2.2)⟩

def reduced (P : Prefix) (l : Level) (Y : ℝ[X]) (z β : ℝ) :=
  strip P l (tail l Y z β)

lemma Head.bare (hy : Head l Y z β g) (P : Prefix) :
    Bare l (reduced P l Y z β) := strip_bare P l hy.tail_degree

lemma Head.reduced_fifth (hy : Head l Y z β g) (P : Prefix) :
    (reduced P l Y z β).coeff (l.degree-5) = g :=
  (strip_fifth _ _ _).trans hy.tail_fifth

lemma readout_iff (hy : Head l Y z β g) (hb : Bare l b) :
    Y ∈ augment (old P l) (header l z β + b) ↔ reduced P l Y z β = b := by
  rw [monic_member hy.top (head_add l z β hb.1).top,reduced,(strip_rule P l).eq_iff hb.2,
    tail,sub_add_eq_sub_sub]

theorem reduced_readout (hy : Head l Y z β g) (P : Prefix) :
    ∃! b, Bare l b ∧ Y ∈ augment (old P l) (header l z β + b) := by
  refine ⟨reduced P l Y z β,⟨hy.bare P,(readout_iff hy (hy.bare P)).mpr rfl⟩,?_⟩
  rintro b ⟨hb,hm⟩
  exact ((readout_iff hy hb).mp hm).symm

lemma bare_reduced (P : Prefix) (hb : Bare l b) (z β : ℝ) :
    reduced P l (header l z β + b) z β = b := by
  rw [reduced,tail,add_sub_cancel_left]
  exact (strip_rule P l).fix hb.2

theorem zero_slice_readout (hy : Head l Y z 0 g) :
    let P := zeroSlice l z g
    Program initial (l.budget-1) (old P l) ∧
      Y ∈ augment (old P l) Y ∧ finrank ℝ (augment (old P l) Y) = l.budget+2 ∧
      Head l (realProduct P l) z 0 g :=
  ⟨old_program _ _,new_mem _ _,state_rank _ hy.degree,zero_head _ _ _⟩

end

end StructureCompetition.IsolatedGaps
