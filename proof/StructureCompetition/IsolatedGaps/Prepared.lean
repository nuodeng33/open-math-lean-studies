module

public import StructureCompetition.IsolatedGaps.Bounded

/-! A common reduced representative for nonzero and zero third drop, before arbitrary extensions. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def third : Option Side → ℝ
  | none => 0
  | some _ => 1

def chart (l : Level) : Option Side → ℝ → ℝ → Prefix
  | none => zeroSlice l
  | some σ => fun z g => normal l z g σ.code

def state (l : Level) (k : Option Side) (z : ℝ) (b : ℝ[X]) : Reg :=
  augment (old (chart l k z (b.coeff (l.degree-5))) l) (header l z (third k)+b)

def Prepared (l : Level) (V : Reg) :=
  ∃ k z b, Bare l b ∧ V = state l k z b

def freeRows (l : Level) := Finset.range (l.degree-3) \ rows l
def pivots (l : Level) := insert l.degree (rows l)

lemma freeRows_size (l : Level) : (freeRows l).card + l.budget + 4 = l.degree := by
  have hh := cap_gap l
  have hn := l.degree_pos
  have hs : rows l ⊆ Finset.range (l.degree-3) := by
    intro i hi
    have := rows_bounded l hi
    exact Finset.mem_range.mpr (by omega)
  rw [freeRows,Finset.card_sdiff_of_subset hs,Finset.card_range,rows_size]
  cases l <;> decide

lemma pivots_card (l : Level) : (pivots l).card = l.budget+2 := by
  rw [pivots,Finset.card_insert_of_notMem,rows_size]
  intro h
  have := rows_bounded l h
  have := cap_gap l
  omega

variable {l : Level} {V : Reg} {c : ℝ}

theorem Basic.prepared (hw : Basic l c V) : Prepared l V := by
  rcases hw with ⟨Y,z,g,hy,rfl⟩|⟨σ,b,s,hb,rfl⟩
  · let P := zeroSlice l z g
    let b := reduced P l Y z 0
    have hb : Bare l b := hy.bare P
    have he : b.coeff (l.degree-5) = g := hy.reduced_fifth P
    have hm : Y ∈ augment (old P l) (header l z 0+b) := (readout_iff hy hb).mpr rfl
    refine ⟨none,z,b,hb,?_⟩
    rw [state,he,third,chart]
    exact augment_eq ((monic_member hy.top (head_add _ _ _ hb.1).top).mp hm)
  exact ⟨some σ,fold l σ c b s,b,hb,rfl⟩

lemma Prepared.one (h : Prepared l V) : (1 : ℝ[X]) ∈ V := by
  obtain ⟨k,z,b,_,rfl⟩ := h
  exact old_mem (old_V _ _ (early_le_V _ early_one))

lemma Prepared.dichotomy (h : Prepared l V) {p : ℝ[X]} (hp : p ∈ V) :
    p.natDegree ≤ cap l ∨ p.natDegree = l.degree := by
  obtain ⟨k,z,b,hb,rfl⟩ := h
  have he := (head_add _ z (third k) hb.1).degree
  let P := chart l k z (b.coeff (l.degree-5))
  have hh := cap_gap l
  have hi : cap l < (header l z (third k)+b).natDegree := by omega
  exact (high_augment (old_bounded P l) hi hp).imp (old_bounded P l _) (fun h => h.trans he)

lemma Prepared.bound (h : Prepared l V) : bounded V l.degree := by
  intro p hp
  have := h.dichotomy hp
  have := cap_gap l
  omega

lemma Prepared.rank (h : Prepared l V) : finrank ℝ V = l.budget+2 := by
  obtain ⟨k,z,b,hb,rfl⟩ := h
  exact state_rank _ (head_add _ _ _ hb.1).degree

end

end StructureCompetition.IsolatedGaps
