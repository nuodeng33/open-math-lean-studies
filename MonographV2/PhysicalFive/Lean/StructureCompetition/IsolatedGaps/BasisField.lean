module

public import StructureCompetition.IsolatedGaps.DataField

/-! A reduced basis over the recorded field for each of the three starting spaces. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Tracked (s : Finset ℝ) (V : Reg) (D : Finset ℕ) :=
  ∃ e, GateRows V D e ∧ Recorded s D e

variable {s : Finset ℝ} {V : Reg} {D : Finset ℕ} {p : ℝ[X]} {n m : ℕ} {P : Prefix}

lemma Tracked.insert (h : Tracked s V D) (hv : bounded V m) (hp : Known s p)
    (hd : p.natDegree = n) (hn : m < n) :
    Tracked s (augment V p) (Insert.insert n D) := by
  obtain ⟨e,he,hr⟩ := h
  have hi : p ∉ V := above_bound hv (by omega)
  have hz : (rowRemainder D e p).natDegree = n := by
    have hlow := hv _ (he.proj_mem p)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega :
      (rowProjection D e p).natDegree < p.natDegree)).trans hd
  obtain ⟨_,_,_,_,hg⟩ := he.new_column hi
  rw [← hz]
  exact ⟨_,hg,hr.with_column (hr.pay_product hp) _⟩

lemma tracked_early (s : Finset ℝ) : Tracked s early baseRows := by
  have h : Tracked s initial {0,1} := ⟨_,gate_initial,fun _ _ => known_X_pow _ _⟩
  have h₂ : Tracked s first (insert 2 {0,1}) :=
    h.insert bounded_initial (known_X_pow s 2) (by simp) (by decide)
  rw [show baseRows = insert 4 (insert 2 {0,1}) by decide]
  exact h₂.insert (program_degree program_first) (known_X_pow s 4) (by simp) (by decide)

theorem track_old (hp : Specified s P) (l : Level) : Tracked s (old P l) (rows l) := by
  have ht : Known s P.T := hp.1.mul hp.2
  have hu : Tracked s P.U (insert 8 baseRows) :=
    (tracked_early _).insert (program_degree program_early) hp.1 (degree_H P) (by decide)
  have hv := hu.insert (bounded_U P) ht (degree_T P) (by decide)
  have h₅ : Tracked s (old P .six) (rows .six) :=
    hv.insert (bounded_V P) (ht.mul hp.1) (twenty_block P).degree (by decide)
  have h₆ : Tracked s (old P .seven) (rows .seven) :=
    h₅.insert (old_bounded P .six) (ht.mul ht) (square_block P).degree (by decide)
  cases l
  · exact h₅
  · exact h₆
  exact h₆.insert (old_bounded P .seven) ((ht.mul ht).mul (ht.mul hp.1))
    (fortyFour_block P).degree (by decide)

theorem track_last (hp : Specified s P) (l : Level) (hy : Known s p)
    (hd : p.natDegree = l.degree) : Tracked s (augment (old P l) p) (pivots l) :=
  (track_old hp l).insert (old_bounded P l) hy hd (by have := cap_gap l;omega)

theorem Prepared.funded {l : Level} (hv : Prepared l V) :
    Funded V (pivots l) ((freeRows l).card+1) := by
  obtain ⟨k,z,b,hb,rfl⟩ := hv
  obtain ⟨s,hs,hz,hk⟩ := data_field hb z
  obtain ⟨e,he,hr⟩ := track_last (chart_known hz (hk (l.degree-5)) l k) l
    ((header_known hz l k).add hk) (head_add _ _ _ hb.1).degree
  exact ⟨e,s,he,hr,hs⟩

theorem six_cost (hv : Prepared .six V) : Funded V (pivots .six) 23 := by
  rw [show 23 = (freeRows .six).card+1 by decide]
  exact hv.funded

end

end StructureCompetition.IsolatedGaps
