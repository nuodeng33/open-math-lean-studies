module

public import StructureCompetition.PencilSelection.Rank

/-!
# Distinct leading rows certify a moving independent family

The degree test is imposed only at the limit. No upper degree
restrictions are placed on the columns in the moving family.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def ExactSize (S : Reg) (d : ℕ) : Prop := FiniteDimensional ℝ S ∧ finrank ℝ S = d

def Pivots (S : Reg) (ds : List ℕ) : Prop :=
  ∀ p ∈ S, p ≠ 0 → p.natDegree ∈ ds

structure Tracked (V : ℕ → Reg) (S : Reg) (ds : List ℕ) : Prop where
  stable : Stable V S
  pivots : Pivots S ds
  size : ExactSize S ds.length
  sizes : ∀ᶠ n in atTop, ExactSize (V n) ds.length

variable {U V : ℕ → Reg} {S T : Reg} {ds : List ℕ} {d : ℕ}
  {p : ℕ → ℝ[X]} {f : ℝ[X]}

lemma ExactSize.extend (h : ExactSize S d) (hf : f ∉ S) :
    ExactSize (augment S f) (d+1) := by
  have := h.1
  exact ⟨inferInstance,by rw [rank_augment hf,h.2]⟩

lemma ExactSize.eq (h : ExactSize S d) (ht : Sized T d) (hs : S ≤ T) : S = T := by
  have := ht.1
  exact Submodule.eq_of_le_of_finrank_le hs (ht.2.trans_eq h.2.symm)

lemma Pivots.outside (h : Pivots S ds) (hf : f ≠ 0) (hd : f.natDegree ∉ ds) :
    f ∉ S := fun hp => hd (h _ hp hf)

lemma Pivots.extend (h : Pivots S ds) (hd : f.natDegree = d) (hne : d ∉ ds) :
    Pivots (augment S f) (d::ds) := by
  intro p hp hn
  obtain ⟨q,hq,a,rfl⟩ := mem_augment.mp hp
  by_cases ha : a = 0
  · simp only [ha,zero_smul,add_zero] at hn ⊢
    exact List.mem_cons_of_mem _ (h _ hq hn)
  have he : (a • f).natDegree = d := (natDegree_smul f ha).trans hd
  by_cases hz : q = 0
  · rw [hz,zero_add,he]
    exact List.mem_cons_self
  have hm := h _ hq hz
  have hq : q.natDegree ≠ d := by rintro rfl; exact hne hm
  rcases lt_or_gt_of_ne hq with hl|hr
  · rw [natDegree_add_eq_right_of_natDegree_lt (hl.trans_eq he.symm),he]
    exact List.mem_cons_self
  rw [natDegree_add_eq_left_of_natDegree_lt (he.trans_lt hr)]
  exact List.mem_cons_of_mem _ hm

theorem tracked_bot : Tracked (fun _ => ⊥) ⊥ [] := by
  have hs : ExactSize ⊥ 0 := ⟨inferInstance,finrank_bot _ _⟩
  exact ⟨stable_bot,fun _ hp h => (h (by simpa using hp)).elim,hs,Eventually.of_forall fun _ => hs⟩

theorem Tracked.extend (h : Tracked U S ds) (hp : CoeffLimit p f)
    (hf : f ≠ 0) (hd : f.natDegree = d) (hne : d ∉ ds) :
    Tracked (fun n => augment (U n) (p n)) (augment S f) (d::ds) := by
  have hx := h.pivots.outside hf (by rwa [hd])
  refine ⟨h.stable.extend hp hx,h.pivots.extend hd hne,h.size.extend hx,?_⟩
  filter_upwards [h.sizes,h.stable.fresh hp hx] with n hs he
  exact hs.extend he

theorem Tracked.step (h : Tracked U S ds) (hp : CoeffLimit p f)
    (hd : f.natDegree = d) (hpos : 0 < d) (hne : d ∉ ds) :
    Tracked (fun n => augment (U n) (p n)) (augment S f) (d::ds) := by
  refine h.extend hp ?_ hd hne
  rintro rfl
  rw [natDegree_zero] at hd
  exact hpos.ne hd

theorem Tracked.congr (h : Tracked U S ds) (hu : U =ᶠ[atTop] V) (hs : S = T) :
    Tracked V T ds := by
  subst T
  refine ⟨h.stable.congr hu,h.pivots,h.size,?_⟩
  filter_upwards [h.sizes,hu] with n hn he
  rwa [← he]

theorem Tracked.eq (h : Tracked U S ds) (hv : ∀ᶠ n in atTop, Sized (V n) ds.length)
    (hu : ∀ᶠ n in atTop, U n ≤ V n) : U =ᶠ[atTop] V := by
  filter_upwards [h.sizes,hv,hu] with n hs ht he
  exact hs.eq ht he

theorem tracked_first : Tracked (fun _ => first) first [2,1,0] := by
  have h := tracked_bot.extend (limit_const 1) one_ne_zero natDegree_one (by decide)
  simp only [augment,bot_sup_eq] at h
  exact (h.step (limit_const X) natDegree_X (by decide) (by decide)).step
    (limit_const (X^2)) (natDegree_X_pow _) (by decide) (by decide)

end
end StructureCompetition.PencilSelection
