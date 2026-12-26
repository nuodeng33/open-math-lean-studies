module

public import RankCompetition.NR01.ShadowCenterGap

/-!
# The two sides at a boundary between triples
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U V : Finset (Fin r)} {p : Fin r}

def dual : Joint n r (r+1-d) where
  size := F.size
  dim := by have := F.pos;omega
  pos := by have := F.dim;omega
  H := F.U
  U := fun i => F.H (i+1)
  nonneg := F.row_nonneg
  row_nonneg := fun i => F.nonneg _
  prod := by
    intro i j
    rw [← slack_swap j i,← F.prod]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  cols := F.rows
  rows := by
    rw [show r+1-(r+1-d) = d by have := F.dim;omega]
    refine ⟨fun i => F.cols.1 _,?_⟩
    intro i s hi
    obtain ⟨j,hj,hu⟩ := F.move hi
    refine ⟨j-1,?_,?_⟩
    · simpa only [sub_add_cancel] using hj
    intro k hk
    have e : k+1 = j := hu (k+1) hk
    exact (add_sub_cancel_right _ _).symm.trans (congrArg (·-1) e)

theorem edge_set (x : Fin n) :
    ∃ U : Finset (Fin r), U.card = d+1 ∧ x ∈ F.block U ∧ x+1 ∈ F.block U := by
  have h1 : ¬F.A (x+1) ⊆ F.A x := by
    intro h
    exact (cyclic_step F.size x).1.symm (F.A_inj
      (eq_of_subset_of_card_le h (by rw [F.cols.1,F.cols.1])))
  obtain ⟨p,hp,hn⟩ := not_subset.mp h1
  have he : insert p (F.B x) = F.A (x+1) := by
    apply eq_of_subset_of_card_le (insert_subset hp (F.B_right x))
    rw [card_insert_of_notMem (fun e => hn (F.B_left x e)),F.B_size,F.cols.1]
  refine ⟨insert p (F.A x),by rw [card_insert_of_notMem hn,F.cols.1],
    F.mem_block.mpr (subset_insert _ _),F.mem_block.mpr ?_⟩
  rw [← he]
  exact insert_subset_insert _ (F.B_left x)

def middle (x : Fin n) := ∃ U, F.Center U x

theorem two_only (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hu : U.card = d+1) (hx : x ∈ F.block U) (hy : x+1 ∈ F.block U)
    (hx' : ¬F.middle x) (hy' : ¬F.middle (x+1)) :
    ∃ t, F.Gate U t (x-1) (x+1) := by
  obtain ⟨a,b,hr⟩ := stretch_exists F.size (lt_of_le_of_lt (F.card_block hu) (by omega)) hx hy
  obtain ⟨t,g⟩ := F.closing hu hr
  obtain ⟨h1,h2,h3,_⟩ := hr.ends F.size
  rcases F.run_shapes hn hs hu hr with ⟨rfl,he⟩|⟨rfl,he⟩
  · rw [he,mem_insert,mem_singleton] at hx
    rcases hx with e|rfl
    · rw [e,add_sub_cancel_right];exact ⟨t,g⟩
    exact (hr.after hy).elim
  have hm : F.middle (a+1+1) :=
    ⟨U,hu,by rw [add_sub_cancel_right]; exact h1,h2,h3⟩
  rw [he,mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact (hy' hm).elim
  · exact (hx' hm).elim
  exact (hr.after hy).elim

theorem dual_cover (hB : F.B x ⊆ F.A i) (hE : F.B a ⊆ F.A i)
    (ht : t ∉ F.B a) (hm : t ∈ F.A i) :
    a ∈ F.dual.block (insert t (F.dual.A x)) := by
  have hsub : F.A i ⊆ insert t (F.B a) := by
    apply Eq.subset
    symm
    apply eq_of_subset_of_card_le (insert_subset hm hE)
    rw [card_insert_of_notMem ht,F.B_size,F.cols.1]
  apply F.dual.mem_block.mpr
  intro r hr
  by_cases h : r = t
  · exact mem_insert.mpr (Or.inl h)
  apply mem_insert_of_mem
  have he : r ∉ F.B x := by
    intro hm'
    exact (F.mem_B.mp ((mem_insert.mp (hsub (hB hm'))).resolve_left h)) (mem_active.mp hr)
  exact mem_active.mpr (not_not.mp (mt F.mem_B.mpr he))

theorem dual_turn (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hx : ¬F.middle x) (hy : ¬F.middle (x+1)) : F.dual.middle x := by
  obtain ⟨U,hu,hx',hy'⟩ := F.edge_set x
  obtain ⟨t,g⟩ := F.two_only hn hs hu hx' hy' hx hy
  have ht : t ∉ F.B (x-1) := fun e => notMem_erase _ _ (g.left e)
  have ht' : t ∉ F.B (x+1) := fun e => notMem_erase _ _ (g.right e)
  have htx : t ∈ F.B x := by
    have he : F.B (x-1) ⊆ F.A x := by simpa using F.B_right (x-1)
    by_contra h
    have hi := g.fixed _ hx'
    have heq (e : Fin n) (he : F.B e ⊆ F.A x) (hn : t ∉ F.B e) :
        F.B e = (F.A x).erase t := by
      apply eq_of_subset_of_card_le
      · exact fun _ h => mem_erase.mpr ⟨fun e' => hn (e' ▸ h),he h⟩
      have := F.B_size e
      have := card_erase_add_one hi
      rw [F.cols.1] at this
      omega
    have he' := F.B_inj ((heq _ he ht).trans (heq _ (F.B_left x) h).symm)
    have e := congrArg (· + 1) he'
    rw [sub_add_cancel] at e
    exact (cyclic_step F.size x).1 e
  have htn : t ∉ F.dual.A x := fun e => F.mem_B.mp htx (mem_active.mp e)
  exact ⟨insert t (F.dual.A x),by rw [card_insert_of_notMem htn,F.dual.cols.1],
    F.dual_cover (F.B_left x) (by simpa using F.B_right (x-1)) ht (g.fixed _ hx'),
    F.dual.mem_block.mpr (subset_insert _ _),
    F.dual_cover (F.B_right x) (F.B_left (x+1)) ht' (g.fixed _ hy')⟩

theorem covered (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hs' : 2*(r+1-d+1) < n) (x : Fin n) :
    F.middle (x-1) ∨ F.middle x ∨ F.middle (x+1) := by
  by_contra! h
  obtain ⟨U,hu⟩ := F.dual_turn hn hs h.1 (by rw [sub_add_cancel];exact h.2.1)
  obtain ⟨V,hv⟩ := F.dual_turn hn hs h.2.1 h.2.2
  exact F.dual.no_adjacent hn hs' hu (V := V) (by rw [sub_add_cancel]; exact hv)

end Joint

end RankCompetition.NR01.Odd.Cubic
