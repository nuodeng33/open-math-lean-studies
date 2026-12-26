module

public import RankCompetition.NR01.ShadowDiameter

/-!
# A centered triple and its terminal label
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

structure Center (U : Finset (Fin r)) (i : Fin n) : Prop where
  size : U.card = d+1
  prev : i-1 ∈ F.block U
  here : i ∈ F.block U
  next : i+1 ∈ F.block U

def Mark (i : Fin n) (p : Fin r) : Prop := p ∉ F.A i ∧ F.Center (insert p (F.A i)) i

theorem gate_center (hn : 35 ≤ n) (hs : 2*(d+1) < n) (h : F.Center U i) :
    ∃ a t, i = a+1+1 ∧ F.Gate U t a (a+1+1+1) ∧ a ∉ F.block U ∧
      a+1+1+1+1 ∉ F.block U ∧ F.block U = {i-1,i,i+1} := by
  obtain ⟨a,b,hr⟩ := stretch_exists F.size (lt_of_le_of_lt (F.card_block h.size) (by omega))
    h.here h.next
  rcases F.run_shapes hn hs h.size hr with ⟨rfl,he⟩|⟨rfl,he⟩
  · have hi := h.here
    rw [he,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact (hr.before (by simpa using h.prev)).elim
    exact (hr.after h.next).elim
  have hi := h.here
  rw [he,mem_insert,mem_insert,mem_singleton] at hi
  have heq : i = a+1+1 := by
    rcases hi with rfl|e|rfl
    · exact (hr.before (by simpa using h.prev)).elim
    · exact e
    exact (hr.after h.next).elim
  obtain ⟨t,g⟩ := F.closing h.size hr
  refine ⟨a,t,heq,g,hr.before,hr.after,?_⟩
  rw [heq,add_sub_cancel_right,he]

theorem no_adjacent (hn : 35 ≤ n) (hs : 2*(d+1) < n) (h : F.Center U i)
    (h' : F.Center V (i+1)) : False := by
  have hV := h'.prev
  rw [add_sub_cancel_right] at hV
  have he := F.two_common h.size h'.size h.here hV h.next h'.here (cyclic_step F.size i).1.symm
  obtain ⟨a,_,rfl,_,_,ha,_⟩ := F.gate_center hn hs h
  subst V
  exact ha h'.next

theorem center_push (hn : 35 ≤ n) (hs : 2*(d+1) < n) (h : F.Center U i)
    (hx : x ∈ F.block U) (hxi : x ≠ i) (hxy : x ≠ y) (hd : sidesAt x i y) :
    ∃ t ∈ F.A x, ∃ z, F.Push U t x y ∧ F.Push U t i z ∧ root i + root z = 0 := by
  obtain ⟨a,t,rfl,g,_,_,he⟩ := F.gate_center hn hs h
  obtain ⟨z,hz⟩ := F.push_exists g h.here
  refine ⟨t,g.fixed _ hx,z,?_,hz,F.axis_midpoint g hz⟩
  have hx' := hx
  rw [he,add_sub_cancel_right,mem_insert,mem_insert,mem_singleton] at hx'
  rcases hx' with rfl|rfl|rfl
  · have ha : incidentAt a (a+1) := Or.inr rfl
    have nh : ¬incidentAt a (a+1+1) := fun e =>
      hxi (F.contact_unique g hx h.here ha e)
    exact F.push_side g hx ha (sides_other hd ha nh) hxy
  · exact (hxi rfl).elim
  have ha : incidentAt (a+1+1+1) (a+1+1+1) := Or.inl rfl
  have nh : ¬incidentAt (a+1+1+1) (a+1+1) :=
    fun e => hxi (F.contact_unique g.swap hx h.here ha e)
  exact F.push_side g.swap hx ha (sides_other hd ha nh) hxy

theorem gain (hn : 35 ≤ n) (hs : 2*(d+1) < n) (h : F.Mark i p) :
    ∃ j, root i + root j = 0 ∧ F.H i p < F.H j p := by
  obtain ⟨a,t,e,g,_,_,_⟩ := F.gate_center hn hs h.2
  subst i
  obtain ⟨j,hj⟩ := F.push_exists g h.2.here
  exact ⟨j,F.axis_midpoint g hj,F.strict_midpoint hn g hj h.1 (mem_insert_self _ _)⟩

end Joint

end RankCompetition.NR01.Odd.Cubic
