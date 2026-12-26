module

public import RankCompetition.NR01.ShadowAntipodes

/-!
# Releasing the boundary coordinate at the middle vertex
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

variable {U : Finset (Fin r)} {p q : Fin r} {z w : Fin n}

/-- The two neighbors of a point in the polygon. -/
def sidesAt (x i j : Fin n) : Prop :=
  (i = x-1 ∧ j = x+1) ∨ (i = x+1 ∧ j = x-1)

theorem sides_other (h : sidesAt x i j) (ha : incidentAt a x) (hn : ¬ incidentAt a i) :
    incidentAt a j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ha with rfl|rfl
  · exact Or.inr rfl
  · exact (hn (Or.inl (add_sub_cancel_right _ _))).elim
  · exact (hn (Or.inr rfl)).elim
  exact Or.inl (add_sub_cancel_right _ _)

theorem middle_match (hc : Nat.Coprime 3 n) {u v : Fin n}
    (ht : F.Triple U a b u v z) (he : F.block U = {i-1,i,i+1}) : z = i := by
  have h1 : i ≠ i-1 := by
    intro e
    have h := congrArg (·+1) e
    rw [sub_add_cancel] at h
    exact (cyclic_step F.size _).1 h.symm
  have h2 : i-1 ≠ i+1 := by
    intro e
    have h := congrArg (·+1) e
    rw [sub_add_cancel] at h
    exact (cyclic_step F.size _).2 h
  have hp := F.middle_product ht
  rw [he,prod_insert (by simp [h1.symm,h2]),prod_insert
    (by simp [(cyclic_step F.size _).1]),prod_singleton] at hp
  have he' : root (i-1) * root (i+1) = (root i)^2 := by
    rw [← add_root,show i-1+(i+1) = i+i by abel,add_root,pow_two]
  apply root_inj _
  apply unit_cube_inj hc (is_root _) (is_root _)
  rw [← hp]
  linear_combination root i * he'

theorem antipodal_push (hc : Nat.Coprime 3 n) (hsize : 2*(d+1) < n)
    (hu : U.card = d+1) (he : F.block U = {i-1,i,i+1})
    (hx : x ∈ F.block U) (hxi : x ≠ i) (hxy : x ≠ y) (hd : sidesAt x i y) :
    ∃ t ∈ F.A x, ∃ z, F.Push U t x y ∧ F.Push U t i z ∧ root i + root z = 0 := by
  have hi : i ∈ F.block U := by rw [he];simp
  have hcard : 3 ≤ (F.block U).card := by
    have h1 : i ≠ i-1 := by
      intro e
      have h := congrArg (·+1) e
      rw [sub_add_cancel] at h
      exact (cyclic_step F.size _).1 h.symm
    have h2 : i-1 ≠ i+1 := by
      intro e
      have h := congrArg (·+1) e
      rw [sub_add_cancel] at h
      exact (cyclic_step F.size _).2 h
    rw [he]
    exact (card_eq_three.mpr ⟨i-1,i,i+1,h1.symm,h2,(cyclic_step F.size _).1,rfl⟩).ge
  obtain ⟨a,b,t,ha,g,ho⟩ := F.nonparallel hsize hu ⟨_,hi⟩
  obtain ⟨u,v,w,ht⟩ := F.triple hc g ho ha hcard
  have hm := F.middle_match hc ht he
  subst w
  have hu' : u ∈ F.block U := by rw [ht.covers];simp
  have hv' : v ∈ F.block U := by rw [ht.covers];simp
  have hia : ¬ incidentAt a i := fun e => ht.left (F.contact_unique g hu' hi ht.first e)
  have hib : ¬ incidentAt b i := fun e => ht.right (F.contact_unique g.swap hv' hi ht.second e)
  obtain ⟨z,hz⟩ := F.push_exists g hi
  have hp := (axial F.size hc g.diff (fun e => F.gate_disjoint g (Or.inl rfl) (Or.inr e))
    (fun e => F.gate_disjoint g (Or.inr e) (Or.inl rfl)) ho hia hib (F.push_det g hz)).1
  refine ⟨t,g.fixed _ hx,z,?_,hz,hp⟩
  have hx' := hx
  rw [ht.covers,mem_insert,mem_insert,mem_singleton] at hx'
  rcases hx' with rfl|rfl|rfl
  · exact F.push_side g hx ht.first (sides_other hd ht.first hia) hxy
  · exact F.push_side g.swap hx ht.second (sides_other hd ht.second hib) hxy
  exact (hxi rfl).elim

end Joint

end RankCompetition.NR01.Odd.Cubic
