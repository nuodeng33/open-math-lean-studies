module

public import Spectra.Small

/-! Interior, identity and density statements in the original exact-degree coefficient space. -/
@[expose] public section

namespace MultiplicationBudget.Spectra
open Polynomial AlgebraicBoundary

def HasOpen (m r : ℕ) : Prop := (interior (exactOutputs m r)).Nonempty

theorem HasOpen.noIdentity {m r : ℕ} (h : HasOpen m r) : NoIdentity m r :=
  of_open isOpen_interior h interior_subset

theorem locus {m r : ℕ} (h : Universal m r) :
    exactOutputs m r = {v | v (Fin.last r) ≠ 0} := by
  refine Set.Subset.antisymm (fun _ hv => hv.1) ?_
  intro v hv
  obtain ⟨p,_,hp,eq⟩ := OneHole.realize v hv
  exact ⟨hv,p,m,le_rfl,h p hp,hp,eq⟩

theorem Universal.dense {m r : ℕ} (h : Universal m r) : DenseAt m r := by
  intro v hv
  exact subset_closure (by rw [locus h]; exact hv)

theorem Universal.hasOpen {m r : ℕ} (h : Universal m r) : HasOpen m r := by
  have op : IsOpen {v : Fin (r+1) → ℝ | v (Fin.last r) ≠ 0} :=
    isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const
  rw [HasOpen,locus h,op.interior_eq]
  exact ⟨fun _ => 1,one_ne_zero⟩

theorem hasOpen_32 : HasOpen 6 32 := by
  obtain ⟨U,op,ne,allU⟩ := Rank32.exact_degree_open_image .product20
  apply ne.mono
  apply interior_maximal _ op
  rw [exact_of_positive (by decide : 0 < 32)]
  intro v hv
  obtain ⟨w,rfl,deg,prog⟩ := allU v hv
  exact ⟨_,6,le_rfl,prog,deg,fun _ => rfl⟩

theorem empty_29_31 {r : ℕ} (hr : r=29 ∨ r=31) : exactOutputs 6 r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro v ⟨_,p,n,le,prog,deg,_⟩
  rcases hr with rfl|rfl
  · exact no_degree_29_at_most_six le inputs_degree_le_one prog deg
  · exact no_degree_31_at_most_six le inputs_degree_le_one prog deg

theorem degrees_of_identity_free {r : ℕ} (h : NoIdentity 6 r) :
    r ≤ 28 ∨ r = 30 ∨ r = 32 := by
  have hi : r ≤ 32 := six_greatest.2 h
  by_contra! hh
  have he := empty_29_31 (r:=r) (by omega)
  exact one_ne_zero (h 1 (by simp [he]))

theorem least_dense_30 : IsLeast {m | DenseAt m 30} 6 := by
  refine ⟨thirty.dense,?_⟩
  intro m h
  have le := (D_greatest m).2 (of_dense (r := 30) h)
  by_contra! hn
  have := D_mono (show m ≤ 5 by omega)
  rw [OneHole.D_five] at this
  omega

theorem dense_cost_seven {r : ℕ} (hr : r=29 ∨ r=31) (h : Universal 7 r) :
    IsLeast {m | DenseAt m r} 7 := by
  refine ⟨h.dense,?_⟩
  intro m hm
  by_contra! hn
  have h6 : DenseAt 6 r := fun v hv =>
    closure_mono (outputs_mono (by omega : m ≤ 6)) (hm v hv)
  have := degrees_of_identity_free (of_dense h6)
  omega

end MultiplicationBudget.Spectra
