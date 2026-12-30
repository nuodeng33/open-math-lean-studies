import KSFinalSbPrice

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

theorem basis_read {p : Quotes C} {j : Fin (N+1)}
    (hp : ∀ i, quote p (X i)=if i=j then 0 else 1) (i : Fin (N+1)) :
    quote p (rest X i)=N-(if i=j then 0 else 1:ℝ) := by
  have hh : quote p (∑ k,X k)=(N:ℝ) := by
    rw [map_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ j),hp]
    have hl : ∑ k∈Finset.univ.erase j, quote p (X k)=
        ∑ _k∈Finset.univ.erase j, (1:ℝ) :=
      Finset.sum_congr rfl fun k hk => (hp k).trans (ite_eq_right (Finset.mem_erase.mp hk).1)
    simp [hl]
  rw [← restore X i,map_add,hp] at hh
  exact eq_sub_of_add_eq hh

theorem Data.local_minimum (d : Data C X) (i : Fin (N+1)) :
    IsLeast {n | C (rest X i) n} N := by
  obtain ⟨p,hp⟩ := d.localQuote i
  refine ⟨d.localBuild i,?_⟩
  intro n h
  have hi := allowed p h
  rw [basis_read hp,ite_eq_left rfl,sub_zero] at hi
  exact_mod_cast hi

theorem Data.ok_iff (d : Data C X) (ε : ℝ) (p : Quotes C) (i : Fin (N+1)) :
    OK C X ε p i ↔ (N:ℝ)≤quote p (rest X i)+ε := by
  refine ⟨?_,fun h => ⟨N,d.localBuild i,h⟩⟩
  rintro ⟨n,hn,hh⟩
  exact (Nat.cast_le.mpr ((d.local_minimum i).2 hn)).trans hh

theorem Data.closed (d : Data C X) (ε : ℝ) (i : Fin (N+1)) :
    IsClosed {p | OK C X ε p i} := by
  simp only [d.ok_iff]
  exact isClosed_le continuous_const ((point _).add continuous_const)

theorem Data.deficit (d : Data C X) (p : Quotes C) (i : Fin (N+1)) :
    0≤1-quote p (X i) := by
  have h := allowed p (d.atom i)
  rw [Nat.cast_one] at h
  exact sub_nonneg.mpr h

end SurfaceBridge
end
end KSFinal
