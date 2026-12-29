import HalfLower

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {S : B → Set (V ι)}

theorem cover {j : ℕ} {r : ℝ} {T : Finset B} (ht : T.Nonempty) (hcard : T.card ≤ j)
    (h : ∀ s : Finset ι, ∃ b ∈ T, ∃ z ∈ S b, dist (bits s) z ≤ r) :
    W S (cube ι) j ≤ r := by
  refine (W_le_menuErr S compact inhabited T ht hcard).trans ?_
  rw [menuErr_le_iff S inhabited T ht _ compact]
  rintro _ ⟨s,rfl⟩
  obtain ⟨b,hb,z,hz,hd⟩ := h s
  refine (Finset.inf'_le (f := fun b => strategyErr S b (bits s)) hb).trans ?_
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem hz).trans hd

omit [Fintype ι] in
theorem zeroOrOne (s : Finset ι) (i : ι) : bits s i = 0 ∨ bits s i = 1 := by
  by_cases e : i ∈ s <;> simp [bits,e]

def mid (ι : Type) : V ι := fun _ => 1/2

theorem midpoint (s : Finset ι) : dist (bits s) (mid ι) ≤ 1/2 := by
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1/2)).mpr
  intro i
  rw [dist_eq_norm]
  rcases zeroOrOne s i with e|e <;> rw [e] <;> unfold mid
  · simp
  · rw [show (1:ℂ) - 1 / 2 = 1 / 2 by norm_num]
    simp

theorem half {b : B} (h : mid ι ∈ S b) : W S (cube ι) 1 ≤ 1/2 := by
  apply cover (singleton_nonempty b) (by simp)
  intro s
  exact ⟨b,mem_singleton_self _,_,h,midpoint s⟩

theorem entire {b : B} (h : cube ι ⊆ S b) : W S (cube ι) 1 = 0 := by
  refine le_antisymm ?_ (le_csInf (by
    have : Nonempty B := ⟨b⟩
    exact W_set_nonempty S _ le_rfl) ?_)
  · apply cover (singleton_nonempty b) (by simp)
    exact fun s => ⟨b,mem_singleton_self b,_,h (Set.mem_range_self s),(dist_self _).le⟩
  · rintro _ ⟨T,hT,-,rfl⟩
    exact menuErr_nonneg S compact inhabited _ _

end HalfTest
