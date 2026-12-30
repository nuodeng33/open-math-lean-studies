import GlyphColumns

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {M : List (I → ℤ)} {B H K : ℤ} {t : I → ℤ}

def shifted (B : ℤ) (M : List (I → ℤ)) := M.map (fun a i => a i + B)

theorem shiftBalance (B : ℤ) (M : List (I → ℤ)) (t : I → ℤ) :
    balanced (shifted B M) t ↔ balanced M t := by
  have eq (a : I → ℤ) (ht : ∑ i, t i = 0) :
      dot (fun i => a i+B) t = dot a t := by
    simp only [dot, add_mul,sum_add_distrib,← Finset.mul_sum,ht,mul_zero,add_zero]
  constructor
  · rintro ⟨h,hz⟩
    refine ⟨h,?_⟩
    intro a ha
    rw [← eq a h]
    exact hz _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · rintro ⟨h,hz⟩
    refine ⟨h,?_⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    rw [eq a h, hz a ha]

theorem boundedRows (M : List (I → ℤ)) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ a ∈ M, ∀ i, |a i| ≤ B := by
  induction M with
  | nil => exact ⟨0,le_refl _,by simp⟩
  | cons a M ih =>
    obtain ⟨B,hb,h⟩ := ih
    obtain ⟨A,hA⟩ := Finite.bddAbove_range (fun i => |a i|)
    refine ⟨max A B,by omega,?_⟩
    intro b he i
    rcases List.mem_cons.mp he with rfl|hm
    · exact le_trans (hA ⟨i,rfl⟩) (le_max_left _ _)
    · exact le_trans (h b hm i) (le_max_right _ _)

theorem affNormalization (hm : loopless M) :
    ∃ (N : List (I → ℤ)) (B : ℤ), 0 ≤ B ∧ digits N B ∧
      ∀ s, dependent M s ↔ Dep N s := by
  obtain ⟨N,hn⟩ := affineColumns hm
  obtain ⟨A,ha,hA⟩ := boundedRows N
  refine ⟨shifted A N,2*A,by omega,?_,?_⟩
  · intro b hb i
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have h := abs_le.mp (hA a ha i)
    dsimp
    omega
  · intro s
    rw [hn]
    simp only [Dep,shiftBalance]

theorem allSupports {A : ℤ} (ha : 1 ≤ A) (hm : loopless M) :
    ∃ (m : I → ℤ) (C : ℤ), (∀ i, 1 ≤ m i) ∧ 0 < C ∧
      ∀ s : Set I, (dependent M s → Arises m s C) ∧
        (Arises m s (A*C) → dependent M s) := by
  obtain ⟨N,B,hb,hn,h⟩ := affNormalization hm
  obtain ⟨m,C,hp,hc,hf⟩ := amplified ha hb hn
  exact ⟨m,C,hp,hc,fun s => by rw [h]; exact hf s⟩

end
end FiniteHodge
