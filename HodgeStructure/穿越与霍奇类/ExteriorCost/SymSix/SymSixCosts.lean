import SymSixPool

namespace SymCost
open Finset
open scoped Classical

variable {r D k : ℕ} {w : Common 6 3 r D k}

theorem part_size (w : Common 6 3 r D k) :
    #(population w Central)+#(population w Spike)+#(population w Residual) ≤ 2*D := by
  have he : Disjoint (population w Central) (population w Spike) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      single_noncentral (mem_population.mp h₂).1 (mem_population.mp h₁)
  have hf : Disjoint (population w Central ∪ population w Spike) (population w Residual) := by
    apply disjoint_left.mpr
    intro i ha hb
    have hr := mem_population.mp hb
    rcases mem_union.mp ha with h|h
    · exact hr.1 (mem_population.mp h)
    · exact hr.2 (mem_population.mp h).1
  rw [← card_union_of_disjoint he,← card_union_of_disjoint hf]
  simpa only [Fintype.card_fin] using
    card_le_univ (population w Central ∪ population w Spike ∪ population w Residual)

theorem by_parts (w : Common 6 3 r D k) (f : Fin (2*D) → ℚ)
    (a b c : ℚ) (ha : ∀ j, Central (w.row j) → f j ≤ a)
    (hb : ∀ j, Spike (w.row j) → f j ≤ b)
    (hc : ∀ j, Residual (w.row j) → f j ≤ c)
    (hd : ∀ j, Plain (w.row j) → f j ≤ 0) :
    ∑ i, f i ≤ #(population w Central)*a+#(population w Spike)*b+#(population w Residual)*c := by
  have he (i : Fin (2*D)) :
      f i ≤ (if Central (w.row i) then a else 0) +
        (if Spike (w.row i) then b else 0) + (if Residual (w.row i) then c else 0) := by
    by_cases hs : Single (w.row i)
    · have hn := single_noncentral hs
      by_cases hp : Plain (w.row i)
      · simpa [hn,Spike,Residual,hs,hp] using hd i hp
      · simpa [hn,Spike,Residual,hs,hp] using hb i ⟨hs,hp⟩
    · by_cases hh : Central (w.row i)
      · simpa [hh,Spike,Residual,hs] using ha i hh
      · simpa [hh,Spike,Residual,hs] using hc i ⟨hh,hs⟩
  have hu := sum_le_sum (s:=univ) (fun i _ => he i)
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hu
  exact hu

theorem summed_charge (w : Common 6 3 r D k) :
    ∑ i, sweep (w.active i) (w.row i) = 120*(r:ℚ) := by
  rw [all_charge w,show Nat.choose 6 3=20 by decide]
  norm_num
  ring

theorem basic_charge (w : Common 6 3 r D k) :
    120*r ≤ #(population w Central)*24+#(population w Spike)*20+#(population w Residual)*20 := by
  have h := by_parts w (fun i => sweep (w.active i) (w.row i)) 24 20 20
    (fun j _ => (row_capacity (w.sub j) _ (w.bound j)).1)
    (fun j h => (one_limit (w.sub j) (w.bound j) h.1).1)
    (fun j h => noncentral_bound (w.sub j) (w.bound j) h.1)
    (fun j h => (constant_zero (w.sub j) h).le)
  rw [summed_charge] at h
  exact_mod_cast h

theorem little_charge (hw : Uniform w) (hh : #(population w Residual)≤32) :
    120*r ≤ #(population w Central)*24+#(population w Spike)*20+#(population w Residual)*16 := by
  have h := by_parts w (fun i => sweep (w.active i) (w.row i)) 24 20 16
    (fun j _ => (row_capacity (w.sub j) _ (w.bound j)).1)
    (fun j h => (one_limit (w.sub j) (w.bound j) h.1).1)
    (fun j h => residual_charge (w.sub j) (w.bound j) h
      (residual_orbit hw (mem_population.mpr h)) (card_image_le.trans hh))
    (fun j h => (constant_zero (w.sub j) h).le)
  rw [summed_charge] at h
  exact_mod_cast h

theorem grade_charge (w : Common 6 3 r D k) :
    360*r ≤ 80*k + (#(population w Central)*32+#(population w Spike)*20+#(population w Residual)*32) := by
  have h := by_parts w (fun i => 3*sweep (w.active i) (w.row i)-4*(#(w.active i):ℚ)) 32 20 32
    (fun j _ => by linarith only [(row_capacity (w.sub j) _ (w.bound j)).2])
    (fun j h => by linarith only [(one_limit (w.sub j) (w.bound j) h.1).2])
    (fun j _ => by linarith only [(row_capacity (w.sub j) _ (w.bound j)).2])
    (fun j h => by
      rw [constant_zero (w.sub j) h]
      linarith only [Nat.cast_nonneg (α:=ℚ) #(w.active j)])
  rw [sum_sub_distrib,← mul_sum,← mul_sum,summed_charge w,← Nat.cast_sum] at h
  have hu : ((∑ j,#(w.active j):ℕ):ℚ) ≤ 20*(k:ℚ) := by
    have hi := total_uses w
    rw [show Nat.choose 6 3=20 by decide] at hi
    exact_mod_cast hi
  have hc : 360*(r:ℚ) ≤ 80*k +
      ((#(population w Central):ℚ)*32+#(population w Spike)*20+#(population w Residual)*32) :=
    by linarith only [h,hu]
  exact_mod_cast hc

end SymCost
