import SevenRadiiRounding
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

/-- The common denominator for the actual intercept. -/
def shift0Den (j : ℕ) : ℕ := qd^(e j)*B^2
/-- The actual lower powers, with the original filtered binomial indices. -/
def shift0Rows (j : ℕ) : List ℕ := (List.range (D j+1)).filter (fun l=>j/2<l)
def shift0Term (m j l : ℕ) : ℕ := Nat.choose l (j/2)*m^(l-j/2)*qd^(e j-(l-j/2))*B^2
def shift0Tail (n m j : ℕ) : ℕ :=
  (e j-1)*Nat.choose (D j+2) (j/2)*m^(e j)*(if j%2=0 then B^2 else (A*n)^2)

private theorem fold_add_to_sum (L : List ℕ) (f : ℕ→ℕ) (a : ℕ) :
    L.foldl (fun acc l=>acc+f l) a = a+(L.map f).sum := by
  induction L generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

private theorem scaled_cast_sum (L : List ℕ) (f : ℕ→ℕ) (d : ℝ) :
    ((L.map f).sum:ℝ)/d = (L.map (fun l=>(f l:ℝ)/d)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]

private theorem shift0_index_le (j l : ℕ) (hl : l ∈ shift0Rows j) : l-j/2≤e j := by
  unfold shift0Rows at hl
  have hh := (List.mem_filter.mp hl).1
  have h := List.mem_range.mp hh
  unfold e
  omega

private theorem shift0_term_real (m j l : ℕ) (hl : l∈shift0Rows j) :
    (shift0Term m j l:ℝ)/shift0Den j = (Nat.choose l (j/2):ℝ)*((m:ℝ)/qd)^(l-j/2) := by
  unfold shift0Term shift0Den
  push_cast
  rw [div_pow]
  have hqd : (qd:ℝ)≠0 := by norm_num [qd]
  have hB : (B:ℝ)≠0 := by norm_num [B]
  have hb := shift0_index_le j l hl
  have he' : e j-(l-j/2)+(l-j/2)=e j := Nat.sub_add_cancel hb
  rw [← he',pow_add]
  field_simp
  rw [show e j - (l-j/2) + (l-j/2) - (l-j/2) = e j - (l-j/2) by omega]

private theorem shift0_tail_real (n m j : ℕ) :
    (shift0Tail n m j:ℝ)/shift0Den j =
      ((e j-1:ℕ):ℝ)*(Nat.choose (D j+2) (j/2):ℝ)*((m:ℝ)/qd)^(e j)*
        (if j%2=0 then 1 else ((A:ℝ)*n/B)^2) := by
  unfold shift0Tail shift0Den
  by_cases hj : j%2=0 <;> simp only [hj,ite_true,ite_false] <;> push_cast <;> simp only [div_pow]
  all_goals
    have hqd : (qd:ℝ)≠0 := by norm_num [qd]
    have hB : (B:ℝ)≠0 := by norm_num [B]
    field_simp

def analyticShift0 (n m j : ℕ) : ℝ :=
  ((shift0Rows j).map (fun l => (Nat.choose l (j/2):ℝ)*((m:ℝ)/qd)^(l-j/2))).sum +
  ((e j-1:ℕ):ℝ)*(Nat.choose (D j+2) (j/2):ℝ)*((m:ℝ)/qd)^(e j)*
  (if j%2=0 then 1 else ((A:ℝ)*n/B)^2)

/-- No sampling or approximation of the shift: the exact rational intercept
at the published upper t,q endpoints is bounded by the rounded integer. -/
theorem shift0_upper (n m j : ℕ) : analyticShift0 n m j ≤ scaleNat U (shift0 n m j) := by
  have hd : 0<shift0Den j := Nat.mul_pos (Nat.pow_pos (by decide +kernel)) (Nat.pow_pos (by decide +kernel))
  have hu : (U:ℝ)≠0 := by norm_num [U]
  let total : ℕ := ((shift0Rows j).map (shift0Term m j)).sum + shift0Tail n m j
  have hdef : shift0 n m j = ceilDiv (U*total) (shift0Den j) := by
    unfold shift0 total shift0Rows shift0Term shift0Tail shift0Den
    dsimp only
    rw [fold_add_to_sum]
    simp only [Nat.zero_add]
  have hadd := div_le_div_of_nonneg_right (ceil_div_upper (U*total) (shift0Den j) hd) (Nat.cast_nonneg U)
  rw [hdef]
  apply le_trans _ hadd
  apply le_of_eq
  have hscale : ((U*total:ℕ):ℝ)/(shift0Den j:ℝ)/U = (total:ℝ)/shift0Den j := by push_cast; field_simp
  rw [hscale]
  unfold total analyticShift0
  rw [Nat.cast_add, add_div, scaled_cast_sum, shift0_tail_real]
  congr 1
  congr 1
  apply List.map_congr_left
  intro l hl
  exact (shift0_term_real m j l hl).symm

#print axioms shift0_upper
end
end ChapterSixVolume
