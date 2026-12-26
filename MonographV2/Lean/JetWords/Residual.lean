import JetWords.Rows
namespace JetWords
noncomputable section

variable {m : Layout}

def errorVector (a : X m → ℤ) (i : X m) (num den : ℤ) (j : X m) : ℤ :=
  den * a j - (if j = i then num else 0)

theorem errorWord (a : X m → ℤ) (i : X m) (num den : ℤ) :
    word places Fin.val (errorVector a i num den) =
      den * word places Fin.val a - num * singleton i.val := by
  unfold errorVector
  rw [word_sub,word_scale,single_eq]

theorem errorDot (a : X m → ℤ) (i : X m) (num den : ℤ) (v : X m → ℝ) :
    dot (errorVector a i num den) v = den * dot a v - num*v i := by
  unfold errorVector
  rw [dot_entry_sub,dot_entry_scale]
  simp [dot,ite_mul]

theorem row_estimate (hm : m.valid = true) {v : X m → ℝ} {u : Fin m.k → ℝ}
    (hv : UnitBox v) (hu : UnitBox u) {r : Row} {z : ℝ} (hr : r.Valid v u z)
    (i : X m) {num den : ℤ} (hp : 0 < num) (hd : 0 < den)
    (hrm : den*r.weight*limit + num < 2^bias) :
    |(den:ℝ) * (scale*z) - (num:ℝ)*v i| ≤ (rowBound m r i.val num den : ℝ) := by
  obtain ⟨x,rc,ra,rq,la,lq,e⟩ := hr
  have mult {s : ℤ} (hs : |s| ≤ r.weight*limit) :
      |den*s| ≤ den*r.weight*limit := by
    rw [abs_mul,abs_of_pos hd,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hd.le
  have ha (j : X m) : |errorVector x.a i num den j| < room := by
    have ht : |if j = i then num else 0| ≤ num := by
      split
      · exact (abs_of_pos hp).le
      · rw [abs_zero];exact hp.le
    unfold errorVector
    exact (abs_sub _ _).trans_lt ((add_le_add (mult (la j)) ht).trans_lt hrm)
  have hq (j : Y m) : |den*x.q j| < room :=
    (mult (lq j)).trans_lt ((lt_add_of_pos_right _ hp).trans hrm)
  have he : rowBound m r i.val num den =
      |den*x.c| + mass (errorVector x.a i num den) + mass (fun j => den*x.q j) := by
    rw [rowBound,rc,ra,rq,short_eq,long_eq]
    dsimp only [Jet.encode]
    rw [← errorWord, ← word_scale den,
      total_exact Fin.val_injective (short_card hm) _ ha,
      total_exact (inject_slot m) (long_card hm) _ hq]
  have eq : (den:ℝ) * (scale*z) - (num:ℝ)*v i =
      ((den*x.c:ℤ):ℝ) + dot (errorVector x.a i num den) v +
        dot (fun j => den*x.q j) (features v u) := by
    rw [← e, Jet.value, errorDot, dot_entry_scale, Int.cast_mul]
    ring
  rw [eq,he,Int.cast_add,Int.cast_add,Int.cast_abs]
  have h := (abs_add_le ((den*x.c:ℤ):ℝ) _).trans (add_le_add le_rfl (dot_bound hv (errorVector x.a i num den)))
  exact (abs_add_le _ _).trans (add_le_add h
    (dot_bound (features_unit hv hu) (fun j => den*x.q j)))

end
end JetWords
