import FermatTatePeak

namespace FermatTate
noncomputable section

def triple5 (a v : Fin 4) : ℤ :=
   -delta5 (double5 a) v - delta5 (negate5 (double5 a)) v
   -delta5 a v - delta5 (negate5 a) v

theorem triple5_constant (a v : Fin 4) : triple5 a v = -1 := by
  revert a v
  decide

def Drop5 : Prop :=
  ∃ (a : Fin 6 → Fin 4) (e : Fin 6 → Bool),
    (5 ∣ ∑ k, (((a k).val:ℤ) + 1)) ∧
    (∀ v w, 12 ∣ (∑ k, transfer5 (e k) (a k) v) - ∑ k, transfer5 (e k) (a k) w) ∧
    (∃ v w, (∑ k, transfer5 (e k) (a k) v) ≠ ∑ k, transfer5 (e k) (a k) w)

def AtThirteen : Prop :=
  (∃ m : Fin 4 → ℚ, Rows m 1 (1/2)) ∨
  (∃ (a : Fin 6 → Fin 4) (s : Fin 6 → ℤ) (v w : Fin 4),
    (∑ k, s k * triple5 (a k) v) ≠ ∑ k, s k * triple5 (a k) w) ∨
  Drop5

theorem exclude_thirteen (h : AtThirteen) : False := by
  rcases h with ⟨m,hm⟩ | ⟨a,s,v,w,hne⟩ | ⟨a,e,hz,hi,hne⟩
  · have hle := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rows_min hm i)
    norm_num at hle
    linarith [hm.1]
  · simp [triple5_constant] at hne
  · exact six_by_five a e hz hi hne

end
end FermatTate
