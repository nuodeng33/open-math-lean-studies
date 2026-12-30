import KSFinalMsInvariant

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


def balanced (m : ℕ) (x : Tensors I n) :=
  ∀ t, x t≠0 → ∀ i, occurrences t i=m ∨ occurrences t i=m+2

theorem move_source (i j : I) (x : Tensors I n) (t : Index I n)
    (h : move i j x t≠0) :
    ∃ p : Fin n, t p=i ∧ x (Function.update t p j)≠0 := by
  by_contra hn
  apply h
  rw [move_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [put]
  split
  next ht => exact Classical.byContradiction fun hx => hn ⟨p,ht,hx⟩
  rfl

theorem opposing (u : I→ℚ) (i j : I) (x : Tensors I n) (t : Index I n)
    (h : fixed u x) (hx : move i j x t≠0) : move j i x t≠0 := by
  intro he
  apply hx
  rw [h i j,Pi.smul_apply,he,smul_zero]

theorem forced (u : I→ℚ) (i j : I) (hi : i≠j) (x : Tensors I n)
    (m : ℕ) (h : fixed u x) (hb : balanced m x)
    (t : Index I n) (hx : move i j x t≠0)
    (p : Fin n) (hp : t p=i) (hx' : x (Function.update t p j)≠0) :
    occurrences (Function.update t p j) i < occurrences (Function.update t p j) j := by
  obtain ⟨q,hq,hy⟩ := move_source j i x t (opposing u i j x t h hx)
  have a := occ_update t p i j hp i
  have b := occ_update t p i j hp j
  have c := occ_update t q j i hq i
  have d := occ_update t q j i hq j
  simp [delta,hi,hi.symm] at a b c d
  have ha := hb _ hx' i
  have hb' := hb _ hx' j
  have hc := hb _ hy i
  have hd := hb _ hy j
  omega

theorem mask_vanish (u : I→ℚ) (i j : I) (hi : i≠j) (x : Tensors I n)
    (m : ℕ) (h : fixed u x) (hb : balanced m x) :
    move j i (mask i j x)=0 ∧ move i j (x-mask i j x)=0 := by
  constructor
  · funext t
    change move j i (mask i j x) t=0
    by_contra he
    obtain ⟨p,hp,hy⟩ := move_source j i _ t he
    rw [move_mask] at he
    have hx : move j i x t≠0 := fun ht => he (by rw [ht];simp)
    rw [mask] at hy
    split at hy
    next hh => exact (not_lt.mpr hh) (forced u j i hi.symm x m h hb t hx _ hp hy)
    contradiction
  funext t
  change move i j (x-mask i j x) t=0
  by_contra he
  obtain ⟨p,hp,hy⟩ := move_source i j _ t he
  have hh : move i j (x-mask i j x) = move i j x - move i j (mask i j x) :=
    map_sub (linearTensor _) _ _
  rw [hh,Pi.sub_apply,move_mask] at he
  have hx : move i j x t≠0 := fun ht => he (by rw [ht];simp)
  rw [Pi.sub_apply,mask] at hy
  split at hy
  · rw [sub_self] at hy;contradiction
  next hl =>
    rw [sub_zero] at hy
    exact hl (forced u i j hi x m h hb t hx _ hp hy).le

theorem pair_sharp (u : I→ℚ) (i j : I) (x : Tensors I n)
    (m : ℕ) (h : fixed u x) (hb : balanced m x) :
    ∑ t, pairTerm t i j * x t ^2 = size (move i j x)+size (move j i x) := by
  by_cases hi : i=j
  · subst j
    rw [size,dot,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [pairTerm,sub_self,abs_zero,ite_eq_left rfl,diagonal]
    ring
  obtain ⟨ha,hc⟩ := mask_vanish u i j hi x m h hb
  have he : size (0 : Tensors I n)=0 := by simp [size,dot]
  rw [excess,ha,hc,he,zero_add,mul_zero,add_zero]
  simp only [pairTerm,ite_eq_right hi,add_zero,disparity]

end Mass
end
end KSFinal
