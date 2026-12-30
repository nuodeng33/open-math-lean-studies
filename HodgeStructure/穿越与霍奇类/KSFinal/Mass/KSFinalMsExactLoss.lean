import KSFinalMsCountLoss

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem leakage_exact (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (m l : ℕ) (hn : n=Fintype.card I*m+2*l) (hb : balanced m x) :
    leakage u k m x=((Fintype.card I-l:ℕ):ℚ)*m*((m:ℚ)-1)*size x := by
  have he (p q : Fin n) : (if p=q then 0 else leakagePair u k p q m x) =
      ∑ t, ∑ i, (if p=q then 0 else if t p=i ∧ t q=i ∧ occurrences t i=m then x t^2 else 0) := by
    by_cases h : p=q
    · simp [h]
    simp only [ite_eq_right h]
    exact leak_reduce u hu p q h k m x hb
  simp only [leakage,he]
  rw [swap_blocks,size,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [fun i => pair_count_if t i m (x t ^2),← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul]
  by_cases hz : x t=0
  · simp [hz]
  rw [count_low m l hn t (hb t hz)]
  ring

theorem forced_output (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (hx : x≠0) (m l : ℕ) (hn : n=Fintype.card I*m+2*l)
    (hb : balanced m x) (hm : 1<m) (hl : l<Fintype.card I) :
    ∃ p q : Fin n, p≠q ∧ ∃ t∈fibre p q k, deficient m k t ∧ contract u p q x t≠0 := by
  have hp : 0<size x := lt_of_le_of_ne (size_nonneg x) (fun he => hx (size_zero x he.symm))
  have h1 : 0<Fintype.card I-l := by omega
  have h2 : 0<(m:ℚ)-1 := sub_pos.mpr (by exact_mod_cast hm)
  have hh : 0<leakage u k m x := by
    rw [leakage_exact u hu k x m l hn hb]
    positivity
  by_contra hv
  apply hh.ne'
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  split
  · rfl
  next he =>
    rw [leakagePair]
    apply Finset.sum_eq_zero
    intro t ht
    split
    next hd =>
      have hz : contract u p q x t=0 :=
        Classical.byContradiction fun hz => hv ⟨p,q,he,t,ht,hd,hz⟩
      rw [hz,zero_pow (by decide : 2≠0)]
    rfl

theorem twenty_one
    (hi : Fintype.card I=21) (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I 65) (h : fixed u x) (hb : balanced 3 x) :
    cost u k x=180*size x ∧ leakage u k 3 x=120*size x := by
  have hn : 65=Fintype.card I*3+2*1 := by omega
  rw [equal_cost u hu k x h 3 1 hn hb,leakage_exact u hu k x 3 1 hn hb,hi]
  norm_num [floorTerm]

end Mass
end
end KSFinal
