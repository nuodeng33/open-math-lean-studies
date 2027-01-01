import FermatTateSignal

namespace FermatTate
noncomputable section

def Weight (m : Fin 6 → ℚ) : ℚ := ∑ i, m i

theorem six_upper {m : Fin 6 → ℚ} {a : ℚ} (h : ∀ i, m i ≤ a) :
    Weight m ≤ 6*a := by
  have h' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa [Weight] using h'

theorem cap_attained {m : Fin 6 → ℚ} {a : ℚ} (h : ∀ i, m i ≤ a)
    (e : 6*a ≤ Weight m) : ∀ i, m i = a := by
  have h' := le_antisymm (six_upper h) e
  exact fun i => (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
    (fun j _ => h j)).mp (by simpa [Weight] using h') i (Finset.mem_univ _)

theorem one_defect {m : Fin 6 → ℚ} (h : ∀ i, m i ≤ 2/11)
    (e : 1 ≤ Weight m) (i : Fin 6) :
    1/11 ≤ m i ∧ (m i ≤ 1/11 → ∀ j, j ≠ i → m j = 2/11) := by
  let s := Finset.univ.erase i
  have hs : s.card = 5 := by simp [s]
  have hc : (∑ _∈ s, (2/11 : ℚ)) = 10/11 := by norm_num [hs]
  change 1 ≤ ∑ i, m i at e
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
  have hm : (∑ j∈ s, m j) ≤ 10/11 := by
    rw [←hc]
    exact Finset.sum_le_sum (fun j _ => h j)
  change 1 ≤ m i + ∑ j ∈ s, m j at e
  refine ⟨by linarith,?_⟩
  intro hi j hn
  apply (Finset.sum_eq_sum_iff_of_le (s:=s) (fun k _ => h k)).mp
    (by rw [hc]; linarith) j
  simp [s,hn]

theorem forced_half {M : Type} [AddCommGroup M]
    (m : Fin 6 → ℚ) (h : ∀ i, m i ≤ 2/11) (e : 1 ≤ Weight m)
    (x : Fin 6 → M) (a : M) (ha : a+a=0)
    (h0 : ∑ i, x i = 0) (hx : ∀ i, x i ≠ a → m i ≤ 1/11) :
    ∀ i, x i = a := by
  intro i
  by_contra hn
  have hh := (one_defect h e i).2 (hx i hn)
  have e1 : (∑ k ∈ Finset.univ.erase i, x k) =
      ∑ _ ∈ Finset.univ.erase i, a := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    by_contra hc
    linarith [hx k hc, hh k (Finset.mem_erase.mp hk).1]
  have h5 : (5:ℕ) • a = a := by
    rw [show (5:ℕ) = 2+2+1 from rfl,add_nsmul,add_nsmul,two_nsmul,
      ha,one_nsmul,zero_add,zero_add]
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),e1,Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h0
  change x i + (5:ℕ) • a = 0 at h0
  rw [h5] at h0
  exact hn (add_right_cancel (h0.trans ha.symm))


def AtTwentyThree (m : Fin 6 → ℚ) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (x : Fin 6 → M) (a : M)
    (y : Fin 6 → ℚ), a+a=0 ∧ (∑ i, x i) = 0 ∧
    (∀ i, x i ≠ a → m i ≤ 1/11) ∧
    (∀ i, |y i| ≤ m i) ∧
    (∀ i, x i = a → 2/33 < m i → ∃ n : ℤ, 22*y i = 4*n) ∧
    Integral (∑ i, y i) ∧ (∑ i, y i) ≠ 0

theorem exclude_twenty_three {m : Fin 6 → ℚ}
    (h : ∀ i, m i ≤ 2/11) (e : 1 ≤ Weight m) (d : AtTwentyThree m) :
    False := by
  obtain ⟨M,inst,x,a,y,ha,h0,hx,hy,h4,⟨z,hz⟩,hn⟩ := d
  have hf := forced_half m h e x a ha h0 hx
  have hdiv (i) := h4 i (hf i) (by linarith [(one_defect h e i).1])
  choose n he using hdiv
  have E : (22:ℤ)*z = 4*∑ i, n i := by
    have eq : 22*(z:ℚ) = 4*∑ i, (n i : ℚ) := by
      rw [←hz,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => he i)
    exact_mod_cast eq
  have A : |(z:ℚ)| ≤ 6*(2/11:ℚ) := by
    rw [←hz]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact six_upper (m:=fun i => |y i|) (fun i => (hy i).trans (h i))
  have H : |(z:ℚ)| < 2 := by linarith
  have hh : |z| < 2 := by exact_mod_cast H
  rw [abs_lt] at hh
  rw [hz] at hn
  have hne : z ≠ 0 := by exact_mod_cast hn
  omega

end
end FermatTate
