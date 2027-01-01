import FermatWordUnits

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def gain (P : (I → ℝ) → ℝ) (V : I → J → ℤ) (S : Finset (J → ℝ)) (z : I → ℝ) : ℝ :=
  (∑ t ∈ S, P (z + ray V t)) - S.card * P z

theorem high_side {D q : ℕ} [NeZero D] [NeZero q] (hq : q ∣ D)
    (V : I → J → ℤ) (c : I → ℚ) (hc : ∀ i, (c i).den ∣ q)
    (S : Finset (J → ℝ)) (b : I → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hS : ∀ z, ∃ t ∈ S, ρ < peak b (chart V c z + ray V t))
    (y : J → ℝ) (L : ℕ) :
    (D.totient : ℝ) * ρ^L ≤
      ∑ u : (ZMod D)ˣ, ∑ t ∈ S,
        (q.totient : ℝ) * peak b (times D (chart V c y) u + ray V t)^L := by
  rw [← unit_mass D q hq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  split
  · next hu =>
      obtain ⟨t,ht,hh⟩ := hS (mult D u • y)
      rw [← unit_chart hq u hu V c hc y t b] at hh
      exact le_trans (pow_le_pow_left₀ hρ hh.le L)
        (Finset.single_le_sum (f := fun t => peak b (times D (chart V c y) u + ray V t)^L)
            (fun _ _ => pow_nonneg (peak_range _ _).1 L) ht)
  · exact Finset.sum_nonneg (fun _ _ => pow_nonneg (peak_range _ _).1 L)

theorem common_den (c : I → ℚ) : ∃ q : ℕ, 0 < q ∧ ∀ i, (c i).den ∣ q := by
  refine ⟨∏ i, (c i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _), ?_⟩
  intro i
  exact Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ _)

theorem obstacle (V : I → J → ℤ) (c : I → ℚ) (b : ℝ)
    (y : J → ℝ) (hy : ¬ConstantAge b (chart V c y)) :
    ∃ (P : (I → ℝ) → ℝ) (S : Finset (J → ℝ)) (ε : ℝ) (q : ℕ),
      Waves (fun z => (P z : ℂ)) ∧ 0 < ε ∧ 0 < q ∧
      ∀ {d : ℕ} [NeZero d] (a : I → ZMod d), Balanced a b →
        ∀ z, point a = chart V c z →
        ∀ {D : ℕ} [NeZero D], d ∣ D → q ∣ D →
         ε * D.totient ≤ ∑ u : (ZMod D)ˣ, gain P V S (times D (point a) u) := by
  obtain ⟨q,hq,hc⟩ := common_den c
  let _ : NeZero q := ⟨hq.ne'⟩
  let w := chart V c y
  obtain ⟨r,hr,hr',hsmall⟩ := peak_gap b w hy
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hr'
  obtain ⟨S,hS⟩ := cover V c y ρ hρ'
  obtain ⟨L,hL⟩ := amplification r ρ (q.totient * (S.card : ℝ)) hr hρ
  let P := fun x => (q.totient : ℝ) * peak w x ^ L
  refine ⟨P,S,ρ^L - q.totient * (S.card:ℝ) * r^L,q,?_,sub_pos.mpr hL,hq,?_⟩
  · simp only [P,Complex.ofReal_mul]
    exact (waves_const _).mul (peak_poly w L)
  intro d _ a ha z hz D _ hd hqD
  have h1 := high_side hqD V c hc S w ρ (hr.trans hρ.le) hS z L
  rw [← hz] at h1
  have h2 : (∑ u : (ZMod D)ˣ, (S.card:ℝ) * P (times D (point a) u)) ≤
      D.totient * ((q.totient:ℝ) * S.card * r^L) := by
    have hu (u : (ZMod D)ˣ) := hsmall _ (ha _ ((ZMod.val_coe_unit_coprime u).of_dvd_right hd))
    have hle (u : (ZMod D)ˣ) : S.card * P (times D (point a) u) ≤
        (q.totient:ℝ) * S.card * r^L := by
      rw [mul_comm (q.totient:ℝ),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (peak_range _ _).1 (hu u) L)
        (Nat.cast_nonneg _)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hle u)
    simpa only [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
      using hh
  unfold gain
  rw [Finset.sum_sub_distrib,sub_mul,mul_comm _ (D.totient:ℝ),
      mul_comm _ (D.totient:ℝ)]
  exact sub_le_sub h1 h2

end
end FermatWord
