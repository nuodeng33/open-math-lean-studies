import CutPeriod

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

variable {L : Type} [AddCommGroup L]
variable {O : AddSubgroup L} {a : ι → L} {w : L} {u : L →+ ℤ}
variable {π : L →+ H}

theorem reducedWeighted (hp : ∀ l, (2:ℤ) • π l = 0) (a : ι → L) (z : ι → ℤ) :
    π (weighted a z) = ∑ i ∈ oddIndices z, π (a i) := by
  rw [weighted,map_sum,oddIndices,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact parity (by simpa only [two_smul] using hp (a i)) _

theorem reducedEq (h : PeriodInput P t x O a w π u)
    {z : ι → ℤ} {b c : L} {k : ℤ} {n : ℕ}
    (he : weighted a z = b + k • w + (2:ℤ)^(n+1) • c) :
    ∑ i ∈ oddIndices z, π (a i) = π b + k • π w := by
  rw [←reducedWeighted h.modTwo,he,map_add,map_add,map_zsmul,map_zsmul,
      pow_succ,mul_smul,h.modTwo,smul_zero,add_zero]

theorem forbidAt (h : PeriodInput P t x O a w π u) (z : ι → ℤ) (hz : row x t z = 0) :
    ∀ i, (2:ℤ) ∣ z i := by
  obtain ⟨b,c,k,hb,_,he⟩ := h.compare _ _ hz
  have heq := reducedEq h he
  obtain ⟨d,rfl⟩ := periodEven h hb he
  rw [mul_comm,mul_smul,h.modTwo,smul_zero,add_zero] at heq
  have hs := minimalIndep h.shortest (s := oddIndices z) (heq.symm ▸
      (show π b ∈ O.map π from ⟨b,hb,rfl⟩))
  intro i
  have hi : i ∉ oddIndices z := by rw [hs]; simp
  simp [oddIndices] at hi
  omega

theorem compareAtZero (h : PeriodInput P t x O a w π u) :
    comparison (O.map π) (fun i => π (a i)) (π w) P x := by
  classical
  intro s hs
  let z : ι → ℤ := fun i => if i ∈ s then 1 else 0
  have hz : row x 0 z = 0 := by
    simpa [row,z,ite_smul,←Finset.sum_filter] using hs
  have hz' : oddIndices z = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [oddIndices,z,hi]
  obtain ⟨b,c,k,hb,hp,he⟩ := h.compare _ _ hz
  have ha := reducedEq h he
  rw [hz',parity (by simpa only [two_smul] using h.modTwo w : (2:ℕ) • π w = 0) k] at ha
  have hv : π b ∈ O.map π := ⟨b,hb,rfl⟩
  by_cases hk : k % 2 = 1
  · refine .inr ⟨hp (by omega),?_⟩
    rw [ite_eq_left hk] at ha
    rw [ha,show π w - (π b + π w) = -π b by abel]
    exact (O.map π).neg_mem hv
  · left
    rw [ite_eq_right hk,add_zero] at ha
    rwa [ha]

theorem capFromPeriod (h : PeriodInput P t x O a w π u) : Cap P t x :=
  ⟨h.chains,h.start,circuitOfMinimum h.shortest (compareAtZero h),forbidAt h⟩

end Dyad
