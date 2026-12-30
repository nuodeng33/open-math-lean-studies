import OrbitSigns.Correction

namespace OrbitSigns

def Pad (x y z : ℤ) : Prop :=
  ∃ i j : ℕ, x + 2 * (i : ℤ) = z ∧ y + 2 * (j : ℤ) = z

theorem pad_self {x y : ℤ} (he : 2 ∣ x-y) : Pad x y (max x y) := by
  obtain ⟨d,hd⟩ := he
  by_cases h : x ≤ y
  · exact ⟨(-d).toNat,0,by omega,by omega⟩
  · exact ⟨0,d.toNat,by omega,by omega⟩

theorem pad_iff {x y X Y : ℤ} (hx : X ≤ x) (hy : Y ≤ y) (he : 2 ∣ x-y) :
    Pad x y (max X Y) ↔ (y ≤ x ∧ X = x) ∨ (x ≤ y ∧ Y = y) := by
  constructor
  · rintro ⟨i,j,hi,hj⟩
    omega
  · intro z
    have hh : max X Y = max x y := by omega
    rw [hh]
    exact pad_self he

variable {N I : Type*} [AddGroup N] [Fintype I]
variable {φ : I → N →+ Bit} {t : I → Bit} {w : I → ℕ} {x : ℤ}

theorem extreme_le (h : Extreme φ t w x) : x ≤ weight w := by
  obtain ⟨n,hn⟩ := h.2
  exact hn ▸ score_bound φ t w n

theorem extreme_full (h : Extreme φ t w x) (hw : ∀ i, 0 < w i) :
    x = weight w ↔ ∀ S : Finset I, Closed φ S → ∑ i ∈ S, t i = 0 := by
  rw [← signed_criterion φ t w hw]
  constructor
  · rintro rfl
    exact h.2
  · rintro ⟨n,hn⟩
    exact le_antisymm (extreme_le h) (hn ▸ h.1 n)

variable {M J : Type*} [AddGroup M] [Fintype J]
variable {ψ : J → M →+ Bit} {u : J → Bit} {v : J → ℕ} {y : ℤ}

theorem joint_criterion (h : Extreme φ t w x) (h' : Extreme ψ u v y)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (a b : ℤ)
    (he : 2 ∣ (a + weight w) - (b + weight v)) :
    Pad (a + weight w) (b + weight v) (max (a+x) (b+y)) ↔
      (b + weight v ≤ a + weight w ∧ (∀ S : Finset I, Closed φ S → ∑ i ∈ S, t i = 0)) ∨
      (a + weight w ≤ b + weight v ∧ (∀ S : Finset J, Closed ψ S → ∑ i ∈ S, u i = 0)) := by
  rw [pad_iff (add_le_add_right (extreme_le h) a) (add_le_add_right (extreme_le h') b) he,
      add_right_inj, add_right_inj, extreme_full h hw, extreme_full h' hv]

theorem supply (h : Extreme φ t w x) (h' : Extreme ψ u v y)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (a b : ℤ)
    (he : 2 ∣ (a + weight w) - (b + weight v))
    (hf : EvenFree φ) (hf' : EvenFree ψ) :
    Pad (a + weight w) (b + weight v) (max (a+x) (b+y)) := by
  apply (joint_criterion h h' hw hv a b he).mpr
  rcases le_total (b+weight v) (a+weight w) with hl | hr
  · exact Or.inl ⟨hl, (signed_criterion φ t w hw).mp (free_achieve φ hf t w hw)⟩
  · exact Or.inr ⟨hr, (signed_criterion ψ u v hv).mp (free_achieve ψ hf' u v hv)⟩

theorem three_supply (h : Extreme φ t w x) (h' : Extreme ψ u v y)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (a b : ℤ)
    (he : 2 ∣ (a + weight w) - (b + weight v))
    (hi : Function.Injective φ) (hi' : Function.Injective ψ)
    (hc : Fintype.card I ≤ 3) (hc' : Fintype.card J ≤ 3) :
    Pad (a + weight w) (b + weight v) (max (a+x) (b+y)) :=
  supply h h' hw hv a b he (three φ hi hc) (three ψ hi' hc')

end OrbitSigns
