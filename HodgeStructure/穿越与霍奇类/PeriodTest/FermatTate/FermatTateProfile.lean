import FermatTateFive
import FermatTateSeven

namespace FermatTate
noncomputable section

def cap (p : ℕ) : ℚ := 6 / ((p:ℚ) - 1)

def Tall (B : ℚ) : Prop := ∃ b, 2*b ≤ B ∧ Detect b

def Locus (p q : ℕ) (B : ℚ) : Prop :=
  Paired (q-1) B (cap p) ∨ ∃ b, b ≤ cap p ∧ 2*b ≤ B ∧ Detect b

def Profile (p : ℕ) (T : Finset ℕ) : Prop :=
  ∃ m : Fin 6 → ℚ, Detect (Weight m) ∧ (∀ i, 6*m i ≤ 4*cap p) ∧
    (4 ∈ T → ∀ i, 6*m i ≤ 2*cap p) ∧
    (∀ q ∈ T, 5 ≤ q → Locus p q (Weight m)) ∧
    (p = 23 → T ⊆ {3} → AtTwentyThree m ∨ Tall (Weight m)) ∧
    (p = 13 → 5 ∈ T → (∀ i, m i = 1/3) → AtThirteen) ∧
    (p = 7 → 3 ∈ T → 4 ∈ T → 5 ∈ T → (∀ i, m i = 1/3) →
       Oriented ∨ BoxObstruction)

theorem cap_decreases {p r : ℕ} (hr : 1 < r) (hp : r ≤ p) :
    cap p ≤ cap r := by
  have he : (1:ℚ) < r := by exact_mod_cast hr
  have hf : (r:ℚ) ≤ p := by exact_mod_cast hp
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem locus_two {p q : ℕ} {B : ℚ} (hq : 5 ≤ q) (h : Locus p q B) :
    2 ≤ B := by
  rcases h with h | ⟨b,_,hb,hd⟩
  · exact paired_two h (by omega)
  · linarith [hd.unit]

theorem locus_six {p q : ℕ} {B : ℚ} (hp : 11 ≤ p)
    (hq : 7 ≤ q) (h : Locus p q B) :
    2 + 2*(1-cap p) ≤ B := by
  rcases h with h | ⟨b,hc,_,hd⟩
  · exact paired_six h (by omega)
  · have H : cap p ≤ 3/5 := (cap_decreases (by decide) hp).trans (by norm_num [cap])
    linarith [hd.unit]

theorem no_triple_at_seven {T : Finset ℕ} (h : Profile 7 T)
    (e3 : 3 ∈ T) (e4 : 4 ∈ T) (e5 : 5 ∈ T) : False := by
  obtain ⟨m,_,_,hc,ht,_,_,hs⟩ := h
  have h7 : cap 7 = 1 := by norm_num [cap]
  apply exclude_seven (m:=m) (fun i => by linarith [hc e4 i]) _ (hs rfl e3 e4 e5)
  rcases ht 5 e5 le_rfl with h | ⟨b,_,hb,hd⟩
  · rw [h7] at h
    exact Or.inl h
  · exact Or.inr ⟨b,hb,hd⟩

end
end FermatTate
