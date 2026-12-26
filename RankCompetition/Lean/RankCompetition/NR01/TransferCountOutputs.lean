module

public import RankCompetition.NR01.TransferSpectrum

/-! Exactly two polar outputs and two regular n-point sets occur. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

abbrev Triple := ℝ × ℝ × ℝ
abbrev Index (n : ℕ) := Fin n ⊕ (Fin n ⊕ Bool)

def level (n : ℕ) := (cos (theta n)^2-1)/(cos (theta n)^2+1)
def width (n : ℕ) := 2*cos (theta n)/(cos (theta n)^2+1)

def outputs (n : ℕ) : Index n → Triple
  | .inl i => (0,cos (ray i),sin (ray i))
  | .inr (.inl i) => (level n,width n*cos (axis i),width n*sin (axis i))
  | .inr (.inr true) => (1,0,0)
  | .inr (.inr false) => (-1,0,0)

def solutions {r : ℕ} (R : Mirror r) : Set Triple :=
  {p | Out R 1 p.1 p.2.1 p.2.2}

variable {n r : ℕ} {R : Mirror r}

lemma level_bounds (hn : 3 ≤ n) : -1 < level n ∧ level n < 0 := by
  have hp := Gon.cos_pos hn
  have hh : cos (theta n) < 1 :=
    (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [theta_lt hn,pi_pos])
      (positive_step (by omega))).trans_eq cos_zero
  unfold level
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

lemma output_axis {i j : Fin n}
    (hc : cos (axis i) = cos (axis j)) (hs : sin (axis i) = sin (axis j)) : i = j := by
  apply root_inj n
  have he (a : Fin n) : ray a = axis a - theta n := by simp [axis]
  apply Complex.ext
  · rw [root_re,root_re,he i,he j,cos_sub,cos_sub,hc,hs]
  rw [root_im,root_im,he i,he j,sin_sub,sin_sub,hc,hs]

lemma outputs_injective (hn : 3 ≤ n) : Function.Injective (outputs n) := by
  have hb := level_bounds hn
  have h₀ : level n ≠ 0 := hb.2.ne
  have h₁ : level n ≠ 1 := by linarith
  have h₂ : level n ≠ -1 := hb.1.ne'
  have hw : 0 < width n := div_pos (mul_pos (by norm_num) (Gon.cos_pos hn)) (by positivity)
  intro x y he
  rcases x with i|i|(_|_) <;> rcases y with j|j|(_|_) <;>
    simp [outputs,h₀,h₁,h₂,h₀.symm,h₁.symm,h₂.symm] at he ⊢
  · apply root_inj n
    apply Complex.ext
    · rw [root_re,root_re]
      exact he.1
    rw [root_im,root_im]
    exact he.2
  · exact output_axis (he.1.resolve_right hw.ne') (he.2.resolve_right hw.ne')
  · linarith
  linarith

lemma Spectrum.range (h : Spectrum R n) : solutions R = Set.range (outputs n) := by
  ext p
  rcases p with ⟨a,b,c⟩
  change Out R 1 a b c ↔ _
  rw [h]
  constructor
  · rintro (⟨rfl,i,rfl,rfl⟩|⟨rfl,i,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (.inl i),rfl⟩
    rcases e with rfl|rfl
    · exact ⟨.inr (.inr true),rfl⟩
    exact ⟨.inr (.inr false),rfl⟩
  rintro ⟨i,hi⟩
  rcases i with i|i|(_|_) <;> simp only [outputs,Prod.mk.injEq] at hi <;>
    obtain ⟨rfl,rfl,rfl⟩ := hi
  · exact .inl ⟨rfl,i,rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,i,rfl,rfl⟩)
  · exact .inr (.inr ⟨Or.inr rfl,rfl,rfl⟩)
  exact .inr (.inr ⟨Or.inl rfl,rfl,rfl⟩)

theorem Realizes.count (h : Realizes R n) (hn : 3 ≤ n) :
    (solutions R).ncard = 2*n+2 := by
  rw [(h.spectrum hn).range,Set.ncard_range_of_injective (outputs_injective hn)]
  simp [Index, two_mul,add_assoc]

end RankCompetition.NR01.Transfer.Feedback
