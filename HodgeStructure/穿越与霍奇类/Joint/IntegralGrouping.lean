import CubeRelations
import CharacterRows

/-! Local additivity for each triple of signs implies every integral relation. -/

namespace CubeRelations
variable {W Γ I Y : Type*} [AddCommGroup W] [Group Γ] [AddCommGroup Y]

namespace Signs
variable (S : Signs W Γ)

def inside (a b c x : W) : Prop :=
  x = 0 ∨ x = a ∨ x = b ∨ x = c ∨ x = a+b ∨ x = b+c

def Local (e : W → W → Y) : Prop :=
  ∀ a b c : W, ∃ f : (Γ → ℤ) →+ Y,
    ∀ x y, inside a b c x → inside a b c y → f (S.cell x y) = e x y

theorem commute (a b : W) : S.cell a b = S.cell b a := by
  funext g
  simp only [cell, and_comm]

theorem duplicate (a : W) : S.cell a a = S.cell a 0 := by
  funext g
  simp only [cell, S.unit, and_self, and_true]

theorem lattice (a b c : W) :
    S.cell a b + S.cell (a+b) c + S.cell (b+c) 0 =
      S.cell b c + S.cell a (b+c) + S.cell (a+b) 0 := by
  funext g
  simp only [Pi.add_apply]
  have h₁ := S.expand a b g
  have h₂ := S.expand (a+b) c g
  have h₃ := S.expand (b+c) 0 g
  have h₄ := S.expand b c g
  have h₅ := S.expand a (b+c) g
  have h₆ := S.expand (a+b) 0 g
  rw [add_assoc a b c] at h₂
  rw [add_zero] at h₃ h₆
  omega

variable {S} {e : W → W → Y}

theorem symm (h : S.Local e) (a b : W) : e a b = e b a := by
  obtain ⟨f,hf⟩ := h a b 0
  rw [← hf a b (by simp [inside]) (by simp [inside]),
    ← hf b a (by simp [inside]) (by simp [inside]), S.commute]

theorem diag (h : S.Local e) (a : W) : e a a = e a 0 := by
  obtain ⟨f,hf⟩ := h a 0 0
  rw [← hf a a (by simp [inside]) (by simp [inside]),
    ← hf a 0 (by simp [inside]) (by simp [inside]), S.duplicate]

theorem move (h : S.Local e) (a b c : W) :
    e a b + e (a+b) c + e (b+c) 0 = e b c + e a (b+c) + e (a+b) 0 := by
  obtain ⟨f,hf⟩ := h a b c
  have p := congrArg f (S.lattice a b c)
  simp only [map_add] at p
  rw [hf a b, hf (a+b) c, hf (b+c) 0, hf b c, hf a (b+c), hf (a+b) 0] at p
  · exact p
  all_goals simp [inside]

end Signs

variable [Fintype I] [Fintype W] [DecidableEq W]

omit [Fintype I] [AddCommGroup W] in
theorem readPoint (f : W → Y) (a : W) : ∑ x, point x a • f x = f a := by
  simp only [point, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

omit [Fintype I] in
theorem readFour (f : W → Y) (a b : W) :
    ∑ x, four x a b • f x = f 0 + f a + f b + f (a+b) := by
  simp only [four, add_smul, Finset.sum_add_distrib, readPoint]

theorem allSums (a b : I → W) (z : I → ℤ)
    (h : ∀ x, ∑ i, z i * four x (a i) (b i) = 0) (f : W → Y) :
    ∑ i, z i • (f 0 + f (a i) + f (b i) + f (a i + b i)) = 0 := by
  simp only [← readFour, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, zero_smul, Finset.sum_const_zero]

theorem liftIntegral (T : Table W Y) (a b : I → W) (z : I → ℤ)
    (hm : ∑ i, z i = 0) (h : ∀ x, ∑ i, z i * four x (a i) (b i) = 0) :
    ∑ i, z i • T.pair (a i) (b i) = 0 := by
  apply T.faithful
  have hd := allSums a b z h T.lift
  have hz : T.lift 0 = 0 := rfl
  simp only [hz, zero_add] at hd
  rw [map_sum, map_zero]
  simp only [map_zsmul]
  conv_lhs =>
    enter [2, i, 2]
    rw [Table.encode]
  simp only [smul_add, Finset.sum_add_distrib] at hd ⊢
  rw [← Finset.sum_smul, hm, zero_smul, zero_add]
  exact hd

omit [DecidableEq W] in
theorem grouping [Fintype Γ] (S : Signs W Γ) (e : W → W → Y)
    (localData : S.Local e) (a b : I → W) (z : I → ℤ)
    (eqn : ∀ g, ∑ i, z i * S.cell (a i) (b i) g = 0) :
    ∑ i, z i • e (a i) (b i) = 0 := by
  classical
  let T : Table W Y :=
    ⟨e,S.twice,Signs.symm localData,Signs.diag localData,Signs.move localData⟩
  exact liftIntegral T a b z (S.mass a b z eqn) (S.coefficients a b z eqn)

end CubeRelations
