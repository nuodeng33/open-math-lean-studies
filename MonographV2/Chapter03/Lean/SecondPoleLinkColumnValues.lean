import SecondPoleLinkColumnPolynomial
import SecondPoleLinkGround

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R →+* K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

theorem first_component {A B : Γ} (hA : A≤1) {k : ℕ} {x : DualNumber K}
    (hx : finiteValColor v A B k x) : v x.fst≤1 := by
  have h : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h|h|h|h <;> simp only [finiteValColor,h] at hx
  · exact hx.2
  · rw [hx.1,map_zero];exact zero_le
  · exact hx.2.trans hA
  rw [hx.1,map_zero];exact zero_le

include hi hv in
theorem first_vanish {A B : Γ} (hA : A<1) {k : ℕ} {x : DualNumber K}
    (hx : finiteValColor v A B k x) (hk : k%4≠0) : takeResidue i x.fst=0 := by
  have h : k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h|h|h <;> simp only [finiteValColor,h] at hx
  · rw [hx.1,take_zero i hi]
  · exact take_small v i hi hv _ (hx.2.trans_lt hA)
  rw [hx.1,take_zero i hi]

theorem odd_component {A B : Γ} (hA : A≤1) (hB : B≤1) {k : ℕ} {x : DualNumber K}
    (hx : finiteValColor v A B k x) : v x.snd≤1 := by
  have h : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases h with h|h|h|h <;> simp only [finiteValColor,h] at hx
  · rw [hx.1,map_zero];exact zero_le
  · exact hx.2.trans hB
  · rw [hx.1,map_zero];exact zero_le
  exact hx.2.trans ((mul_le_of_le_one_left zero_le hA).trans hB)

def oddColumn (A B : Γ) (hA : A<1) (hB : B≤1) (hi : Function.Injective i)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1) :
    Column (DualNumber K) (IsLocalRing.ResidueField R) (secondFiniteValGrade v A B hA.le) where
  χ := 1
  range := Or.inr rfl
  fst x := takeResidue i x.fst
  snd x := takeResidue i x.snd
  fst_zero := take_zero i hi
  snd_zero := take_zero i hi
  fst_one := take_one i hi
  fst_vanish := first_vanish v i hi hv hA
  fst_add hx hy := take_add v i hi hv _ _ hx.2 hy.2
  snd_add hx hy := take_add v i hi hv _ _ (hx.2.trans hB) (hy.2.trans hB)
  fst_mul hx hy := take_mul v i hi hv _ _ (first_component v hA.le hx) (first_component v hA.le hy)
  snd_mul := by
    intro j k x y _ hx hy
    have h₁ := first_component v hA.le hx
    have h₂ := first_component v hA.le hy
    have h₃ := odd_component v hA.le hB hx
    have h₄ := odd_component v hA.le hB hy
    change takeResidue i (x.fst*y.snd+x.snd*y.fst)=_
    rw [take_add v i hi hv _ _
      (by rw [map_mul];exact (mul_le_of_le_one_left zero_le h₁).trans h₄)
      (by rw [map_mul];exact (mul_le_of_le_one_left zero_le h₃).trans h₂),
      take_mul v i hi hv _ _ h₁ h₄,take_mul v i hi hv _ _ h₃ h₂]

#print axioms first_component
#print axioms first_vanish
#print axioms odd_component
#print axioms oddColumn

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [IsLocalRing R]
  (v : Valuation K Γ) (i : R →+* K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R


def evenColumn (z : K) (hz : z≠0) (hs : v z<1) (B : Γ) (hi : Function.Injective i)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1) :
    Column (DualNumber K) (IsLocalRing.ResidueField R) (secondFiniteValGrade v (v z) B hs.le) where
  χ := 2
  range := Or.inl rfl
  fst x := takeResidue i x.fst
  snd x := takeResidue i (x.fst/z)
  fst_zero := take_zero i hi
  snd_zero := by
    change takeResidue i (0/z)=0
    rw [zero_div,take_zero i hi]
  fst_one := take_one i hi
  fst_vanish := first_vanish v i hi hv hs
  fst_add hx hy := take_add v i hi hv _ _ hx.2 hy.2
  snd_add := by
    intro x y hx hy
    have h : 0<v z := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hz)
    change takeResidue i ((x.fst+y.fst)/z)=_
    rw [add_div]
    exact take_add v i hi hv _ _ (by rw [map_div₀];exact (div_le_one₀ h).mpr hx.2)
      (by rw [map_div₀];exact (div_le_one₀ h).mpr hy.2)
  fst_mul hx hy := take_mul v i hi hv _ _ (first_component v hs.le hx) (first_component v hs.le hy)
  snd_mul := by
    intro j k x y hj hx hy
    have h : 0<v z := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hz)
    change takeResidue i (x.fst*y.fst/z)=
      takeResidue i x.fst*takeResidue i (y.fst/z)+takeResidue i (x.fst/z)*takeResidue i y.fst
    change finiteValColor v (v z) B j x at hx
    change finiteValColor v (v z) B k y at hy
    have split : (j%4=0 ∧ k%4=2) ∨ (j%4=2 ∧ k%4=0) ∨ j%4=1 ∨ j%4=3 := by omega
    rcases split with ⟨hu,hw⟩|⟨hu,hw⟩|hu|hu
    · simp only [finiteValColor,hu,hw] at hx hy
      rw [show x.fst*y.fst/z=x.fst*(y.fst/z) by ring,take_small v i hi hv _ (hy.2.trans_lt hs),mul_zero,add_zero]
      exact take_mul v i hi hv _ _ hx.2 (by rw [map_div₀];exact (div_le_one₀ h).mpr hy.2)
    · simp only [finiteValColor,hu,hw] at hx hy
      rw [show x.fst*y.fst/z=x.fst/z*y.fst by ring,take_small v i hi hv _ (hx.2.trans_lt hs),zero_mul,zero_add]
      exact take_mul v i hi hv _ _ (by rw [map_div₀];exact (div_le_one₀ h).mpr hx.2) hy.2
    · simp only [finiteValColor,hu] at hx
      simp only [hx.1,zero_mul,zero_div,take_zero i hi,zero_add]
    simp only [finiteValColor,hu] at hx
    simp only [hx.1,zero_mul,zero_div,take_zero i hi,zero_add]

#print axioms evenColumn
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
