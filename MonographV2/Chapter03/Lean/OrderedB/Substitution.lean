module

public import OrderedB.Slice

/-! Monic quotients and remainders commute with all coefficient substitutions. No pivot is inverted. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R S : Type*} [CommRing R] [CommRing S]
variable (f : R →+* S) (z : Rest R) (u v : R)

lemma map_D : (D z).map f = D (f ∘ z) := by
  simp only [D,rightFactor,tw,mix8,oct,lin4,lin2,Function.comp_apply,
    Polynomial.map_pow,map_X,Polynomial.map_mul,Polynomial.map_add,map_C,map_add,map_one,Polynomial.map_one]

lemma map_Y : (Y z u v).map f = Y (f ∘ z) (f u) (f v) := by
  simp only [Y,last,low,twenty,J,addend,rightFactor,tw,mix8,oct,lin4,lin2,
    Function.comp_apply,Polynomial.map_pow,map_X,Polynomial.map_mul,Polynomial.map_add,map_C,map_add,map_one,Polynomial.map_one]

variable [Nontrivial R]

lemma map_P : (P z u v).map f = P (f ∘ z) (f u) (f v) := by
  rw [P,map_modByMonic _ (D_top z).monic,map_divByMonic _ (D_top z).monic,map_Y,map_D,P]

lemma map_V : (V z u v).map f = V (f ∘ z) (f u) (f v) := by
  rw [V,map_divByMonic _ (D_top z).monic,map_divByMonic _ (D_top z).monic,map_Y,map_D,V]

lemma map_W : (W z u v).map f = W (f ∘ z) (f u) (f v) := by
  rw [W,map_divByMonic _ (V_monic z u v),map_D,map_V,W]

lemma map_L : (L z u v).map f = L (f ∘ z) (f u) (f v) := by
  rw [L,map_modByMonic _ (V_monic z u v),map_D,map_V,L]

lemma map_pivot : f (pivot z u v) = pivot (f ∘ z) (f u) (f v) := by
  simp only [pivot,map_add,map_sub,map_mul,map_ofNat,← coeff_map,map_V,map_W]

lemma map_e2 : f (e2 z u v) = e2 (f ∘ z) (f u) (f v) := by
  simp only [e2,alpha,map_add,map_sub,map_mul,← coeff_map,map_P,map_L,Function.comp_apply]

lemma map_e1 : f (e1 z u v) = e1 (f ∘ z) (f u) (f v) := by
  simp only [e1,alpha,map_sub,map_mul,← coeff_map,map_P,map_L,map_V,map_pivot,Function.comp_apply]

theorem map_oldOutput : (oldOutput z).map f = oldOutput (f ∘ z) := by
  simp only [oldOutput,section2,section1,map_Y,map_neg,map_e1,map_e2,map_zero]

end
end MultiplicationBudget.OrderedB
