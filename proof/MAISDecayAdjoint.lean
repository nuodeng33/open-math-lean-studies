module

public import MAISDecayBalance

@[expose] public section

/-! Exact splitting of physical chart derivatives into input gates
and an effective output component. No smoothness across ties is used. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set
open scoped Classical

variable {J : Type} [Fintype J] {C : J → Cell} {r : ℝ}

theorem rowDelta_sum (z : S5 → ℝ) (f : J → S5 → ℝ) (a : S5) :
    rowDelta z (fun c => ∑ i, f i c) a = ∑ i, rowDelta z (f i) a := by
  simp only [rowDelta,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_sub_distrib,← Finset.sum_div]

theorem rowDelta_mul (z f : S5 → ℝ) (a : S5) (t : ℝ) :
    rowDelta z (fun c => t*f c) a = t * rowDelta z f a := by
  simp only [rowDelta,mul_left_comm _ t,← Finset.mul_sum,mul_sub,mul_div_assoc]

theorem gradient_sum (z : Scores S5) (f : J → Scores S5) :
    dataGrad z (fun a b c => ∑ i, f i a b c) = ∑ i, dataGrad z (f i) := by
  unfold dataGrad tableMean
  rw [← Finset.sum_div]
  rw [Finset.sum_comm (f:=fun i a => ∑ b, rowDelta (z a b) (f i a b) (a*b))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => rowDelta_sum (z a b) (fun i => f i a b) _

def gateCost (C : J → Cell) (j : J) (a b : S5) :=
  rowDelta (scores C (initial C) a b) (C j).w (a*b)

def bumped (C : J → Cell) (z : Weights J S5) (j : J) (c : S5) :=
  (initial C).1 j * z.2.2 j c

def inputChange (C : J → Cell) (z : Weights J S5) (m : BitGate J S5)
    (j : J) (a b c : S5) := bits m j a b * (z.1 j a+z.2.1 j b) * (C j).w c

theorem split_delta (hc : ∀ j, (C j).Regular) {m : BitGate J S5}
    (hm : network C ∈ wallSet m) (z : Weights J S5) :
    logitsDelta (bits m) (network C) z =
      (fun a b c => ∑ j, inputChange C z m j a b c) + blocks C (bumped C z) := by
  funext a b c
  change _ = (∑ j, inputChange C z m j a b c) +
    ∑ j, if (C j).A a ∧ (C j).B b then bumped C z j c else 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh := mask_input hc hm (initial C) j a b
  rw [lifted_initial] at hh
  rw [mul_add,← mul_assoc,← mul_assoc,hh]
  unfold inputChange bumped
  split_ifs <;> simp [network]

theorem gradient_value (C : J → Cell) (m : BitGate J S5) (z : Weights J S5) (j : J) :
    dataGrad (scores C (initial C)) (inputChange C z m j) =
      (∑ a, ∑ b, (bits m j a b*gateCost C j a b) * (z.1 j a + z.2.1 j b)) / 120^2 := by
  unfold dataGrad tableMean
  rw [order_s5,Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold gateCost
  dsimp only
  rw [show inputChange C z m j a b = fun c => bits m j a b*(z.1 j a+z.2.1 j b)*(C j).w c from rfl,
    rowDelta_mul]
  ring

theorem Balance.physical (hb : Balance C r) (hc : ∀ j, (C j).Regular) {m : BitGate J S5}
    (hm : network C ∈ wallSet m) (z : Weights J S5) :
    fderiv ℝ (chartEnergy r m) (network C) z =
      ∑ j, ((∑ a, ∑ b, (bits m j a b*gateCost C j a b) * (z.1 j a+z.2.1 j b)) / 120^2 +
        2*r*((∑ a, (C j).u a*z.1 j a)+(∑ b, (C j).v b*z.2.1 j b))) := by
  have hval := mask_value hc hm (initial C)
  rw [lifted_initial] at hval
  change fderiv ℝ (maskedEnergy (bits m) r) _ _ = _
  rw [masked_deriv,hval,split_delta hc hm]
  change dataGrad (scores C (initial C)) ((fun a b c => ∑ j, inputChange C z m j a b c)
    + blocks C (bumped C z)) + _ = _
  rw [dataGrad_add,hb,gradient_sum _ (inputChange C z m)]
  have hi : reference C (bumped C z) = ∑ j, ∑ c, (C j).w c * z.2.2 j c := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [bumped,initial,Cell.d,Cell.w]
    ring
  rw [hi]
  simp only [parameterPair,network,Finset.sum_add_distrib,gradient_value C m z,← Finset.mul_sum]
  ring

#print axioms Balance.physical
end
end MAIS.CosetSelection
