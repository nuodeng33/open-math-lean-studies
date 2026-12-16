import O4V2Assembly

/-! Actual reduced coordinates and orders. No generic rank assumptions. -/
open scoped Classical
namespace MAIS.O4.V2.Assembly
noncomputable section
open QR Physical Decision Diamond
variable {n m : ℕ}

def lower (n m : ℕ) := {z : Fin n × Fin m // ¬ z.1.val ≤ z.2.val}
instance (n m : ℕ) : Fintype (lower n m) := by unfold lower; infer_instance

def below (hm : n ≤ m) : lower n m ≃ lower n n where
  toFun z := ⟨(z.val.1, ⟨z.val.2.val,(lt_of_not_ge z.prop).trans z.val.1.isLt⟩),z.prop⟩
  invFun z := ⟨(z.val.1, z.val.2.castLE hm),z.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coordinates (hm : n ≤ m) :
    Fintype.card (Coord n m) = n*m - n*(n-1)/2 + m := by
  let p := fun z : Fin n × Fin m => z.1.val ≤ z.2.val
  let q := fun z : Fin n × Fin n => z.1.val ≤ z.2.val
  have h : Fintype.card {z // ¬ p z} = Fintype.card {z // ¬ q z} :=
    Fintype.card_congr (below hm)
  have hq : Fintype.card {z // q z} = (tri n).card := by rw [Fintype.card_subtype]; rfl
  have he : Fintype.card {z // p z} ≤ n*m := by
    simpa using Fintype.card_subtype_le p
  have ht := tri_card n
  rw [Fintype.card_subtype_compl p,Fintype.card_subtype_compl q,hq] at h
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  unfold T at ht
  rw [Fintype.card_sum,Fintype.card_fin]
  change Fintype.card {z // p z} + m = _
  rw [Nat.mul_sub, Nat.mul_one]
  have hw : (tri n).card + (tri n).card = n*n+n := by nlinarith
  omega

theorem actual_size (hm : n ≤ m) (c : Chart n m) (hc : c.body.totalDegree ≤ T m+6)
    (q h y δ : ℝ) :
    Module.finrank ℝ (Poly (Coord n m) ⧸ relations (a m)
      (Symbolic.specialized (equation c) (setting (weights m) (atδ q h y δ)))) =
    (m*(m+3)+7)^(n*m - n*(n-1)/2+m) := by
  rw [dimension _ (Symbolic.deg _ (small c hc) _),coordinates hm]
  rfl

theorem scale :
    (a 3 ^ Fintype.card (Coord 2 3) = 25^8) ∧ (a 5 ^ Fintype.card (Coord 2 5) = 47^14) := by
  rw [coordinates (show 2 ≤ 3 by decide),coordinates (show 2 ≤ 5 by decide)]
  exact ⟨rfl,rfl⟩
#check @correct
#check @theorem3
#print axioms actual_size
#print axioms scale
end
end MAIS.O4.V2.Assembly
