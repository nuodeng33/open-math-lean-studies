module

public import LogRank.GradedRate

/-!
Joint upper bounds for consecutive growth factors. The two
degrees, the seed spaces and their dimensions are unrelated.
The final inequalities are stated without divisions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
    {W V : Space X} {f : X → Y → Bool}

theorem Generates.consecutive (h : Generates W V) (S : Space X) (i : ℕ) :
    (i+1)*dim (V^(i+2)*S) ≤ (dim W+i)*dim (V^(i+1)*S) := by
  have ht := Paired.consecutive W (V*S) i
  rw [h.powers S (i+1),h.powers S i] at ht
  exact ht

private theorem total_cost {a b a' b' i j k l r : ℕ}
    (hx : (i+1)*a' ≤ (k+i)*a) (hy : (j+1)*b' ≤ (l+j)*b)
    (h : k+l ≤ r+1) :
    (i+1)*a'*b+(j+1)*b'*a ≤ (r+1+i+j)*a*b := by
  apply (Nat.add_le_add (Nat.mul_le_mul_right b hx) (Nat.mul_le_mul_right a hy)).trans
  calc
    _ = (k+l+i+j)*a*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add_right h _) _))

theorem paired_rate (f : X → Y → Bool) (S : Space X) (T : Space Y) (i j : ℕ) :
    let V := columns f
    let W := columns (Function.swap f)
    let a := dim (V^(i+1)*S)
    let b := dim (W^(j+1)*T)
    (i+1)*dim (V^(i+2)*S)*b + (j+1)*dim (W^(j+2)*T)*a ≤
      ((bitMatrix f).rank+1+i+j)*a*b := by
  obtain ⟨C,hc,hg,hd⟩ := coupled_fill f (le_refl _)
  have hx := (hc.2.1.generates hc.1 (columns_square f)).consecutive S i
  have hh : Generates (cut f C) (columns (Function.swap f)) := hg
  have hy := hh.consecutive T j
  have hk : dim (C ⊔ 1) + dim (cut f C) ≤ (bitMatrix f).rank + 1 := by
    have ha := dim_sup C 1
    have hb : dim (1 : Space X) ≤ 1 := dim_one
    omega
  exact total_cost hx hy hk

end LogRank.Paired
