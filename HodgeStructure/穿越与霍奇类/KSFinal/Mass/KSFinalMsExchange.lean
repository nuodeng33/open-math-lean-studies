import KSFinalMsCompose

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem swap_blocks {R U S V : Type} [Fintype R] [Fintype U] [Fintype S] [Fintype V]
    {X : Type} [AddCommMonoid X] (f : R → U → S → V → X) :
    ∑ r, ∑ u, ∑ s, ∑ v, f r u s v = ∑ s, ∑ v, ∑ r, ∑ u, f r u s v := by
  calc
    _ = ∑ r, ∑ s, ∑ u, ∑ v, f r u s v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ u, ∑ v, f r u s v := Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ v, ∑ u, f r u s v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm


def fixed (u : I → ℚ) (x : Tensors I n) :=
  ∀ i j, move i j x=(u i*(u j)⁻¹) • move j i x

theorem move_sum' (i j : I) (x : Tensors I n) :
    move i j (move i j x) = ∑ p, ∑ q, put i j p (put i j q x) := by
  have he := twice_action (Matrix.single i j 1) (Matrix.single i j 1) x
  simp only [single_slot] at he
  exact he

theorem exchange_rule (u : I→ℚ) (x : Tensors I n) (h : fixed u x) :
    exchange x = ∑ p, ∑ q, compose u p q x := by
  have he (i j : I) : move j i (move i j x) =
      ∑ p, ∑ q, (u i*(u j)⁻¹) • put j i p (put j i q x) := by
    rw [h i j]
    change linearTensor (Matrix.single j i 1) ((u i*(u j)⁻¹) • move j i x) = _
    rw [map_smul]
    change (u i*(u j)⁻¹) • move j i (move j i x) = _
    simp only [move_sum',Finset.smul_sum]
  simp only [exchange,he,compose]
  exact swap_blocks (fun i j p q => (u i*(u j)⁻¹) • put j i p (put j i q x))

def cost (u : I→ℚ) (k : I) (x : Tensors I n) :=
  ∑ p, ∑ q, if p=q then 0 else pairEnergy u k p q x

theorem cost_identity (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x) :
    cost u k x=allMoves x-(n:ℚ)*size x := by
  have he (p q : Fin n) :
      dot x (compose u p q x) = (if p=q then size x else 0) +
        (if p=q then 0 else pairEnergy u k p q x) := by
    by_cases hp : p=q
    · subst q;rw [same_slot u (units u hu),ite_eq_left rfl,ite_eq_left rfl,add_zero];rfl
    rw [ite_eq_right hp,ite_eq_right hp,zero_add,contribution u hu k p q hp]
  rw [← exchange_size,exchange_rule u x h]
  simp only [dot_sum,he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,cost]
  ring

end Mass
end
end KSFinal
