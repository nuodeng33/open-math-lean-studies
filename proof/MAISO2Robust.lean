module

public import MAISO2Recover
public import MAISO2RatesLower
public import MAISO2Repair

@[expose] public section

/-! §3. The local identification modulus implies a global inverse
Lipschitz estimate for the complete deterministic transform. Z may
be taken as 2^|O| in the binary setting. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}


abbrev Coord (P : Type) (W : H → Type) := Σ b, P × W b

def signal (A : MatrixData K P W) : Signal (Coord P W) K :=
  fun ⟨b,j,w⟩ i x => A i x b j w

def local_id (N : Family K) (A : MatrixData K P W) (L d : ℝ) : Prop :=
  ∀ i, ∀ x ∈ N i, ∀ j, ∀ y ∈ N j, ∀ η ∈ Icc (0:ℝ) d, ∀ π,
    legal A η π i x → legal A η π j y → cost j y (faithful i x) ≤ L*η

def inverseConst (Z L d : ℝ) := Z*max L (max (1/d) 1)

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem normalized_bound (ha : normalized N A)
    (i : G) {x : Table (K i)} (hx : x ∈ N i) (b : H) (j : P) (w : W b) :
    |A i x b j w| ≤ 1 :=
  le_trans (Finset.single_le_sum (f:=fun r => |A i x b j r|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ w)) (ha i x hx b j)

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem transform_transfer {π : Policy (Ask P W)} (hh : 0 ≤ h)
    (hz : ∀ b, (Fintype.card (W b):ℝ) ≤ Z)
    (i : G) (x : Table (K i)) (j : G) (y : Table (K j))
    (he : ∀ c, |signal A c i x-signal A c j y| ≤ h) (hp : legal A 0 π i x) :
    legal A (Z*h) π j y := by
  intro b t
  have h1 (w : W b) : |advantage A b t.val j y w-advantage A b t.val i x w| ≤ h := by
    unfold advantage
    rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ k, t.val k*h) (Finset.sum_le_sum ?_)
    · rw [← Finset.sum_mul,t.property.1.2,one_mul]
    · intro k _
      rw [← mul_sub,abs_mul,abs_of_nonneg (t.property.1.1 k),abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (he ⟨b,k,w⟩) (t.property.1.1 k)
  have h2 : r (advantage A b t.val j y) (responses π b t) -
      r (advantage A b t.val i x) (responses π b t) ≤ Z*h := by
    unfold r
    rw [← Finset.sum_sub_distrib]
    apply le_trans (b:=∑ _ : W b, h) (Finset.sum_le_sum ?_)
    · simpa using mul_le_mul_of_nonneg_right (hz b) hh
    · intro w _
      exact (gap_lip (show responses π b t w ∈ Icc (0:ℝ) 1 from (π ⟨b,t,w⟩).property)).trans (h1 w)
  linarith only [h2,hp b t]

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem transform_inverse (hi : local_id N A L d) (hd : 0 < d)
    (hZ : 0 < Z) (hz : ∀ b, (Fintype.card (W b):ℝ) ≤ Z)
    (hh : 0 ≤ h) (i : G) {x : Table (K i)} (hx : x ∈ N i)
    (j : G) {y : Table (K j)} (hy : y ∈ N j)
    (he : ∀ c, |signal A c i x-signal A c j y| ≤ h) :
    cost j y (faithful i x) ≤ inverseConst Z L d*h := by
  let k := max L (max (1/d) 1)
  rw [show inverseConst Z L d*h = k*(Z*h) by unfold inverseConst k; ring]
  have ht : 0 ≤ Z*h := by positivity
  by_cases he' : Z*h ≤ d
  · obtain ⟨π,hp⟩ := optimal_admissible A (le_refl 0) i x
    exact (hi i x hx j y hy _ ⟨ht,he'⟩ π (fun b t => (hp b t).trans ht)
      (transform_transfer hh hz i x j y he hp)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  · have hk : 1/d ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    apply le_trans (cost_bounds j y (faithful i x)).2
    rw [← div_mul_cancel₀ (1:ℝ) hd.ne']
    exact mul_le_mul hk (le_of_not_ge he') hd.le ((by positivity : (0:ℝ) ≤ 1/d).trans hk)

#print axioms transform_transfer
#print axioms transform_inverse

end
end MAIS.O2.Radius
