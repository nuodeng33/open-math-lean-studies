module

public import GroupDecayPalomarNumerals

public import MAISDecayCells

@[expose] public section

/-! Balanced gridding for the point, sign and pair actions. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical

variable {X : Type} [Fintype X]

def grid (f g : S5 → X) (o : S5 → X → X) (k q : ℝ) (i : X × X) : Cell :=
  ⟨fun a => f a = i.1,fun b => g b = i.2,fun c => o c i.2 = i.1,q,k⟩

omit [Fintype X] in
theorem grid_good {f g : S5 → X} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (o : S5 → X → X)
    {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (hu : q < 1) (i : X × X) :
    (grid f g o k q i).Good :=
  ⟨hq,hu,hk,hf i.1,hg i.2⟩

theorem grid_score [DecidableEq X] (f g : S5 → X) (o : S5 → X → X) (k q : ℝ)
    (a b c : S5) :
    sumScore (grid f g o k q) a b c =
      k * ((if o c (g b) = f a then 1 else 0)-q) := by
  unfold sumScore grid Cell.output Cell.dir
  simp only
  simp_rw [← Prod.mk.injEq,eq_comm (a:=(f a,g b))]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  by_cases h : o c (g b) = f a <;> simp [h]

def acted [MulAction S5 X] (x : X) (k q : ℝ) : X × X → Cell :=
  grid (fun a => a • x) (fun b => b⁻¹ • x) (fun s y => s • y) k q

omit [Fintype X] in
theorem acted_good [MulAction S5 X] {x : X} (ht : ∀ y, ∃ s : S5, s • x = y)
    {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (hu : q < 1) (i : X × X) :
    (acted x k q i).Good := by
  apply grid_good ht _ _ hk hq hu
  intro y
  obtain ⟨s,rfl⟩ := ht y
  exact ⟨s⁻¹,by simp⟩

theorem acted_score [DecidableEq X] [MulAction S5 X] (x : X) (k q : ℝ) (a b c : S5) :
    sumScore (acted x k q) a b c = k*((if error a b c • x = x then 1 else 0)-q) := by
  rw [acted,grid_score]
  simp only [error,mul_smul,inv_smul_eq_iff]

def parityGrid (b : ℝ) : ParityTiles → Cell :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  grid Equiv.Perm.sign (fun a => (Equiv.Perm.sign a)⁻¹)
    (fun a y => Equiv.Perm.sign a * y) b (1/2)


theorem parity_good {b : ℝ} (hb : 0 < b) (i : ParityTiles) : (parityGrid b i).Good := by
  apply grid_good MAIS.CosetSelection.sign_surjective _ _ hb (by norm_num) (by norm_num)
  intro x
  obtain ⟨a,ha⟩ := MAIS.CosetSelection.sign_surjective x⁻¹
  exact ⟨a,by simp [ha]⟩

theorem parity_score (k : ℝ) (a b c : S5) :
    sumScore (parityGrid k) a b c = parityScore k (error a b c) := by
  rw [parityGrid,grid_score]
  simp only [error,parityScore,even,map_mul,map_inv,mul_assoc,inv_mul_eq_one]
  simp [eq_comm]

variable {I : Type} [Fintype I]

def pointGrid (m : I ↪ Fin 5) (t : ℝ) (j : PointTiles I) := acted (m j.1) t (1/5) j.2

omit [Fintype I] in
theorem point_good (m : I ↪ Fin 5) {t : ℝ} (ht : 0 < t) (j : PointTiles I) :
    (pointGrid m t j).Good :=
  acted_good (fun y => ⟨Equiv.swap _ y,Equiv.swap_apply_left _ _⟩) ht
    (by norm_num) (by norm_num) _

theorem point_score (m : I ↪ Fin 5) (t : ℝ) (a b c : S5) :
    sumScore (pointGrid m t) a b c = pointScore (Finset.univ.map m) t (error a b c) := by
  unfold sumScore pointGrid
  rw [Fintype.sum_prod_type]
  have h (i : I) : (∑ j, (acted (m i) t (1/5) j).output a b c) =
      t*((if error a b c (m i) = m i then 1 else 0)-1/5) :=
    acted_score _ _ _ _ _ _
  simp_rw [h]
  unfold pointScore fixedCount
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Finset.card_map]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  · simp [Finset.filter_map, Function.comp_def]
  · ring

variable {J : Type} [Fintype J]

theorem sum_score (A : I → Cell) (B : J → Cell) (a b c : S5) :
    sumScore (Sum.elim A B) a b c = sumScore A a b c + sumScore B a b c := by
  simp [sumScore,Fintype.sum_sum_type]

omit [Fintype I] [Fintype J] in
theorem sum_good {A : I → Cell} {B : J → Cell} (ha : ∀ i, (A i).Good) (hb : ∀ j, (B j).Good) :
    ∀ p, (Sum.elim A B p).Good := by
  rintro (i|j)
  · exact ha i
  · exact hb j

#print axioms acted_score
#print axioms point_score
#print axioms parity_score
end
end MAIS.CosetSelection
