import KSFinalOddRigidity
import KSFinalGArrays

namespace KSFinal
noncomputable section
namespace OddLie


open Standard
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Family ℚ I (Matrix J J ℚ)) {a b : ℕ}

/-- Pure tensors of arbitrary order. Here “pure” only records that all
    slots have the same index type. No decomposability is imposed. -/
theorem pure (q : ArrayT J ℚ b) (hn : Fintype.card I%4=1)
    (hg : ∀ i k, i≠k → action (F.E i*F.E k) q=0)
    (hx : ∃ x∈skew F, action x q≠0) :
    skew F ⊓ LinearMap.ker (linearAction q) = two F := by
  apply (maximal F hn (Q:=LinearMap.ker (linearAction q)) (stabilizer_closed q) hg).resolve_right
  obtain ⟨x,hx,he⟩ := hx
  exact fun h => he (LinearMap.mem_ker.mp (h hx))

abbrev Mixed (I J : Type) (a b : ℕ) := (Fin a→I) → ArrayT J ℚ b

def D (q : Mixed I J a b) : Matrix J J ℚ →ₗ[ℚ] Mixed I J a b :=
  LinearMap.pi fun i => linearAction (q i)

def E (q : Mixed I J a b) : Matrix I I ℚ →ₗ[ℚ] Mixed I J a b where
  toFun Y i j := action Y (fun r => q r j) i
  map_add' Y Z := by
    funext i j
    exact congrFun (map_add (linearAction (fun r => q r j)) Y Z) i
  map_smul' r Y := by
    funext i j
    exact congrFun (map_smul (linearAction (fun s => q s j)) r Y) i

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Dval (q : Mixed I J a b) (X : Matrix J J ℚ) (i : Fin a → I) :
    D q X i = action X (q i) := rfl

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Eval (q : Mixed I J a b) (Y : Matrix I I ℚ) (i : Fin a → I) (j : Fin b → J) :
    E q Y i j = action Y (fun r => q r j) i := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem kernelD (q : Mixed I J a b) (X : Matrix J J ℚ) :
    X∈LinearMap.ker (D q) ↔ ∀ i, action X (q i)=0 :=
  ⟨fun h i => congrFun (LinearMap.mem_ker.mp h) i,
    fun h => LinearMap.mem_ker.mpr (funext h)⟩

omit [Fintype I] [DecidableEq I] in
theorem closedD (q : Mixed I J a b) : lieClosed (LinearMap.ker (D q)) := by
  intro X hx Y hy
  rw [kernelD] at hx hy ⊢
  intro i
  exact stabilizer_closed (q i) _ (hx i) _ (hy i)

theorem swap_blocks {R U S V : Type} [Fintype R] [Fintype U] [Fintype S] [Fintype V]
    (f : R → U → S → V → ℚ) :
    ∑ r, ∑ u, ∑ s, ∑ v, f r u s v = ∑ s, ∑ v, ∑ r, ∑ u, f r u s v := by
  calc
    _ = ∑ r, ∑ s, ∑ u, ∑ v, f r u s v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ u, ∑ v, f r u s v := Finset.sum_comm
    _ = ∑ s, ∑ r, ∑ v, ∑ u, f r u s v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq I] [DecidableEq J] in
theorem independent (q : Mixed I J a b) (X : Matrix J J ℚ) (Y : Matrix I I ℚ) :
    D (E q Y) X = E (D q X) Y := by
  funext i j
  simp only [Dval,Eval,action,inSlot,Finset.sum_apply,Finset.mul_sum]
  rw [swap_blocks]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_left_comm]

end OddLie
end
end KSFinal
