import MoOdd
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {A B : I → I → ℤ} {J h r : ℤ}
  {x y c : I → ℤ} {v : ℤ}

def label (q : I → Bool) (i : I) : ℤ := if q i then 1 else -1

omit [Fintype I] in
theorem label_sgn (q : I → Bool) : Sgn (label q) := by
  intro i
  unfold label
  split <;> simp

omit [Fintype I] in
theorem label_inj : Function.Injective (label (I := I)) := by
  intro p q h
  funext i
  have e := congrFun h i
  unfold label at e
  cases a : p i <;> cases b : q i <;> simp_all

omit [Fintype I] in
theorem produce (f : Sgn c) : ∃ q : I → Bool, label q = c := by
  refine ⟨fun i => decide (c i = 1), ?_⟩
  funext i
  rcases f i with a | a <;> simp [label,a]

theorem factor (H : Rows A B h J) (E : AllTypes A B r) (q : I → Bool) :
    ∃ p : I → Bool, ∀ i,
      ∑ j, (A i j - B i j) * label p j = 2 * label q i := by
  obtain ⟨x,y,v,_,g⟩ := E _ (label_sgn q)
  have z : Sgn (fun j => x j - y j) :=
    fun j => (fixed_signs H g (label_sgn q) j).2.1
  obtain ⟨p,u⟩ := produce z
  refine ⟨p,?_⟩
  intro i
  rw [u, diff]
  have a := g.2.1 i
  have b := g.2.2 i
  omega

theorem coverage (H : Rows A B h J) (E : AllTypes A B r) (p : I → Bool) :
    ∃ q : I → Bool, ∀ i,
      ∑ j, (A i j - B i j) * label p j = 2 * label q i := by
  classical
  choose f u using (factor H E)
  have inj : Function.Injective f := by
    intro y z h
    apply label_inj
    funext i
    have uy := u y i
    rw [h] at uy
    have uz := u z i
    omega
  obtain ⟨q,hq⟩ := (Finite.injective_iff_surjective.mp inj) p
  exact ⟨q,hq ▸ u q⟩

theorem tight (H : Rows A B h J) (E : AllTypes A B r) (i : I) :
    ∑ j, |A i j - B i j| = 2 := by
  let p := fun j => decide (A i j ≥ B i j)
  obtain ⟨q,f⟩ := coverage H E p
  have e : ∑ j, |A i j - B i j| = 2 * label q i := by
    rw [← f i]
    apply sum_congr rfl
    intro j _
    by_cases hj : A i j ≥ B i j
    · simp [label,p,hj,abs_of_nonneg (sub_nonneg.mpr hj)]
    · simp [label,p,hj,abs_of_neg (sub_neg.mpr (lt_of_not_ge hj))]
  have a := label_sgn q i
  have nn : 0 ≤ ∑ j, |A i j - B i j| := sum_nonneg fun _ _ => abs_nonneg _
  omega

end SignalPair
