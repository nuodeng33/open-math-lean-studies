import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Ring

/-! Quadratic equations for a tuple of sections. The linear extension
and quadratic injectivity inputs are kept separate. -/
namespace DegreePlucker

variable {ι τ κ A B M N : Type*} [AddCommGroup M] [AddCommGroup N]

structure Relation (κ ι : Type*) where
  supp : Finset κ
  weight : κ → ℤ
  a : κ → ι
  b : κ → ι

def form (u : A → A → M) (R : Relation κ ι) (t : ι → A) : M :=
  ∑ i ∈ R.supp, R.weight i • u (t (R.a i)) (t (R.b i))

theorem compatible (u : A → A → M) (v : B → B → N) (f : A → B) (g : M →+ N)
    (h : ∀ x y, g (u x y) = v (f x) (f y)) (R : Relation κ ι) (t : ι → A) :
    g (form u R t) = form v R (f ∘ t) := by
  simp [form,h]

theorem together (u : A → A → M) (v : B → B → N) (f : A → B) (g : M →+ N)
    (h : ∀ x y, g (u x y) = v (f x) (f y)) (R : τ → Relation κ ι)
    (s : ι → B) (hs : ∀ j, form v (R j) s = 0)
    (hf : Function.Bijective f) (hg : Function.Injective g) :
    ∃! t : ι → A, f ∘ t = s ∧ ∀ j, form u (R j) t = 0 := by
  choose t ht using fun i => hf.2 (s i)
  have eq : f ∘ t = s := funext ht
  refine ⟨t,⟨eq,fun j => hg ?_⟩,?_⟩
  · rw [compatible u v f g h,eq,hs,map_zero]
  · intro w hw
    exact funext fun i => hf.1 (congrFun (hw.1.trans eq.symm) i)

theorem negative {m d q r D vol : ℕ} (cap : 2*q ≤ r * vol)
    (small : r*D < q*m*d^2) : 2*D < m*d^2*vol := by
  apply Nat.lt_of_mul_lt_mul_left (a := r)
  calc
    r*(2*D) = 2*(r*D) := by ring
    _ < 2*(q*m*d^2) := Nat.mul_lt_mul_of_pos_left small (by omega)
    _ = (2*q)*(m*d^2) := by ring
    _ ≤ (r*vol)*(m*d^2) := Nat.mul_le_mul_right _ cap
    _ = r*(m*d^2*vol) := by ring

theorem extend (u : A → A → M) (v : B → B → N) (f : A → B) (g : M →+ N)
    (h : ∀ x y, g (u x y) = v (f x) (f y)) (R : τ → Relation κ ι)
    (s : ι → B) (hs : ∀ j, form v (R j) s = 0)
    {m d q r D vol : ℕ} (cap : 2*q ≤ r * vol)
    (small : r*D < q*m*d^2)
    (lift : r*D < q*m*d^2 → Function.Surjective f)
    (linear : D < m*d^2*vol → Function.Injective f)
    (quadratic : 2*D < m*d^2*vol → Function.Injective g) :
    ∃! t : ι → A, f ∘ t = s ∧ ∀ j, form u (R j) t = 0 := by
  have hneg := negative cap small
  exact together u v f g h R s hs ⟨linear (by omega),lift small⟩ (quadratic hneg)

end DegreePlucker
