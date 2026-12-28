import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Finset
namespace ProjectionCount
variable {ι K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- An independent packet I and a disjoint spanning packet J of
coordinate differentials. Each subset of I extends to a basis using J
and no further element of I. -/
theorem extend_exact [DecidableEq ι] [Fintype ι] (v : ι → V)
    (I J : Finset ι)
    (li : LinearIndepOn K v I) (sp : Submodule.span K (v '' (J : Set ι)) = ⊤)
    (dis : Disjoint I J)
    (s : Finset ι) (hs : s ⊆ I) :
    ∃ b : Finset ι, b ∩ I = s ∧
      LinearIndepOn K v b ∧ Submodule.span K (v '' (b : Set ι)) = ⊤ := by
  classical
  have h : LinearIndepOn K v (s : Set ι) := li.mono hs
  have ht : (s : Set ι) ⊆ (s : Set ι) ∪ (J : Set ι) := Set.subset_union_left
  let b := h.extend ht
  refine ⟨b.toFinset, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter,Set.mem_toFinset]
    constructor
    · rintro ⟨hb,hi⟩
      rcases h.extend_subset ht hb with hx | hx
      · exact hx
      · exact (Finset.disjoint_left.mp dis hi hx).elim
    · intro hx
      exact ⟨h.subset_extend ht hx,hs hx⟩
  · rw [Set.coe_toFinset]
    exact h.linearIndepOn_extend ht
  · rw [Set.coe_toFinset]
    unfold b
    rw [h.span_image_extend_eq_span_image ht]
    exact top_unique (sp ▸ Submodule.span_mono
      (Set.image_mono (Set.subset_union_right : (J : Set ι) ⊆ (s : Set ι) ∪ (J : Set ι))))

/-- For each coordinate packet b let w b be a natural degree, taken to
be zero for packets of the wrong size. Only the strictly positive
contribution of a basis is required. -/
theorem projections [DecidableEq ι] [Fintype ι] (v : ι → V)
    (I J : Finset ι)
    (li : LinearIndepOn K v I) (sp : Submodule.span K (v '' (J : Set ι)) = ⊤)
    (dis : Disjoint I J)
    (w : Finset ι → ℕ)
    (pos : ∀ b : Finset ι, LinearIndepOn K v b →
          Submodule.span K (v '' (b : Set ι)) = ⊤ → 0 < w b) :
    2^I.card ≤ ∑ b : Finset ι, w b := by
  classical
  have key (s : Finset ι) : ∃ b : Finset ι, s ∈ I.powerset → b ∩ I = s ∧ 1 ≤ w b := by
    by_cases h : s ∈ I.powerset
    · obtain ⟨b,he,hb,hv⟩ := extend_exact v I J li sp dis s (mem_powerset.mp h)
      exact ⟨b,fun _ => ⟨he,pos b hb hv⟩⟩
    · exact ⟨∅,fun u => (h u).elim⟩
  choose F hF using key
  have inj : Set.InjOn F (I.powerset : Set (Finset ι)) := by
    intro a ha b hb hab
    exact (hF a ha).1.symm.trans ((congrArg (fun u => u ∩ I) hab).trans (hF b hb).1)
  calc
    _ = ∑ _s ∈ I.powerset, (1:ℕ) := by simp
    _ ≤ ∑ s ∈ I.powerset, w (F s) := sum_le_sum fun s hs => (hF s hs).2
    _ = ∑ t ∈ I.powerset.image F, w t := (sum_image inj).symm
    _ ≤ ∑ t : Finset ι, w t := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem triangle_bound [DecidableEq ι] [Fintype ι] (v : ι → V)
    (I J : Finset ι) (n : I.card = 3)
    (li : LinearIndepOn K v I) (sp : Submodule.span K (v '' (J : Set ι)) = ⊤)
    (dis : Disjoint I J)
    (w : Finset ι → ℕ)
    (pos : ∀ b : Finset ι, LinearIndepOn K v b →
          Submodule.span K (v '' (b : Set ι)) = ⊤ → 0 < w b) :
    48 ≤ I.card.factorial * ∑ b : Finset ι, w b := by
  have h := projections v I J li sp dis w pos
  rw [n] at h ⊢
  norm_num [Nat.factorial] at h ⊢
  omega


/-- L is the least integer with L^2 at least 4m. -/
def Threshold (m L : ℕ) : Prop := (L-1)^2 < 4*m ∧ 4*m ≤ L^2

private lemma am_gm (a b : ℕ) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases le_total a b with h|h
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

theorem price_bound {m L a b : ℕ} (threshold : Threshold m L)
    (area : m ≤ a*b) : L ≤ a+b := by
  by_contra! h
  have t : a+b ≤ L-1 := by omega
  have s := Nat.mul_le_mul t t
  have g := threshold.1
  nlinarith [am_gm a b]

theorem price_realized {m L : ℕ} (threshold : Threshold m L) :
    ∃ a b : ℕ, a+b=L ∧ m ≤ a*b := by
  let a := L / 2
  let b := L - a
  refine ⟨a,b,by omega,?_⟩
  have t := threshold.2
  have q : L = 2*a ∨ L = 2*a+1 := by omega
  rcases q with h|h
  · have hb : b=a := by omega
    rw [hb]
    nlinarith
  · have hb : b=a+1 := by omega
    rw [hb]
    nlinarith

theorem double_price_bound {m L a b : ℕ} (threshold : Threshold m L)
    (area : 4*m ≤ a*b) : 2*L ≤ a+b+2 := by
  by_contra! h
  have t : a+b ≤ 2*(L-1) := by omega
  have s := Nat.mul_le_mul t t
  have g := threshold.1
  nlinarith [am_gm a b]

/-- The two ways a nonzero imaginary complementary coefficient can occur. -/
theorem two_slot_price {m L a b c d e f : ℕ} (threshold : Threshold m L)
    (pattern : (m ≤ a*b ∧ m ≤ c*d) ∨ (4*m ≤ a*b ∧ 2 ≤ c+d+e+f)) :
    4*L ≤ 2*(a+b+c+d+e+f) := by
  rcases pattern with ⟨h,k⟩|⟨h,k⟩
  · have h1 := price_bound threshold h
    have h2 := price_bound threshold k
    omega
  · have := double_price_bound threshold h
    omega

end ProjectionCount
