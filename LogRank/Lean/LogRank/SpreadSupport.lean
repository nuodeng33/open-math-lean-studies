module

public import LogRank.SpreadInverse

/-! Cosets as supports of zero-distance laws, and uniform reference laws. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def supp (p : Law A) : Finset A := univ.filter fun a => 0 < p.val a

@[simp] theorem mem_supp {p : Law A} {a : A} : a ∈ supp p ↔ 0 < p.val a := by
  simp [supp]

theorem supp_ne (p : Law A) : (supp p).Nonempty := by
  obtain ⟨x,hx⟩ := witness p
  exact ⟨x,mem_supp.mpr hx⟩

theorem value_zero {p : Law A} {x : A} (h : x ∉ supp p) : p.val x = 0 :=
  le_antisymm (not_lt.mp (mt mem_supp.mpr h)) (nn p x)

theorem sum_supp (p : Law A) : ∑ x ∈ supp p, p.val x = 1 := by
  refine Eq.trans ?_ (total p)
  exact sum_subset (subset_univ _) (fun a _ ha => value_zero ha)

def uniformOn (s : Finset A) (h : s.Nonempty) : Law A :=
  ⟨fun a => if a ∈ s then (s.card:ℝ)⁻¹ else 0,by
    constructor
    · exact fun a => ite_nonneg (by positivity) le_rfl
    have hc := card_pos.mpr h
    simp [mul_inv_cancel₀ (by positivity : (s.card:ℝ) ≠ 0)]⟩

theorem entropy_supp (p : Law A) {s : Finset A} (h : supp p ⊆ s) :
    H p ≤ log (s.card : ℝ) := by
  have hs := (supp_ne p).mono h
  have hc := card_pos.mpr hs
  have he (a : A) (ha : 0 < p.val a) : (uniformOn s hs).val a = (s.card:ℝ)⁻¹ := by
    simp [uniformOn,h (mem_supp.mpr ha)]
  apply le_trans (cross_ge p (uniformOn s hs) (fun a ha => by rw [he _ ha];positivity))
  apply le_of_eq
  unfold cross
  conv_rhs => rw [← E_const p (log (s.card:ℝ))]
  exact E_eq fun a ha => by rw [he _ ha,log_inv,neg_neg]

theorem E_attain (p : Law A) (f : A → ℝ) : ∃ a, 0 < p.val a ∧ E p f ≤ f a := by
  obtain ⟨a,ha,he⟩ := exists_max_image (supp p) f (supp_ne p)
  refine ⟨a,mem_supp.mp ha,?_⟩
  exact (E_le (g := fun _ => f a) fun x hx => he x (mem_supp.mpr hx)).trans_eq (E_const p _)

variable [AddCommGroup G]

def Flat (s : Finset G) := s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a + (b+c) ∈ s

theorem flat_zero (ht : Binary G) {p : Law G} (h : R p p = 0) : Flat (supp p) := by
  refine ⟨supp_ne p,?_⟩
  intro a ha b hb c hc
  rw [mem_supp,invariant ht h (mem_supp.mp ha) (mem_supp.mp hb)]
  exact mem_supp.mp hc

theorem uniform_zero (ht : Binary G) {p : Law G} (h : R p p = 0) {a : G}
    (ha : a ∈ supp p) : (supp p).card * p.val a = 1 := by
  have he (b : G) (hb : b ∈ supp p) : p.val b = p.val a := by
    simpa only [ht a,add_zero] using invariant ht h (mem_supp.mp hb) (mem_supp.mp ha) a
  have hu : ∑ b ∈ supp p, p.val b = ∑ _b ∈ supp p, p.val a := sum_congr rfl he
  rw [sum_supp,sum_const,nsmul_eq_mul] at hu
  exact hu.symm

end LogRank.Spread
