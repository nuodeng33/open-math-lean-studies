module

public import RankCompetition.NR01.TransferAlternation
public import RankCompetition.NR01.TransferVertexOrder
public import RankCompetition.NR01.OddFactors

/-! A set of vectors mapping into one fixed translate of the
polygon column space can be replaced by vertices of a single
orthant slice, preserving all their zero positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {I : Type*} [Fintype I] {n : ℕ}

abbrev Map (n : ℕ) (I : Type*) := (I → ℝ) →ₗ[ℝ] (Fin n → ℝ)

def Positive (A : Map n I) :=
  ∀ x, (∀ k, 0 ≤ x k) → ∀ j, 0 ≤ A x j

def Component (A : Map n I) (f : Fin n → ℝ) (W : Finset (Fin n)) :=
  ∀ i ∈ W, ∃ x : I → ℝ, (∀ k, 0 ≤ x k) ∧ A x - f ∈ hull n ∧
    ∀ j, column i.rev j = 0 → A x j = 0

def Model (g : Fin n → Fin n → ℝ) (f : Fin n → ℝ) (W : Finset (Fin n)) :=
  ∀ i ∈ W, (∀ j, 0 ≤ g i j) ∧ g i - f ∈ hull n ∧
    ∀ j, column i.rev j = 0 → g i j = 0

variable {A : Map n I} {f : Fin n → ℝ} {W : Finset (Fin n)}

lemma zero_transfer (h : Positive A) {x y : I → ℝ}
    (hx : ∀ k, 0 ≤ x k)
    (hs : active x ⊆ active y) {j} (hj : A x j = 0) : A y j = 0 := by
  let E : I → I → ℝ := fun k => Pi.single k (1:ℝ)
  have he (z : I → ℝ) : z = ∑ k, z k • E k := by
    ext k
    simp [Finset.sum_apply,E,Pi.single_apply]
  have hu (z : I → ℝ) : A z j = ∑ k, z k * A (E k) j := by
    conv_lhs => rw [he z,map_sum,Finset.sum_apply]
    exact sum_congr rfl fun k _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul]
  have hv (k) : 0 ≤ A (E k) j := h _ (by intro l;simp [E,Pi.single_apply];split <;> norm_num) _
  rw [hu] at hj ⊢
  apply sum_eq_zero
  intro k hk
  have he' := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun l _ => mul_nonneg (hx l) (hv l))).mp hj k hk
  rcases mul_eq_zero.mp he' with hz|hz
  · rw [mem_active.mp (hs (mem_active.mpr hz)),zero_mul]
  rw [hz,mul_zero]

theorem Component.choose (hc : Component A f W) (hp : Positive A) :
    ∃ g : Fin n → Fin n → ℝ, Model g f W ∧
      ((W.image g).card : ℝ) ≤ goldenRatio ^ Fintype.card I := by
  rcases W.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · refine ⟨0,fun _ hu => (notMem_empty _ hu).elim,?_⟩
    simpa using pow_nonneg goldenRatio_pos.le (Fintype.card I)
  obtain ⟨b,_,hb,_⟩ := hc a ha
  let L := (hull n).comap A
  let J := Points L b
  have hm (i) (hi : i ∈ W) : ∃ z : J,
      A z.val - f ∈ hull n ∧ ∀ j, column i.rev j = 0 → A z.val j = 0 := by
    obtain ⟨x,hx,hx',hx₀⟩ := hc i hi
    have hx'' : x-b ∈ L := by
      change A (x-b) ∈ hull n
      rw [map_sub]
      simpa using (hull n).sub_mem hx' hb
    obtain ⟨z,hz⟩ := vertex_above (W := L) (b := b) (x := x) ⟨hx'',hx⟩
    refine ⟨z,?_,fun j hj => zero_transfer hp hx hz (hx₀ j hj)⟩
    have ht : A (z.val-b) ∈ hull n := z.property.1.1
    rw [map_sub] at ht
    simpa using (hull n).add_mem ht hb
  obtain ⟨v,_⟩ := hm a ha
  let _ : Nonempty J := ⟨v⟩
  choose! z hz ht using hm
  let g := fun i => A (z i).val
  refine ⟨g,fun i hi => ⟨hp _ (z i).property.1.2,hz i hi,ht i hi⟩,?_⟩
  have hu : W.image g ⊆ univ.image (fun x : J => A x.val) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨z i,mem_univ _,rfl⟩
  have hv : (W.image g).card ≤ Fintype.card J :=
    (card_le_card hu).trans (card_image_le.trans card_univ.le)
  have hh := (vertices_reversible L b).golden (B := univ) (fun _ => subset_univ _)
  exact (Nat.cast_le.mpr hv).trans (by simpa only [card_univ] using hh)

end RankCompetition.NR01.Transfer.Fibers
