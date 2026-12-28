module

public import LogRank.SpreadAtom

/-! Extracting a single coset with controlled mass and relative support size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

def translate (t : G) (s : Finset G) := s.image (· + t)

omit [Fintype G] in
theorem translate_size (s : Finset G) (t : G) : (translate t s).card = s.card :=
  card_image_of_injective _ (add_left_injective t)

omit [Fintype G] in
theorem in_translate (ht : Binary G) {s : Finset G} {t x : G} :
    x ∈ translate t s ↔ x+t ∈ s := by
  rw [translate,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rwa [add_assoc,ht,add_zero]
  exact fun h => ⟨x+t,h,by rw [add_assoc,ht,add_zero]⟩

omit [Fintype G] in
theorem translate_flat (ht : Binary G) {s : Finset G} (hs : Flat s) (t : G) :
    Flat (translate t s) := by
  refine ⟨hs.1.image _,?_⟩
  intro x hx y hy z hz
  apply (in_translate ht).mpr
  have he := hs.2 _ ((in_translate ht).mp hx) _ ((in_translate ht).mp hy)
    _ ((in_translate ht).mp hz)
  rw [add_add_add_comm y t z t,ht,add_zero,add_right_comm x] at he
  exact he

theorem plus_atom (ht : Binary G) (p q : Law G) (t : G) :
    (plus p q).val t = ∑ x, p.val x * q.val (x+t) := by
  have he (x : G) : (law q (x + ·)).val t = q.val (x+t) := by
    have hh := law_inj (add_right_injective x) q (x+t)
    rw [cancel2 ht] at hh
    exact hh
  rw [plus_eq]
  simp only [mix,E,he]

theorem slice_mass (ht : Binary G) (p q : Law G) (hq : R q q = 0) (t : G) :
    ((supp q).card:ℝ) * (plus p q).val t = ∑ x ∈ piece p q t, p.val x := by
  have he : piece p q t = univ.filter (fun x => x ∈ supp p ∧ x+t ∈ supp q) := by
    ext x
    simp only [mem_piece,mem_filter,mem_univ,true_and]
  rw [plus_atom ht,Finset.mul_sum,he,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ supp p
  · by_cases hy : x+t ∈ supp q
    · rw [ite_eq_left ⟨hx,hy⟩,mul_left_comm,uniform_zero ht hq hy,mul_one]
    simp only [value_zero hy,mul_zero,hy,and_false,ite_false]
  simp only [value_zero hx,zero_mul,mul_zero,ite_self]

theorem coset (ht : Binary G) (p : Law G) :
    ∃ C L : Finset G, C.Nonempty ∧ C ⊆ supp p ∧ C ⊆ L ∧ Flat L ∧
      (L.card:ℝ) ≤ exp (257 * R p p) * (∑ x ∈ C, p.val x) * C.card := by
  obtain ⟨q,hq,hd⟩ := inverse ht p
  obtain ⟨t,hpos,hne,hh⟩ := large_atom ht p q
  refine ⟨piece p q t,translate t (supp q),hne,filter_subset _ _,?_,
    translate_flat ht (flat_zero ht hq) _,?_⟩
  · exact fun _ hx => (in_translate ht).mpr (mem_piece.mp hx).2
  rw [translate_size,← slice_mass ht _ _ hq]
  calc
    _ ≤ ((supp q).card:ℝ) * (exp (R p q) * (plus p q).val t * (piece p q t).card) :=
      le_mul_of_one_le_right (by positivity) hh
    _ = exp (R p q) * ((supp q).card * (plus p q).val t) * (piece p q t).card := by ring
    _ ≤ _ := by gcongr

end LogRank.Spread
