module

public import O5RegularDecomp

@[expose] public section

/-! Complete regular-character expansion, subtracting the trivial summand.
The indices are actual pairwise-distinct characters of complex simple FDRep
objects; the finite table, values and multiplicities are not postulated. -/
open CategoryTheory Set Finset
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def IrredChar (φ : G → ℂ) : Prop :=
  ∃ V : FDRep ℂ G, Simple V ∧ V.character = φ

def NontrivialIrredChar (φ : G → ℂ) : Prop := IrredChar φ ∧ φ ≠ 1

theorem trivial_character :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = 1 := by
  let V := FDRep.of (Representation.trivial ℂ G ℂ)
  have hV : V.character = 1 := by
    funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    simp
  have h : charPair V.character V.character = 1 := by
    rw [hV]
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [charPair,Pi.one_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ hn
  exact ⟨V,norm_one_simple V h,hV⟩

theorem simple_rank_pos (V : FDRep ℂ G) [Simple V] : 0 < Module.finrank ℂ V := by
  by_contra! hn
  letI : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  have hZ : V.character = 0 := by
    funext g
    change LinearMap.trace ℂ V (V.ρ g) = 0
    rw [show V.ρ g = 0 from Subsingleton.elim _ _,map_zero]
  have H := charpair_characters V V
  rw [if_pos rfl,hZ,charpair_zero] at H
  exact zero_ne_one H

private theorem count_map (L : List (FDRep ℂ G)) (φ : G → ℂ) :
    ((L.map FDRep.character : List (G → ℂ))).count φ =
      (L.filter (fun V => @decide (V.character = φ) (Classical.propDecidable _))).length := by
  classical
  induction L with
  | nil => rfl
  | cons U L ih =>
    by_cases h : U.character = φ <;> simp [h,ih]

theorem catalog [DecidableEq G] :
    ∃ (Q : Finset (G → ℂ)) (d : (G → ℂ) → ℕ),
      (∀ φ, φ ∈ Q ↔ NontrivialIrredChar φ) ∧
      (∀ φ ∈ Q, ∀ V : FDRep ℂ G, Simple V → V.character = φ → d φ = Module.finrank ℂ V) ∧
      (∀ g : G, ∑ φ ∈ Q, (d φ : ℝ) * (φ g).re =
        (if g = 1 then (Fintype.card G : ℝ) else 0) - 1) := by
  classical
  obtain ⟨L,hL,hReg,hCount⟩ := regular_decomp (G:=G)
  let C : Multiset (G → ℂ) := (L.map FDRep.character : List (G → ℂ))
  let R := C.toFinset
  let d (φ : G → ℂ) := C.count φ
  have hc (V : FDRep ℂ G) (hV : Simple V) : d V.character = Module.finrank ℂ V := by
    change Multiset.count V.character (↑(L.map FDRep.character) : Multiset _) = _
    rw [Multiset.coe_count]
    exact (count_map L V.character).trans (hCount V hV)
  have hcover (φ : G → ℂ) : φ ∈ R ↔ IrredChar φ := by
    constructor
    · intro h
      have he : φ ∈ L.map FDRep.character := by simpa [R,C] using h
      obtain ⟨V,hV,rfl⟩ := List.mem_map.mp he
      exact ⟨V,hL V hV,rfl⟩
    · rintro ⟨V,hV,rfl⟩
      letI := hV
      exact Multiset.mem_toFinset.mpr ((Multiset.count_pos).mp (by change 0 < d V.character; rw [hc V hV]; exact simple_rank_pos V))
  obtain ⟨V,hV,hV1⟩ := trivial_character (G:=G)
  have hOne : (1 : G → ℂ) ∈ R := (hcover 1).mpr ⟨V,hV,hV1⟩
  have hdOne : d 1 = 1 := by
    have h := hc V hV
    rw [hV1] at h
    have h' : (Module.finrank ℂ V : ℂ) = 1 := by
      rw [← FDRep.char_one, hV1,Pi.one_apply]
    exact h.trans (by exact_mod_cast h')
  have hsum : (∑ φ ∈ R, d φ • φ) = (regular G).character := by
    have h := congrArg (Multiset.sumAddMonoidHom : Multiset (G → ℂ) →+ (G → ℂ))
      (Multiset.toFinset_sum_count_nsmul_eq C)
    have h' : (∑ φ ∈ R, d φ • φ) = C.sum := by
      simpa only [map_sum,map_nsmul,Multiset.coe_sumAddMonoidHom,Multiset.sum_singleton,R,d] using h
    exact h'.trans hReg
  refine ⟨R.erase 1,d,?_,?_,?_⟩
  · intro φ
    simp [hcover,NontrivialIrredChar,and_comm]
  · intro φ _ V hV hEq
    rw [← hEq]
    exact hc V hV
  intro g
  have he := congrArg (fun f : G → ℂ => (f g).re) hsum
  rw [← Finset.add_sum_erase _ _ hOne, hdOne, one_nsmul] at he
  simp only [Pi.add_apply,Pi.one_apply,Complex.add_re,Complex.one_re,
    Finset.sum_apply,Complex.re_sum,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,regular_char,apply_ite Complex.re,
    Complex.zero_re] at he
  linarith

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.catalog
