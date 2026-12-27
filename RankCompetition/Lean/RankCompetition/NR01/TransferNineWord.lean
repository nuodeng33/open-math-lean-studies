module

public import RankCompetition.NR01.TransferNineCode
public import RankCompetition.NR01.TransferNineFamily

/-! Use binary indices in multiples of five. For a family
of at most thirty masks, reducing the integer modulo
thirty-one returns the number of masks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def index (S : Pattern) := 5*code S

def word (V : Family) := pack (V.image index)

variable {V : Family} {S T : Pattern}

lemma index_inj : Function.Injective index := by
  intro S T h
  unfold index at h
  exact code_inj (by omega)

lemma test_word (V : Family) (S : Pattern) : (word V).testBit (index S) = true ↔ S ∈ V := by
  rw [word,test_pack,mem_image]
  constructor
  · rintro ⟨A,hA,h⟩
    exact (index_inj h) ▸ hA
  exact fun h => ⟨S,h,rfl⟩

lemma word_inj : Function.Injective word := pack_inj.comp (image_injective index_inj)

lemma word_spec (V : Family) (n : ℕ) : (word V).testBit n = true ↔ ∃ S ∈ V, index S = n := by
  rw [word,test_pack,mem_image]

lemma word_count (V : Family) (h : V.card ≤ 30) : word V % 31 = V.card := by
  have hp (s : Finset ℕ) : pack s = ∑ i ∈ s, (2:ℕ)^i := by
    unfold pack
    rw [← List.sum_toFinset _ (s.sort_nodup _),sort_toFinset]
  rw [word,hp,sum_image index_inj.injOn,sum_nat_mod]
  have he (S : Pattern) (_ : S ∈ V) : (2:ℕ)^index S % 31 = 1 := by
    rw [index,pow_mul,Nat.pow_mod,show 2^5%31=1 by decide,one_pow]
    decide
  rw [sum_congr rfl he,sum_const,smul_eq_mul,mul_one,Nat.mod_eq_of_lt (by omega)]

lemma word_small (V : Family) : word V < 2^2560 := by
  apply pack_small
  intro i hi
  obtain ⟨S,_,rfl⟩ := mem_image.mp hi
  have h : code S < 512 := code_lt S
  unfold index
  omega

lemma word_filter (V : Family) (f : Pattern → Prop) [DecidablePred f] (N : ℕ)
    (hh : ∀ S ∈ V, N.testBit (index S) = true ↔ f S) :
    word (V.filter f) = word V &&& N := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,word_spec,word_spec]
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact ⟨⟨S,(mem_filter.mp hS).1,rfl⟩,(hh S (mem_filter.mp hS).1).mpr (mem_filter.mp hS).2⟩
  rintro ⟨⟨S,hS,rfl⟩,h⟩
  exact ⟨S,mem_filter.mpr ⟨hS,(hh S hS).mp h⟩,rfl⟩

end RankCompetition.NR01.Odd.Nine
