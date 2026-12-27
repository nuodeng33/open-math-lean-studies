module

public import RankCompetition.NR01.CapMembers
public import RankCompetition.NR01.CapBase

/-!
Decode short lists of labels and interpret simultaneous tests. Each bit belongs to one row of the finite deletion calculation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt)

def decode (x : ℕ) : Face := univ.filter fun i => x.testBit i.val

theorem decode_code (X : Face) : decode (code X) = X := by
  ext i
  simp [decode,test_code]

theorem name_of_lt {x : ℕ} (hx : x < 1024) : code (decode x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · apply Bool.eq_iff_iff.mpr
    rw [test_code _ (⟨i,hi⟩ : Label)]
    simp [decode]
  have h : 2^10 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((code_lt _).trans_le h),Nat.testBit_lt_two_pow (hx.trans_le h)]

theorem keys_iff {u i : ℕ} :
    i ∈ keys u ↔ ∃ j ∈ decode u, j.val = i := by
  simp only [keys,List.mem_filter,List.mem_range,decode,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩,fun ⟨j,h,e⟩ => e ▸ And.intro j.isLt h⟩

theorem keys_length (u : ℕ) : (keys u).length = (decode u).card := by
  have he : (keys u).toFinset = (decode u).image Fin.val := by
    ext i
    rw [List.mem_toFinset,keys_iff,mem_image]
  rw [← List.toFinset_card_of_nodup (show (keys u).Nodup from List.nodup_range.filter _),
    he,card_image_of_injective _ Fin.val_injective]

theorem keys_mem {U : Face} {i : Label} : i.val ∈ keys (code U) ↔ i ∈ U := by
  simp [keys,i.isLt,test_code]

theorem pos_all {t d : ℕ} {f : ℕ → ℕ} {U : Face} (hd : hit t d) :
    hit t (allBit (keys (code U)) f d) ↔ ∀ i ∈ U, hit t (f i.val) := by
  rw [hit_all hd]
  constructor
  · exact fun h i hi => h i.val (keys_mem.mpr hi)
  intro h k hk
  obtain ⟨i,hi,rfl⟩ := keys_iff.mp hk
  rw [decode_code] at hi
  exact h i hi

theorem pos_any {t : ℕ} {f : ℕ → ℕ} {U : Face} :
    hit t (anyBit (keys (code U)) f) ↔ ∃ i ∈ U, hit t (f i.val) := by
  rw [hit_any]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨i,hi,rfl⟩ := keys_iff.mp hk
    rw [decode_code] at hi
    exact ⟨i,hi,h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨i.val,keys_mem.mpr hi,h⟩

theorem omit_at {X : Face} {i : Label} (hi : i ∈ X) :
    code (X.erase i) = code X ^^^ 2^i.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < 10
  · let j : Label := ⟨k,h⟩
    change (code (X.erase i)).testBit j.val = _
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst i
      rw [(test_code _ _).mpr hi,decide_eq_true (by rfl : j.val = k)]
      exact Bool.eq_false_iff.mpr (mt (test_code _ _).mp (notMem_erase _ _))
    rw [decide_eq_false (show i.val ≠ k from fun he => hij (Fin.ext he))]
    apply Bool.eq_iff_iff.mpr
    change _ ↔ xor ((code X).testBit j.val) false = true
    simp [test_code,Ne.symm hij]
  have hk : 2^10 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega : i.val ≠ k),
    Nat.testBit_lt_two_pow ((code_lt _).trans_le hk),
    Nat.testBit_lt_two_pow ((code_lt _).trans_le hk)]
  rfl

end RankCompetition.NR01.Odd.Ten.Verify
