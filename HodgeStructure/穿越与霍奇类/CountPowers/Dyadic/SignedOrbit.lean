import DyadicLabels

namespace DyadicBit

theorem castNeg {r a b : ℕ} (he : a+b ≡ 0 [MOD size r]) (ha : Odd a) (hb : Odd b) :
    a % size r + b % size r = size r := by
  have e := Nat.mod_add_mod_eq (a := a) (b := b) (c := size r)
  have ha' : a % size r % 2 = 1 := Nat.odd_iff.mp (oddResidue (m := half r) ha)
  have hb' : b % size r % 2 = 1 := Nat.odd_iff.mp (oddResidue (m := half r) hb)
  change (a+b)%size r = 0%size r at he
  rw [Nat.zero_mod] at he
  rw [he] at e
  split at e <;> omega

theorem mirror {r a b : ℕ} (he : a+b ≡ 0 [MOD size r]) (ha : Odd a) (hb : Odd b) :
    (if a % size r < half r then (0:ℤ) else 1) =
    1 - (if b % size r < half r then 0 else 1) := by
  have add := castNeg he ha hb
  have even : half r % 2 = 0 := by unfold half; omega
  have ho : a % size r % 2 = 1 := Nat.odd_iff.mp (oddResidue (m := half r) ha)
  change _ = 2 * half r at add
  split <;> split <;> omega

theorem normalForm {r a i : ℕ} (ha : Odd a)
    (he : same (size r) a (3^i)) :
    ∃ c : F, ∀ n, modTwo (bit r a) n = c + modTwo (word r) (n+i) := by
  rcases he with h | h
  · refine ⟨0,?_⟩
    intro n
    have ht := h.mul_right (3^n)
    rw [← pow_add,add_comm i n] at ht
    unfold modTwo bit word
    rw [bit,one_mul,ht,zero_add]
  · refine ⟨1,?_⟩
    intro n
    have ht := h.mul_right (3^n)
    rw [add_mul,zero_mul,← pow_add,add_comm i n] at ht
    have hp : Odd (3:ℕ) := by decide
    have hm := mirror ht (ha.mul hp.pow) hp.pow
    unfold modTwo bit word
    rw [bit,one_mul,hm,Int.cast_sub,Int.cast_one,neg]

theorem label {r a i : ℕ} (ha : Odd a)
    (he : same (half r) a (3^i)) :
    ∃ c : F, ∀ n, modTwo (bit r a) n = c + modTwo (word r) (n+i) := by
  rcases lifted (by unfold half;have := dim r;omega) he with h | h
  · exact normalForm ha h
  obtain ⟨c,hc⟩ := normalForm (r := r) ha (changeRight h (phaseShift r i))
  refine ⟨c+1,fun n => ?_⟩
  rw [hc,← add_assoc n i]
  have h := reduce (anti r) (n+i)
  change modTwo (word r) (n+i+width r) = _ at h
  rw [h,neg,add_assoc]

def differing (r a b n : ℕ) : F := modTwo (bit r a) n + modTwo (bit r b) n
def joint (r a b n : ℕ) : ℤ := sign (bit r a) n + sign (bit r b) n

theorem bitValues (r a n : ℕ) : bit r a n = 0 ∨ bit r a n = 1 := by
  unfold bit
  split <;> simp

theorem compare {r a b i : ℕ} {c e : F}
    (h : ∀ n, modTwo (bit r a) n = c + modTwo (word r) (n+i))
    (j : ∀ n, modTwo (bit r b) n = e + modTwo (word r) (n+i)) :
    (c = e → ∀ n, sign (bit r a) n = sign (bit r b) n) ∧
    (c ≠ e → ∀ n, sign (bit r a) n = -sign (bit r b) n) := by
  have inj : ∀ n, c = e ↔ modTwo (bit r a) n = modTwo (bit r b) n := by
    intro n
    rw [h,j,add_left_inj]
  constructor
  · intro eq n
    have hx := (inj n).mp eq
    rcases bitValues r a n with ha | ha <;> rcases bitValues r b n with hb | hb <;>
      simp [sign,modTwo,ha,hb] at hx ⊢
  · intro ne n
    have hx := mt (inj n).mpr ne
    rcases bitValues r a n with ha | ha <;> rcases bitValues r b n with hb | hb <;>
      simp [sign,modTwo,ha,hb] at hx ⊢

def Canonical (r a b i j : ℕ) (c e : F) : Prop :=
  (∀ n, modTwo (bit r a) n = c + modTwo (word r) (n+i)) ∧
  ∀ n, modTwo (bit r b) n = e + modTwo (word r) (n+j)

theorem sortPair {r a b : ℕ} (ha : Odd a) (hb : Odd b) (hn : ¬same (half r) b a) :
    ∃ i j : ℕ, ∃ c e : F, i < j ∧ j < width r ∧
      (Canonical r a b i j c e ∨ Canonical r b a i j c e) := by
  obtain ⟨i,hi,he⟩ := oddLabel r a ha
  obtain ⟨j,hj,hf⟩ := oddLabel r b hb
  obtain ⟨c,hc⟩ := label ha he
  obtain ⟨e,hh⟩ := label hb hf
  rcases lt_trichotomy i j with g|rfl|g
  · exact ⟨i,j,c,e,g,hj,Or.inl ⟨hc,hh⟩⟩
  · exact (hn (transPair hf he)).elim
  · exact ⟨j,i,e,c,g,hi,Or.inr ⟨hh,hc⟩⟩

theorem represented {r a b i j : ℕ} {c e : F}
    (h : Canonical r a b i j c e ∨ Canonical r b a i j c e) (n : ℕ) :
    differing r a b n = active word r i j (c+e) n := by
  unfold differing active edge
  rcases h with h | h
  · rw [h.1,h.2,add_add_add_comm]
  · rw [add_comm,h.1,h.2,add_add_add_comm]

end DyadicBit
