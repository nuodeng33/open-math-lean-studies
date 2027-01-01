import TriFull

namespace FermatTriples

theorem equal_pack (u v : Nat → Nat) (same : ∀ i, Nat.gcd i 140 = 1 → u i = v i) :
    pack u = pack v := by
  unfold pack
  rw [same 1 (by decide),
      same 3 (by decide),
      same 9 (by decide),
      same 11 (by decide),
      same 13 (by decide),
      same 17 (by decide),
      same 19 (by decide),
      same 23 (by decide),
      same 27 (by decide),
      same 29 (by decide),
      same 31 (by decide),
      same 33 (by decide),
      same 37 (by decide),
      same 39 (by decide),
      same 41 (by decide),
      same 43 (by decide),
      same 47 (by decide),
      same 51 (by decide),
      same 53 (by decide),
      same 57 (by decide),
      same 59 (by decide),
      same 61 (by decide),
      same 67 (by decide),
      same 69 (by decide)]

theorem sample {a b c : Nat} (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (tot : a+b+c=140) : test a b c := by
  have h : valid (a-1+1) := all_valid ⟨a-1,by omega⟩
  have he : a-1+1=a := by omega
  rw [he] at h
  have k := h ⟨b-a,by omega⟩
  change test a (a+(b-a)) (140-a-(a+(b-a))) at k
  rwa [Nat.add_sub_of_le ab, show 140-a-b=c by omega] at k

theorem common {a b c d e f : Nat}
    (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (atot : a+b+c=140)
    (pd : 0 < d) (de : d ≤ e) (ef : e ≤ f) (dtot : d+e+f=140)
    (same : ∀ u, Nat.gcd u 140 = 1 → profile a b c u = profile d e f u) :
    (piece a + piece b + piece c)%4 = (piece d + piece e + piece f)%4 := by
  have p := sample pa ab bc atot
  have q := sample pd de ef dtot
  unfold test at p q
  rw [p,q,equal_pack _ _ same]

theorem contradiction_at_five {a b c d e f : Nat}
    (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (atot : a+b+c=140)
    (pd : 0 < d) (de : d ≤ e) (ef : e ≤ f) (dtot : d+e+f=140)
    (same : ∀ u, Nat.gcd u 140 = 1 → profile a b c u = profile d e f u) :
    piece a + piece b + piece c - (piece d + piece e + piece f) ≠ -6 ∧
    piece a + piece b + piece c - (piece d + piece e + piece f) ≠ 6 := by
  have := common pa ab bc atot pd de ef dtot same
  omega

end FermatTriples
