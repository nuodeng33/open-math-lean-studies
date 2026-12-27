module

public import RankCompetition.NR01.TransferTenAt

/-! One- and two-label drops are represented by the set bits
of their masks. Their complements are relative to the cell
that is being added. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i a b : ℕ} {A D : Atom}

lemma code_subtract (h : D ⊆ A) : code (A \ D) = aside (code A) (code D) := by
  apply bits_eq (code_lt _) (Nat.xor_lt_two_pow (code_lt _) (code_lt _))
  intro j hj
  let z : Fin 9 := ⟨j,hj⟩
  change (code (A \ D)).testBit z.val = (code A ^^^ code D).testBit z.val
  rw [Nat.testBit_xor,Bool.eq_iff_iff,test_code,mem_sdiff]
  by_cases hz : z ∈ D
  · rw [(test_code D z).mpr hz,(test_code A z).mpr (h hz)]
    simp [hz]
  rw [Bool.eq_false_iff.mpr (mt (test_code _ _).mp hz)]
  simp [hz,test_code]

lemma live_iff (hp : p < 139) (x : Ix) (j : Fin 9) :
    code ({j} : Atom) ∈ live (fields p) x.val ↔ j ∈ maskCell p x := by
  rw [live,List.mem_filter,cell_code hp,code_sub,and_iff_right (label_mem _),singleton_subset_iff]

lemma pair_roll :
    ∀ u v : Fin 9, u < v →
      2^u.val < (2:ℕ)^v.val ∧
      2^Nat.log2 (2^u.val ||| 2^v.val) = (2:ℕ)^v.val ∧
      (((2:ℕ)^u.val ||| 2^v.val) ^^^ 2^v.val) = 2^u.val := by decide +kernel

lemma two_bits {u v : Fin 9} (h : u < v) :
    code ({u,v} : Atom) = 2^u.val ||| 2^v.val ∧
    2^Nat.log2 (code ({u,v} : Atom)) = code ({v} : Atom) ∧
    (code ({u,v} : Atom) ^^^ 2^Nat.log2 (code ({u,v} : Atom))) = code ({u} : Atom) := by
  obtain ⟨_,ha,hb⟩ := pair_roll _ _ h
  rw [code_insert,label_spec,ha,hb,label_spec]
  exact ⟨rfl,rfl,rfl⟩

lemma two_live (hp : p < 139) (x : Ix) {u v : Fin 9} (h : u < v)
    (h₁ : u ∈ maskCell p x) (h₂ : v ∈ maskCell p x) :
    code ({u,v} : Atom) ∈ pairs (fields p) x.val := by
  refine List.mem_flatMap.mpr ⟨_,(live_iff hp x u).mpr h₁,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨(live_iff hp x v).mpr h₂,?_⟩,?_⟩⟩
  · rw [decide_eq_true_eq,label_spec,label_spec]
    exact (pair_roll _ _ h).1
  rw [label_spec,label_spec,(two_bits h).1]

lemma of_pair (hp : p < 139) (x : Ix) (hd : a ∈ pairs (fields p) x.val) :
    ∃ D : Atom, D.card = 2 ∧ D ⊆ maskCell p x ∧ code D = a := by
  obtain ⟨m,hm,hm'⟩ := List.mem_flatMap.mp hd
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm'
  obtain ⟨hn',hlt⟩ := List.mem_filter.mp hn
  obtain ⟨u,rfl⟩ := of_label (List.mem_filter.mp hm).1
  obtain ⟨v,rfl⟩ := of_label (List.mem_filter.mp hn').1
  have hne : u ≠ v := fun e => (of_decide_eq_true hlt).ne (e ▸ rfl)
  refine ⟨{u,v},by simp [hne],insert_subset ((live_iff hp _ _).mp hm)
    (singleton_subset_iff.mpr ((live_iff hp _ _).mp hn')),?_⟩
  rw [code_insert,label_spec,label_spec]

lemma exists_pair (hd : D.card = 2) : ∃ u v : Fin 9, u < v ∧ D = {u,v} := by
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hd
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨u,v,h,rfl⟩
  exact ⟨v,u,h,pair_comm _ _⟩
end RankCompetition.NR01.Odd.Ten.Fast
