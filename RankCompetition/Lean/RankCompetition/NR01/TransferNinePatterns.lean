module

public import RankCompetition.NR01.TransferNineCode
public import RankCompetition.NR01.TransferNineBalance

/-! Up to relabeling there are two lists of possible triples
in the balanced case. All permutations and the sign tests
are checked by reduction. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

def pool (b : Bool) : List ℕ :=
  if b then [21,69,133,25,73,137,97,161,22,70,134,26,74,138,98,162,52,56,112,176]
  else [7,19,67,131,25,73,137,97,161,14,38,50,28,76,140,100,164,56,112,176]

def permute (k : ℕ) (i : Fin 8) : Fin 8 := ⟨(k >>> (3*i.val)) % 8,Nat.mod_lt _ (by decide)⟩

def triple (p : Fin 8 → Fin 8) (i j k : Fin 8) :=
  2^(p i).val ||| 2^(p j).val ||| 2^(p k).val

def witness (a : ℕ) : Bool × ℕ :=
  match min a (255-a) with
  | 42 => (false,16434824)
  | 44 => (true,16434824)
  | 50 => (true,6852524)
  | 52 => (true,2353946)
  | 74 => (false,9953363)
  | 76 => (true,11641406)
  | 82 => (false,5136257)
  | 84 => (false,11641406)
  | 85 => (false,16135238)
  | 86 => (false,2739184)
  | 89 => (true,16135238)
  | 90 => (false,7535626)
  | 101 => (true,6585698)
  | 102 => (true,12521684)
  | 105 => (true,4151504)
  | 106 => (false,12518044)
  | _ => (false,0)

def Valid (s : Fin 8 → Bool) (b : Bool) (p : Fin 8 → Fin 8) :=
  (∀ i j, p i = p j → i = j) ∧ ∀ i j k, i < j → j < k →
    s i ≠ s j → s j ≠ s k → triple p i j k ∈ pool b

instance (s : Fin 8 → Bool) : Decidable (Balanced s) := by
  unfold Balanced
  infer_instance

set_option synthInstance.maxSize 512 in
instance (s : Fin 8 → Bool) (b : Bool) (p : Fin 8 → Fin 8) : Decidable (Valid s b p) := by
  unfold Valid
  infer_instance

theorem two_patterns (s : Fin 8 → Bool) (h : Balanced s) :
    ∃ b : Bool, ∃ p : Equiv.Perm (Fin 8), Valid s b p := by
  obtain ⟨a,ha,rfl⟩ := bits_complete s
  have ht : ∀ z : Fin 256, Balanced (bits 8 z.val) →
      Valid (bits 8 z.val) (witness z.val).1 (permute (witness z.val).2) := by decide +kernel
  have hh := ht ⟨a,ha⟩ h
  exact ⟨_,Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hh.1),hh⟩

end RankCompetition.NR01.Odd.Nine
