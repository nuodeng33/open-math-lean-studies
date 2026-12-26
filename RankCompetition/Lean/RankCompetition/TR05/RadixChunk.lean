module

public import RankCompetition.TR05.RadixTest

/-!
Two independent subdivisions of a modular certificate. The first
compares precomputed packed rows with the actual differential. The
second checks blocks of the proposed modular inverse on those rows.
Offsets include the verified lengths of all previous blocks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Residue

variable {b p M m i : ℕ} {s t : List ℕ} {r : List Word}

def part (b p M m : ℕ) (r : List Word) (i : ℕ) (s : List ℕ) :=
  (s.zipIdx i).all fun u => test b p M m r u.2 u.1

theorem glue (hs : part b p M m r i s = true)
    (ht : part b p M m r (i+s.length) t = true) : part b p M m r i (s++t) = true := by
  rw [part,List.zipIdx_append,List.all_append,Bool.and_eq_true]
  exact ⟨hs,ht⟩

theorem close {h k : ℕ} {x : Positions h k} {l : List (List (Fin h))}
    (h₀ : 1 < p ∧ p*M+1 < 2^b ∧ h+(h+1)*k ≤ s.length)
    (he : l.map (row (2^b) x) = r)
    (hs : part b p M (h+(h+1)*k) r 0 s = true) : run b p M x l s = true := by
  rw [run,he]
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨h₀.1,h₀.2.1⟩,h₀.2.2⟩,hs⟩

def equal : List Word → List Word → Bool
  | [], [] => true
  | x::xs,y::ys => (x.bits == y.bits) && (x.size == y.size) && equal xs ys
  | _, _ => false

theorem same {x y : List Word} (h : equal x y = true) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [equal]
  | cons u x ih =>
    cases y with
    | nil => contradiction
    | cons v y =>
      obtain ⟨a,b⟩ := u
      obtain ⟨a',b'⟩ := v
      simp only [equal,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1.1,h.1.2,ih h.2]

theorem merge {h k : ℕ} {x : Positions h k} {l j : List (List (Fin h))} {a c : List Word}
    (ha : l.map (row b x) = a) (hc : j.map (row b x) = c) :
    (l++j).map (row b x) = a++c := by rw [List.map_append,ha,hc]

end RankCompetition.TR05.Radix.Residue
