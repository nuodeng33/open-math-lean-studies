module

public import RankCompetition.NR01.TransferNineCrown
public import RankCompetition.NR01.TransferNinePatterns

/-! A finite sweep over lists omitting at most six triples.
The state records the current exclusive-or and the unused
number of omissions. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

def blend (s : List ℕ) := s.foldr (fun a b => a ^^^ b) 0

def visit (test : ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], k, x => test (14+k) x
  | _::_, 0, x => test 14 x
  | t::s, k+1, x => visit test s (k+1) x && visit test s k (x ^^^ t)

lemma visit_zero (test : ℕ → ℕ → Bool) (s : List ℕ) (x : ℕ) :
    visit test s 0 x = test 14 x := by cases s <;> rfl

lemma cancel_xor (x y z : ℕ) :
    x ^^^ (y ^^^ z) ^^^ (y ^^^ z) = x := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

lemma visit_sound {test : ℕ → ℕ → Bool} {s u : List ℕ}
    (h : u.Sublist s) {k x : ℕ} (hc : s.length ≤ u.length+k) (hv : visit test s k x = true) :
    test (14+(u.length+k-s.length)) (x ^^^ blend s ^^^ blend u) = true := by
  induction h generalizing k x with
  | slnil => simpa [blend,visit] using hv
  | @cons u s t h ih =>
    simp only [List.length_cons] at hc ⊢
    cases k with
    | zero => have := h.length_le;omega
    | succ k =>
      rw [visit,Bool.and_eq_true] at hv
      rw [show u.length+(k+1)-(s.length+1) = u.length+k-s.length by omega,
        show blend (t::s) = t ^^^ blend s from rfl,← Nat.xor_assoc x]
      exact ih (by omega) hv.2
  | @cons_cons u s t h ih =>
    simp only [List.length_cons] at hc ⊢
    rw [show u.length+1+k-(s.length+1) = u.length+k-s.length by omega]
    cases k with
    | zero =>
      have he := h.eq_of_length (by have := h.length_le;omega)
      subst u
      rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      rw [visit_zero] at hv
      simpa using hv
    | succ k =>
      rw [visit,Bool.and_eq_true] at hv
      have he : x ^^^ blend (t::s) ^^^ blend (t::u) = x ^^^ blend s ^^^ blend u := by
        change x ^^^ (t ^^^ blend s) ^^^ (t ^^^ blend u) = _
        rw [Nat.xor_assoc,Nat.xor_comm t (blend s),Nat.xor_assoc,
          ← Nat.xor_assoc t,Nat.xor_self,Nat.zero_xor,← Nat.xor_assoc]
      rw [he]
      exact ih (by omega) hv.1

lemma blend_map (s : List ℕ) : blend (s.map crown) = columns s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change crown a ^^^ blend (s.map crown) = crown a ^^^ columns s
    rw [ih]

lemma sweep_all {test : ℕ → ℕ → Bool} {s : List ℕ} {a : Bool}
    (hs : s.Sublist (pool a)) (hc : 14 ≤ s.length)
    (hv : visit test ((pool a).map crown) 6 (columns (pool a)) = true) :
    test s.length (columns s) = true := by
  have hn : (pool a).length = 20 := by cases a <;> rfl
  have ht := visit_sound (hs.map crown) (by rw [List.length_map,List.length_map,hn];omega) hv
  rw [List.length_map,List.length_map,hn,blend_map,blend_map,Nat.xor_self,Nat.zero_xor,
    show 14+(s.length+6-20) = s.length by omega] at ht
  exact ht

end RankCompetition.NR01.Odd.Nine
