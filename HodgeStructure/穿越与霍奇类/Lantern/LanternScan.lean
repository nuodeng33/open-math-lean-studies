import LanternSign

namespace Lantern

structure Arc where
  a : ℕ
  b : ℕ
  i : ℕ
  result : ℕ

def ok (p s : ℕ) (v : Arc) : Bool :=
  let x := vertex p v.a v.b
  let y := flip x v.i
  usable p v.a v.b v.i && (s.testBit x || s.testBit y) &&
    (s ||| 2^x ||| 2^y == v.result)

def seen (P : ℕ → Prop) (s : ℕ) := ∀ x, s.testBit x = true → P x

def verify (p : ℕ) : ℕ → List Arc → ℕ → Bool
  | s, [], t => s == t
  | s, v::vs, t => ok p s v && verify p v.result vs t

variable {p s t : ℕ} {P : ℕ → Prop}

theorem seed (h : P (vertex p 1 1)) : seen P (2^vertex p 1 1) := by
  intro x hx
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hx
  exact hx ▸ h

theorem append (hs : seen P s) {x : ℕ} (h : P x) : seen P (s ||| 2^x) := by
  intro y hy
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,decide_eq_true_eq] at hy
  rcases hy with a | rfl
  · exact hs _ a
  · exact h

theorem step (hh : closed p P) (hs : seen P s) {v : Arc} (h : ok p s v = true) :
    seen P v.result := by
  have d := Bool.and_eq_true_iff.mp h
  obtain ⟨r,x⟩ := Bool.and_eq_true_iff.mp d.1
  have e := hh _ _ _ r
  rw [←beq_iff_eq.mp d.2]
  rcases Bool.or_eq_true_iff.mp x with l | l
  · exact append (append hs (hs _ l)) (e.mp (hs _ l))
  · exact append (append hs (e.mpr (hs _ l))) (hs _ l)

theorem scan (hh : closed p P) (hs : seen P s) {vs : List Arc}
    (h : verify p s vs t = true) : seen P t := by
  induction vs generalizing s with
  | nil =>
    have e : s=t := beq_iff_eq.mp h
    exact e ▸ hs
  | cons v vs ih =>
    obtain ⟨r,k⟩ := Bool.and_eq_true_iff.mp h
    exact ih (step hh hs r) k

def all (p t : ℕ) := (List.range p).all fun a =>
  (List.range p).all fun b => !legal p a b || t.testBit (vertex p a b)

theorem centers (ht : seen P t) (h : all p t = true)
    (a b : ℕ) (ha : legal p a b = true) : P (vertex p a b) := by
  have g := ha
  simp [legal] at g
  have l := List.all_eq_true.mp h a (List.mem_range.mpr (show a<p by tauto))
  have k := List.all_eq_true.mp l b (List.mem_range.mpr (show b<p by tauto))
  apply ht
  simpa [ha] using k

end Lantern
