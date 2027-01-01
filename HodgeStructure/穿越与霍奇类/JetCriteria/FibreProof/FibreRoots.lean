namespace FibreRoots

inductive F where
  | O | U | Z | W
  deriving DecidableEq

open F

def add : F → F → F
  | O, a => a
  | a, O => a
  | U, U | Z, Z | W, W => O
  | U, Z | Z, U => W
  | U, W | W, U => Z
  | Z, W | W, Z => U

def rot : F → F
  | O => O
  | U => Z
  | Z => W
  | W => U

def char (h : F → Bool) : Prop :=
  h O = false ∧ ∀ a b, h (add a b) = xor (h a) (h b)

theorem rotates (h : F → Bool) (hc : char h) (hi : ∀ a, h (rot a) = h a) :
    ∀ a, h a = false := by
  have hz : h Z = h U := hi U
  have hw : h W = h Z := hi Z
  have hs : h W = xor (h U) (h Z) := hc.2 U Z
  rw [hz] at hs
  have hv : h U = false := by
    rw [hw, hz] at hs
    cases ht : h U <;> simp [ht] at hs ⊢
  intro a
  cases a
  · exact hc.1
  · exact hv
  · exact hz.trans hv
  · exact hw.trans (hz.trans hv)

theorem quotient (p q : F → Bool) (hp : char p) (hq : char q)
    (pa : p U = true) (pb : p Z = false)
    (qa : q U = true) (qb : q Z = true) :
    ∀ a, q (rot a) = p a := by
  have pw : p W = xor (p U) (p Z) := hp.2 U Z
  have qw : q W = xor (q U) (q Z) := hq.2 U Z
  intro a
  cases a <;> simp [rot,pw,qw,pa,pb,qa,qb,hp.1,hq.1]

theorem matched (p q r : F → Bool)
    (hp : char p) (hq : char q) (hr : char r)
    (pa : p U = true) (pb : p Z = false)
    (qa : q U = true) (qb : q Z = true)
    (hi : ∀ a, r (rot a) = r a) :
    (∀ a, q (rot a) = p a) ∧ (∀ a, r a = false) :=
  ⟨quotient p q hp hq pa pb qa qb, rotates r hr hi⟩

end FibreRoots