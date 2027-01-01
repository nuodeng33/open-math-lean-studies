import ResidueFrameStrip

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {m e : ℕ}

theorem strip_nil : strip m V ^m=0 := by
  apply AddMonoidHom.ext
  intro x
  ext i
  change (strip m V ^m) x i=0
  rw [strip_power,dite_eq_right (by omega)]

theorem test {N : Op (Fin m → V)} (h : Killed N e)
    (hc : ∀ x, N (strip m V x)=strip m V (N x))
    (l r : List (Op (Fin m → V))) (hlen : l.length+r.length=m)
    (hl : ∀ b ∈ l, ∀ x, N (b x)=b (N x))
    (hr : ∀ b ∈ r, ∀ x, N (b x)=b (N x))
    (ha : formalWord (strip m V) r*formalWord (strip m V) l=0)
    (hb : formalWord (strip m V) l*formalWord (strip m V) r=0) :
    follow (word (strip m V) N l) (word (strip m V) N r) ∧
    follow (word (strip m V) N r) (word (strip m V) N l) :=
  substitution_test h (strip_regular _ _) hc l r hlen hl hr ha hb

end ResidueFrame
