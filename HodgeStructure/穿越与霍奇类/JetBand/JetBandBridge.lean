import JetBandComplete

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}

variable {D : Step F G} {E : Step G H} {m p d u v c : ℕ}
    {U V W Z Y : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup Z] [AddCommGroup Y]
    {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {F' : Layers A'} {G' : Layers B'} {H' : Layers C'}
    {D' : Step F' G'} {E' : Step G' H'}

variable {M : Boundary D' E' (2*p) (m*(p-1)) d u v c}
    (S : Square M U V W Z) (L : Reading D p Y)

/-- Compatibility of the change of models on the finite interval.
This includes the geometric comparison; no matching or lifting
outside the interval is an input. -/
structure Comparison (S : Square M U V W Z) (L : Reading D p Y) where
  left : (ℕ → B) → U
  right : (ℕ → B) → V
  output : U → Y
  cocycle : ∀ z, diff E z = 0 → right z ∈ S.cb
  short : ∀ t, t ∈ band G (tail m p) → diff E t ∈ band H (line m p) →
    left t ∈ S.ca ∧ output (left t) = read L t
  commutes : ∀ z t, diff E z = 0 → t ∈ band G (tail m p) →
    diff E t ∈ band H (line m p) → Match D m p z t →
    ∃ j, S.down (left t) - S.right (right z) = S.right (S.delta j)

theorem assemble (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hd : 2*p ≤ d) (hc : Room d u v c (m*(p-1))) (T : Comparison (E := E) S L)
    {z y} (hz : diff E z = 0) (full : Full E L m z y) :
    ∃ w, diff D' w = 0 ∧ T.output (S.ambient w) = y ∧
      ∃ j, S.restrict w = T.right z + S.delta j := by
  obtain ⟨t,ht,hval,hmatch,hr⟩ := (image_iff R hm hp L hz y).mp full
  obtain ⟨hy,hout⟩ := T.short _ ht hval
  obtain ⟨w,hw,ha,hb⟩ := complete_classes S hd hc hy (T.cocycle _ hz)
    (T.commutes _ _ hz ht hval hmatch)
  exact ⟨w,hw,by rw [ha,hout,hr],hb⟩

theorem cost_lower (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hd : 2*p ≤ d) (T : Comparison (E := E) S L) {z y}
    (hz : diff E z = 0) (full : Full E L m z y)
    (exclude : ∀ w, diff D' w = 0 → (∃ j, S.restrict w = T.right z + S.delta j) →
      T.output (S.ambient w) ≠ y) :
    v*d^(m*(p-1)) < u*c*Nat.factorial (m*(p-1)) := by
  by_contra! h
  obtain ⟨w,hw,he,hs⟩ := assemble S L R hm hp hd h T hz full
  exact exclude w hw hs he

end JetBand
