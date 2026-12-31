import CurveTests

/-! Disjoint extra basis pairs and their alternating products. -/
namespace CurveTensor
variable {I V X : Type*} [AddCommGroup V] [DecidableEq I]

def Atom (e : Edge I V) (a : V) : Prop :=
  a = e.x ∨ a = e.y ∨ a = e.z ∨ a = e.w

def Edge.offset (e : Edge I V) (a b : V) : I → V :=
  Pi.single e.i a + Pi.single e.j b

theorem Edge.addAt_eq (e : Edge I V) (a b : V) (x : I → V) :
    e.addAt a b x = x + e.offset a b := by
  exact add_assoc _ _ _

theorem Edge.offset_left (e : Edge I V) (a b : V) (h : e.i ≠ e.j) :
    e.offset a b e.i = a := by
  simp [offset,h]

theorem Edge.offset_right (e : Edge I V) (a b : V) (h : e.i ≠ e.j) :
    e.offset a b e.j = b := by
  simp [offset,Ne.symm h]

theorem Edge.offset_out (e : Edge I V) (a b : V) {i : I}
    (hi : i ≠ e.i) (hj : i ≠ e.j) : e.offset a b i = 0 := by
  simp [offset,hi,hj]

theorem Choice.orth {e : Edge I V} {n : ℤ} {a b : V}
    (h : Choice e n a b) (i : I) (L : V →+ ℤ)
    (hz : ∀ z, Atom e z → L z = 0) : L (e.offset a b i) = 0 := by
  have h1 := hz e.x (.inl rfl)
  have h2 := hz e.y (.inr (.inl rfl))
  have h3 := hz e.z (.inr (.inr (.inl rfl)))
  have h4 := hz e.w (.inr (.inr (.inr rfl)))
  cases h <;> simp [Edge.offset, Pi.single_apply, apply_ite L,
                      h1,h2,h3,h4,map_zsmul]

structure Frame (Q : V →+ V →+ ℤ) (v : X → I → V) (all : List (Edge I V)) : Prop where
  alt : ∀ a, Q a a = 0
  skew : ∀ a b, Q a b = - Q b a
  unique : all.Nodup
  proper : ∀ e ∈ all, e.i ≠ e.j
  same : ∀ e ∈ all, ∀ f ∈ all, e.i = f.i → e.j = f.j → e = f
  opp : ∀ e ∈ all, ∀ f ∈ all, e.i = f.j → e.j ≠ f.i
  full : ∀ i j, i ≠ j → ∃ e ∈ all, (i = e.i ∧ j = e.j) ∨ (i = e.j ∧ j = e.i)
  orth : ∀ x, ∀ e ∈ all, ∀ i a, Atom e a → Q (v x i) a = 0
  cross : ∀ e ∈ all, ∀ f ∈ all, e ≠ f → ∀ a b, Atom e a → Atom f b → Q a b = 0
  unit : ∀ e ∈ all, Q e.x e.z = 1 ∧ Q e.y e.w = 1 ∧ Q e.x e.w = 0 ∧ Q e.y e.z = 0

def cost (Q : V →+ V →+ ℤ) (v : X → I → V) (x : X) (e : Edge I V) : ℤ :=
  - Q (v x e.i) (v x e.j)

namespace Frame
variable {Q : V →+ V →+ ℤ} {v : X → I → V} {all : List (Edge I V)}

omit [DecidableEq I] in
theorem local_pair (h : Frame Q v all) {e : Edge I V} (he : e ∈ all)
    {n : ℤ} {a b : V} (hc : Choice e n a b) : Q a b = n := by
  obtain ⟨hx,hy,hz,hw⟩ := h.unit e he
  cases hc <;> simp [map_zsmul,hx,hy,hz,hw]

theorem untouched (h : Frame Q v all) {e f : Edge I V}
    (he : e ∈ all) (hf : f ∈ all) (hne : e ≠ f) (a b : V) :
    e.offset a b f.i = 0 ∨ e.offset a b f.j = 0 := by
  by_cases h1 : f.i = e.i
  · right
    exact e.offset_out _ _ (fun k => h.proper f hf (h1.trans k.symm))
      (fun k => hne (h.same e he f hf h1.symm k.symm))
  by_cases h2 : f.i = e.j
  · right
    exact e.offset_out _ _ (h.opp f hf e he h2)
      (fun k => h.proper f hf (h2.trans k.symm))
  exact .inl (e.offset_out _ _ h1 h2)

end Frame
end CurveTensor
