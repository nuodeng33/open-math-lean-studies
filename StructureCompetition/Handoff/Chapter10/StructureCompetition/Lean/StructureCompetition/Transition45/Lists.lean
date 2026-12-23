module

public import StructureCompetition.Transition45.Slack

/-! Input required at one table. The central list exhausts even zeros with no assumed regularity or guards. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p : P} {r η L : ℝ} {f : P × Normal → Slots} {y : Slots}
    {v : P × Normal → Shape} {G : Set (P × Normal)} {m : ℕ} {x : Fin m → Normal}

structure Seed (r : ℝ) (f : P × Normal → Slots) (v : P × Normal → Shape)
    (G : Set (P × Normal)) (p : P) (y : Slots) (x : Fin m → Normal) : Prop where
  continuous : ∀ a, ContinuousAt f (p,a)
  complete : ∀ a : Normal, a.1 ∈ cube r → 0 < a.2.1 → f (p,a) = y → ∃ i, x i = a
  roots : ∀ i, f (p,x i) = y
  inside : ∀ i, dist (x i).1 centralShape < r
  positive : ∀ i, 0 < (x i).2.1
  guard : ∀ i, G ∈ 𝓝 (p,x i)
  change : ∀ i, ContinuousAt v (p,x i)
  separate : Function.Injective fun i => v (p,x i)
  analytic : ∀ i, AnalyticAt ℝ f (p,x i)
  regular : ∀ i, Regular f (p,x i)

omit [CompleteSpace P] in
theorem Seed.central (h : Seed r f v G p y x) (pos : 0 < η) (sl : ∀ i, Slack η L (x i)) :
    Central (box r η L) f y v G p x := by
  refine ⟨compact_box _ _ _,fun a _ => h.continuous a,?_,h.roots,?_,h.guard,h.change,h.separate⟩
  · intro a ha eq
    exact h.complete a ha.1 (pos.trans_le ha.2.1.1) eq
  intro i
  exact strictly_inside (h.inside i) (sl i).1 (sl i).2.1 (sl i).2.2

structure Exact (K : Set Normal) (f : P × Normal → Slots) (v : P × Normal → Shape)
    (G : Set (P × Normal)) (m : ℕ) (δ : ℝ) (p : P) (y : Slots) : Prop where
  finite : (fiber K f y p).Finite
  finite_shapes : (shapes K f y v p).Finite
  count : (fiber K f y p).ncard = m
  shape_count : (shapes K f y v p).ncard = m
  valid : ∀ a ∈ fiber K f y p, a ∈ interior K ∧ (p,a) ∈ G ∧ Regular f (p,a)
  separated : ∀ a ∈ fiber K f y p, ∀ b ∈ fiber K f y p,
    a ≠ b → δ < dist (v (p,a)) (v (p,b))

theorem Seed.exact (h : Seed r f v G p y x) (pos : 0 < η) (sl : ∀ i, Slack η L (x i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 (p,y), Exact (box r η L) f v G m δ z.1 z.2 := by
  obtain ⟨δ,hd,ok⟩ := (h.central pos sl).targets h.analytic h.regular
  refine ⟨δ,hd,?_⟩
  filter_upwards [ok] with z hz
  rw [Nat.card_fin] at hz
  exact ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,hz.2.2.2.2.2⟩

end
end StructureCompetition.Transition45
