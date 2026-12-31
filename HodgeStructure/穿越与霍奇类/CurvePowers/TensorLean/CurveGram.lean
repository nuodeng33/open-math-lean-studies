import CurveFrame

namespace CurveTensor.Frame
variable {I V X : Type*} [AddCommGroup V] [DecidableEq I]
variable {Q : V →+ V →+ ℤ} {v : X → I → V} {all : List (Edge I V)}

theorem fresh (h : Frame Q v all) {x : X} {e : Edge I V}
    (he : e ∈ all) {es : List (Edge I V)} {y : I → V}
    (ha : Adjusted (cost Q v x) (v x) es y) (hs : es ⊆ all) (hn : e ∉ es)
    (i : I) (a : V) (hat : Atom e a) : Q (y i) a = 0 := by
  induction ha with
  | nil => exact h.orth x _ he _ a hat
  | @cons f fs z b c hold hc ih =>
    have hf : f ∈ all := hs (by simp)
    have hne : e ≠ f := fun heq => hn (by simp [heq])
    have hu : e ∉ fs := fun hm => hn (by simp [hm])
    have hz := ih (fun _ hm => hs (List.mem_cons_of_mem _ hm)) hu
    have hw := hc.orth i (Q a) (fun b hb => h.cross e he f hf hne a b hat hb)
    rw [Edge.addAt_eq, Pi.add_apply, map_add, AddMonoidHom.add_apply, hz,
      h.skew (f.offset b c i), hw, neg_zero, add_zero]

theorem increment (h : Frame Q v all) {x : X} {e : Edge I V}
    (he : e ∈ all) {es : List (Edge I V)} {y : I → V}
    (ha : Adjusted (cost Q v x) (v x) es y) (hs : es ⊆ all) (hn : e ∉ es)
    {a b : V} (hc : Choice e (cost Q v x e) a b) (i j : I) :
    Q (e.addAt a b y i) (e.addAt a b y j) =
      Q (y i) (y j) + Q (e.offset a b i) (e.offset a b j) := by
  have hz := hc.orth j (Q (y i)) (h.fresh he ha hs hn i)
  have hw := hc.orth i (Q (y j)) (h.fresh he ha hs hn j)
  rw [Edge.addAt_eq, Pi.add_apply, Pi.add_apply, map_add Q, AddMonoidHom.add_apply,
    map_add, map_add, hz, h.skew (e.offset a b i) (y j), hw]
  simp

theorem edge_value (h : Frame Q v all) {x : X}
    {es : List (Edge I V)} {y : I → V}
    (ha : Adjusted (cost Q v x) (v x) es y)
    (hs : es ⊆ all) (hd : es.Nodup)
    (f : Edge I V) (hf : f ∈ all) :
    (f ∈ es → Q (y f.i) (y f.j) = 0) ∧
    (f ∉ es → Q (y f.i) (y f.j) = Q (v x f.i) (v x f.j)) := by
  induction ha with
  | nil => simp
  | @cons e es z a b hold hc ih =>
    have he : e ∈ all := hs (by simp)
    have hsub : es ⊆ all := fun _ hm => hs (List.mem_cons_of_mem _ hm)
    obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
    have hi := ih hsub hd'
    rw [h.increment he hold hsub hn hc]
    by_cases eq : e = f
    · subst e
      rw [f.offset_left a b (h.proper f hf), f.offset_right a b (h.proper f hf),
        h.local_pair hf hc, hi.2 hn]
      simp [cost]
    have hz : Q (e.offset a b f.i) (e.offset a b f.j) = 0 := by
      rcases h.untouched he hf eq a b with h1|h2
      · simp [h1]
      · simp [h2]
    rw [hz,add_zero]
    simpa only [List.mem_cons,Ne.symm eq,false_or] using hi

end CurveTensor.Frame
