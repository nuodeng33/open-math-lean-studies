import JordanFrameFace

namespace JordanFrame

variable {m b d k e : ℕ} {x y : Pair} {R : Type*} [CommRing R]
    {f g : Pair → R} {u v : Finset Pair}

def peak (m d : ℕ) (u : Finset Pair) (x : Pair) : Prop :=
  x∈u ∧ ∀ y ∈ u, scoring m d y ≤ scoring m d x

theorem get_peak (hu : FiniteWord m b u f) (d : ℕ) : ∃ x, peak m d u x :=
  Finset.exists_max_image u (scoring m d) ⟨_,hu.const⟩

theorem peak_nonneg (hu : FiniteWord m b u f) (hx : peak m d u x) :
    0 ≤ scoring m d x := by
  simpa [scoring] using hx.2 _ hu.const

theorem peak_lt (hu : FiniteWord m (k*d) u f) (hx : peak m d u x)
    (hk : 0<k) : x.1 < k := by
  have h := hu.ok x hx.1
  rcases (peak_nonneg hu hx).eq_or_lt with a|a
  · have h0 := (hu.ok _ hu.const).1
    have hx0 : x=(0,0) := separates (d:=d) h.1 h0 (by simpa [scoring] using a.symm)
    rw [hx0]
    exact hk
  · exact steep (high a) h.2.1

theorem only_pair (hu : FiniteWord m b u f) (hv : FiniteWord m e v g)
    (hx : peak m d u x) (hy : peak m d v y) {i j : Pair} (hi : i ∈ u) (hj : j ∈ v)
    (h : i+j=x+y) : i=x ∧ j=y := by
  have hs := congrArg (scoring m d) h
  rw [plus_score,plus_score] at hs
  have a := hx.2 i hi
  have c := hy.2 j hj
  exact ⟨separates (d:=d) (hu.ok _ hi).1 (hu.ok _ hx.1).1 (by omega),
         separates (d:=d) (hv.ok _ hj).1 (hv.ok _ hy.1).1 (by omega)⟩

def coefficient (f g : Pair → R) (u v : Finset Pair) (w : Pair) : R :=
  ∑ i ∈ u, ∑ j ∈ v, if i+j=w then f i*g j else 0

theorem get_product (hu : FiniteWord m b u f) (hv : FiniteWord m e v g)
    (hx : peak m d u x) (hy : peak m d v y) :
    coefficient f g u v (x+y) = f x*g y := by
  unfold coefficient
  rw [Finset.sum_eq_single_of_mem _ hx.1]
  · rw [Finset.sum_eq_single_of_mem _ hy.1,ite_eq_left rfl]
    intro j hj hne
    exact ite_eq_right (fun h => hne (only_pair hu hv hx hy hx.1 hj h).2)
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (fun h => hne (only_pair hu hv hx hy hi hj h).1)

end JordanFrame
