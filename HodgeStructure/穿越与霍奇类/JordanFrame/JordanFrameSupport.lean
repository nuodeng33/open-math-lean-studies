import JordanFrameTerm

namespace JordanFrame

variable {m d k l : ℕ} {x y : Pair} {R : Type*} [CommRing R] [IsDomain R]
    {f g : Pair → R} {u v : Finset Pair}

theorem no_slope (hu : FiniteWord m (k*d) u f) (hv : FiniteWord m (l*d) v g)
    (hk : 0<k) (hl : 0<l) (hs : k+l ≤ m+1)
    (h : ∀ w : Pair, 0<w.1 → w.1<m → coefficient f g u v w = 0) :
    (∀ i ∈ u, i.2 ≤ d*i.1) ∧ (∀ i ∈ v, i.2 ≤ d*i.1) := by
  obtain ⟨i,hi⟩ := get_peak hu d
  obtain ⟨j,hj⟩ := get_peak hv d
  have a := peak_lt hu hi hk
  have b := peak_lt hv hj hl
  have w : (i+j).1<m := by rw [Prod.fst_add]; omega
  have h₀ := (hu.ok _ hi.1).2.2
  have h₁ := (hv.ok _ hj.1).2.2
  have hz : ¬0<(i+j).1 := by
    intro hn
    have e := h _ hn w
    rw [get_product hu hv hi hj] at e
    exact mul_ne_zero h₀.2 h₁.2 e
  rw [Prod.fst_add] at hz
  have e : i=(0,0) := Prod.ext (show i.1 = 0 by omega) (h₀.1 (by omega))
  have e' : j=(0,0) := Prod.ext (show j.1 = 0 by omega) (h₁.1 (by omega))
  subst i j
  constructor
  · intro x hx
    by_contra! hlt
    have ha := exposed hlt (hu.ok _ hx).1
    have hb := hi.2 _ hx
    simp only [scoring,Nat.cast_zero,mul_zero,sub_zero,zero_mul] at ha hb
    omega
  · intro x hx
    by_contra! hlt
    have ha := exposed hlt (hv.ok _ hx).1
    have hb := hj.2 _ hx
    simp only [scoring,Nat.cast_zero,mul_zero,sub_zero,zero_mul] at ha hb
    omega

theorem missing_trigger (hu : FiniteWord m (k*d) u f) (hv : FiniteWord m (l*d) v g)
    (hk : 0<k) (hl : 0<l) (hs : k+l=m+1)
    (h : ∀ w : Pair, 0<w.1 → w.1<m → coefficient f g u v w = 0) :
    (1,d+1) ∉ u := by
  intro e
  have a := (no_slope hu hv hk hl hs.le h).1 _ e
  simp at a

end JordanFrame
