import FilteredStep

/-! Integrating a prescribed boundary by successive filtration corrections. -/
namespace SparseHiggs.Model
variable {ι κ ρ C E A B : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup C]
  [AddCommGroup E] [AddCommGroup A] [AddCommGroup B]
  {a q n m : ℕ} {c : κ → ℕ} {R : Rows ι κ ρ C c (q*a)}
  (H : Model R n m E A B)

theorem correct {x : E} (hF : H.F.mem n x) (hD : H.G.mem n (H.D x))
    (k : ℕ) (hk : n+k ≤ m+2) :
    ∃ y, H.F.mem n y ∧ H.β y = H.β x ∧ H.G.mem (n+k) (H.D y) := by
  induction k with
  | zero => exact ⟨x,hF,rfl,hD⟩
  | succ k ih =>
    obtain ⟨z,hz,hb,hd⟩ := ih (by omega)
    obtain ⟨y,hy,hby,hdy⟩ := H.improve (by omega) (by omega) hz hd
    exact ⟨y,hy,hby.trans hb,hdy⟩

theorem noFlat {x : E} (hF : H.F.mem n x) (hb : H.β x = 0) (hd : H.D x = 0) :
    x = 0 := by
  have hike (k : ℕ) (hk : n+k ≤ m+2) : H.F.mem (n+k) x := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      exact H.inject (p := n+k) (by omega) (by omega) (ih (by omega)) hb hd
  have hn := H.order
  apply H.F.endZero
  have ht := hike (m+2-n) (by omega)
  rw [Nat.add_sub_of_le (show n ≤ m+2 by omega)] at ht
  exact ht

theorem flatLift {x : E} (hF : H.F.mem n x) (hD : H.G.mem n (H.D x)) :
    ∃! y, H.F.mem n y ∧ H.β y = H.β x ∧ H.D y = 0 := by
  have hn := H.order
  obtain ⟨y,hy,hb,hd⟩ := H.correct hF hD (m+2-n) (by omega)
  rw [Nat.add_sub_of_le (show n ≤ m+2 by omega)] at hd
  have hz := H.G.endZero _ hd
  refine ⟨y,⟨hy,hb,hz⟩,?_⟩
  rintro z ⟨hFz,hbz,hdz⟩
  apply sub_eq_zero.mp
  apply H.noFlat (H.F.sub _ _ _ hFz hy)
  · rw [map_sub,hbz,hb,sub_self]
  · rw [map_sub,hdz,hz,sub_self]

end SparseHiggs.Model
