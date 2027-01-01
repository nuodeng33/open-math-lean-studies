import HodgeWindowK3

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {U : Set A} {x : A}

def approximates (U : Set A) (x : A) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ y ∈ U, ∃ z : A, x = y + m • z

theorem detect_integer (f : A →+ ℤ) (hx : approximates U x)
    (h : ∀ y ∈ U, f y = 0) : f x = 0 := by
  by_contra hn
  let m := (f x).natAbs + 2
  obtain ⟨y,hy,z,hz⟩ := hx m (by unfold m; omega)
  have hd : (m : ℤ) ∣ f x := by
    have a := congrArg f hz
    rw [map_add, h y hy, zero_add, map_nsmul, nsmul_eq_mul] at a
    exact ⟨f z, a⟩
  have he := Int.natAbs_le_of_dvd_ne_zero hd hn
  rw [Int.natAbs_natCast] at he
  unfold m at he
  omega

theorem detect_grid {I : Type*} (f : A →+ Grid I) (hx : approximates U x)
    (h : ∀ y ∈ U, f y = 0) : f x = 0 := by
  ext i
  let ev : Grid I →+ ℤ :=
    { toFun := fun y => y i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact detect_integer (ev.comp f) hx (fun y hy => congrFun (h y hy) i)

theorem identical_relations {I : Type*} {G : Set A} (le : U ⊆ G)
    (ha : ∀ y ∈ G, approximates U y) (f g : A →+ Grid I) :
    (∀ y ∈ U, f y = g y) ↔ ∀ y ∈ G, f y = g y :=
  ⟨fun h y hy => sub_eq_zero.mp (detect_grid (f-g) (ha y hy)
      (fun z hz => sub_eq_zero.mpr (h z hz))), fun h y hy => h y (le hy)⟩

end HodgeWindow
