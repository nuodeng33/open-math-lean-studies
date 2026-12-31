import SeventhJoint

/-! Passing to any presentation in degrees 43 through 56. -/
namespace Seventh
variable {ι κ ρ C : Type*} [Fintype ι] [LinearOrder ι]

abbrev Values (ι κ C : Type*) := κ → (ι → ℕ) → C

structure Rows (ι κ ρ C : Type*) [Fintype ι] where
  len : ρ → ℕ
  tag : (r : ρ) → Fin (len r) → κ
  shift : (r : ρ) → Fin (len r) → ι → ℕ
  degree : ρ → ℕ
  upper : ∀ r, degree r ≤ 56
  homogeneous : ∀ r j, wt (shift r j) + 43 = degree r
  test : (r : ρ) → (Fin (len r) → C) → Prop

def Sat (R : Rows ι κ ρ C) (t : ℕ) (g : Values ι κ C) : Prop :=
  ∀ r v, wt v + R.degree r = t →
    R.test r (fun j ↦ g (R.tag r j) (fun i ↦ R.shift r j i + v i))

def Valid [Zero C] (t : ℕ) (g : Values ι κ C) : Prop :=
  ∀ k v, wt v + 43 ≠ t → g k v = 0

def Follows (b : ι → Fin 4) (t : ℕ) (f : (ι → ℕ) → Values ι κ C)
    (g : Values ι κ C) : Prop :=
  ∀ u k v, table b u → wt v + 43 = t →
    g k (fun i ↦ u i + v i) = f u k v

variable {b : ι → Fin 4} {p : ℕ} {R : Rows ι κ ρ C}
  {f : (ι → ℕ) → Values ι κ C} {g : Values ι κ C}

theorem transfer (N : Fintype.card ι = 43) (hp : 21 ≤ p)
    (hf : ∀ u, table b u → Sat R (7*p) (f u))
    (hg : Follows b (7*p) f g) : Sat R (7*(p+1)) g := by
  intro r v hv
  have hr := R.upper r
  obtain ⟨u,hu,hle⟩ := cover N b (show 95 ≤ wt v by omega)
  let w := fun i ↦ v i - u i
  have hw : wt w + 7 = wt v := by
    have h := residual hle
    rw [packetWt hu] at h
    exact h
  have eq (j : Fin (R.len r)) :
      g (R.tag r j) (fun i ↦ R.shift r j i + v i) =
        f u (R.tag r j) (fun i ↦ R.shift r j i + w i) := by
    have h0 := R.homogeneous r j
    rw [← hg u _ _ hu (by rw [wtAdd]; omega)]
    congr 1
    funext i
    have h := hle i
    unfold w
    omega
  rw [funext eq]
  exact hf u hu r w (by omega)

variable [Zero C]

theorem unique {g' : Values ι κ C} (N : Fintype.card ι = 43) (hp : 21 ≤ p)
    (hg : Valid (7*(p+1)) g) (hg' : Valid (7*(p+1)) g')
    (hm : Follows b (7*p) f g) (hm' : Follows b (7*p) f g') :
    g = g' := by
  funext k v
  by_cases hv : wt v + 43 = 7*(p+1)
  · obtain ⟨u,hu,hle⟩ := cover N b (show 95 ≤ wt v by omega)
    have h := residual hle
    rw [packetWt hu] at h
    let w := fun i ↦ v i - u i
    have hw : wt w + 43 = 7*p := by unfold w; omega
    have he : v = fun i ↦ u i + w i := funext fun i ↦ (Nat.add_sub_of_le (hle i)).symm
    rw [he,hm _ _ _ hu hw,hm' _ _ _ hu hw]
  · rw [hg k v hv,hg' k v hv]

end Seventh
