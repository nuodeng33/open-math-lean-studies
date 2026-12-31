import SeventhRows

/-! Simultaneous exactness for the finite presentation and pole rows. -/
namespace Seventh
variable {ι κ ρ C : Type*} [Fintype ι] [LinearOrder ι] [Zero C]
  {b : ι → Fin 4} {p : ℕ} {R : Rows ι κ ρ C}
  {f : (ι → ℕ) → Values ι κ C}

theorem lift (N : Fintype.card ι = 43) (hp : 21 ≤ p)
    (hex : ∀ k, exchange b (7*(p+1)-43) (fun u ↦ f u k)) :
    ∃ g, Valid (7*(p+1)) g ∧ Follows b (7*p) f g := by
  let H := fun x : ι → ℕ ↦ fun hx : wt x + 43 = 7*(p+1) ↦
    cover N b (show 95 ≤ wt x by omega)
  let g : Values ι κ C := fun k x ↦
    if hx : wt x + 43 = 7*(p+1) then
      let v := Classical.choose (H x hx)
      f v k (fun i ↦ x i - v i)
    else 0
  refine ⟨g,?_,?_⟩
  · intro k x hx
    simp [g,hx]
  intro u k w hu hw
  let x := fun i ↦ u i + w i
  have hx : wt x + 43 = 7*(p+1) := by
    unfold x
    rw [wtAdd,packetWt hu]
    omega
  let v := Classical.choose (H x hx)
  obtain ⟨hv,hvx⟩ := Classical.choose_spec (H x hx)
  have hux (i : ι) : u i ≤ x i := Nat.le_add_right _ _
  have h1 := allEqual N (show 109 ≤ 7*(p+1)-43 by omega)
    (show wt x = 7*(p+1)-43 by omega) (hex k) hv hu hvx hux
  have hrem : (fun i ↦ x i - u i) = w := by
    funext i
    simp [x]
  change g k x = _
  unfold g
  rw [dite_eq_left hx]
  rw [hrem] at h1
  exact h1

theorem descent (N : Fintype.card ι = 43) (hp : 21 ≤ p)
    (hf : ∀ u, table b u → Sat R (7*p) (f u))
    (hex : ∀ k, exchange b (7*(p+1)-43) (fun u ↦ f u k)) :
    ∃! g, Valid (7*(p+1)) g ∧ Sat R (7*(p+1)) g ∧ Follows b (7*p) f g := by
  obtain ⟨g,hg,hm⟩ := lift N hp hex
  exact ⟨g,⟨hg,transfer N hp hf hm,hm⟩,fun _ h ↦ unique N hp h.1 hg h.2.2 hm⟩

end Seventh
