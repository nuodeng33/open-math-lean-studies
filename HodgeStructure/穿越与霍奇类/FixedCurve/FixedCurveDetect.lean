import FixedCurveComplete

namespace FixedCurve

variable {A S V B Q : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup S] [Module ℚ S] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup Q] [Module ℚ Q]

variable {D : Diagonal A S} {G : Lines S V}
  {F : Signs D G} {T : Transfer F.flip B Q} (C : Cycles T)
variable {I : Type*} (R : Scan I Q C.tgt) (L : Pairing T)
  (hL : Function.Bijective L.src) (he : R.ambient = L.tgt)

include he in
theorem new_direction (U : Submodule ℚ A) {x : A} (orth : ∀ z ∈ U, L.src x z = 0)
    {i : I} {f : Module.Dual ℚ Q} (hf : f ∈ R.restricted i)
    (hit : f (send T x) ≠ 0) :
    ∃ q ∈ C.tgt, recover T q ∈ C.src ∧ recover T q ∉ U ∧ L.src x (recover T q) ≠ 0 := by
  obtain ⟨q,hq,eq⟩ := R.lifts _ _ hf
  rw [eq,he,adj_pair] at hit
  have h : L.src x (recover T q) ≠ 0 := fun e => hit (by rw [e,smul_zero])
  exact ⟨q,hq,recovers_cycles C hq,fun hu => h (orth _ hu),h⟩

include he hL in
theorem exists_kernel (h : C.src ≠ ⊤) :
    ∃ x : A, x ≠ 0 ∧ ∀ i, ∀ f ∈ R.restricted i, f (send T x) = 0 := by
  by_contra hn
  apply h
  apply recover_source C R L hL he
  intro x hx
  exact Classical.byContradiction (fun hne => hn ⟨x,hne,(vanishes R _).mp hx⟩)

end FixedCurve
