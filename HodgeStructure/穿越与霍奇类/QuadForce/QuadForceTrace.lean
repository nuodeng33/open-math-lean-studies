import QuadForceInvariant

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)

variable {J : Type*} [Fintype J] {p q : J → V}

theorem full_frame [FiniteDimensional K V] :
    ∃ u v : Fin (Module.finrank K V) → V, (∀ z, (∑ i, B.b (u i) z • v i) = z) ∧ ∀ i, B.b (u i) (v i) = 1 := by
  let f := Module.finBasis K V
  have hp : ∀ i, ∃ u, B.b u = f.coord i := fun i => dual_surjective B (f.coord i)
  choose u hu using hp
  refine ⟨u, f, fun z => ?_,fun i => ?_⟩
  · simp only [hu,Module.Basis.coord_apply,Module.Basis.sum_repr]
  · rw [hu]
    rw [← Module.Basis.coe_dualBasis]
    rw [Module.Basis.dualBasis_apply_self,ite_eq_left rfl]

theorem trace_one (h : ∀ z, (∑ i, B.b (p i) z • q i) = z) (x y : V) :
    (∑ i, B.b x (p i) * B.b y (q i)) = B.b x y := by
  have hr := congrArg (B.b x) (reverse_frame B h y)
  simp only [map_sum,map_smul,smul_eq_mul] at hr
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans hr

theorem trace_two (h : ∀ z, (∑ i, B.b (p i) z • q i) = z) (x y : V) :
    (∑ i, B.b (p i) y * B.b x (q i)) = B.b x y := by
  have hr := congrArg (B.b x) (h y)
  simpa only [map_sum,map_smul,smul_eq_mul] using hr

end QuadForce
