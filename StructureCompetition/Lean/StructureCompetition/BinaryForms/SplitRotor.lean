module

public import StructureCompetition.BinaryForms.ArcProduct

/-! A polynomial with d projective roots is a scalar multiple of their sine product, uniformly for every chosen half-turn. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem exact_split (hp : Form d P) (hs : S.card=d) (hl : ∀ x∈S, x∈Ioc b (b+π))
    (hz : ∀ x∈S, traceForm d P x=0) :
    ∃ c : ℝ, P=c • vanishAt S := by
  subst d
  obtain ⟨t,ht,hne⟩ := (Set.Ioc_infinite
    (show b<b+π by linarith only [pi_pos])).exists_notMem_finset S
  have hv : traceForm S.card (vanishAt S) t≠0 := by
    rw [vanish_value]
    exact Finset.prod_ne_zero_iff.mpr (fun x hx => sin_ne_of_chart (hl x hx) ht
      (fun eq => hne (eq ▸ hx)))
  let c := traceForm S.card P t/traceForm S.card (vanishAt S) t
  refine ⟨c,?_⟩
  by_contra hn
  have hh : ∀ x∈insert t S, Vanishes (traceForm S.card (P-c • vanishAt S)) x 1 := by
    intro x hx
    refine ⟨?_,trivial⟩
    rw [trace_sub,trace_scale]
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hv).symm
    rw [hz _ hx,vanish_zero hx,mul_zero,sub_zero]
  have loc (x) (hx : x∈insert t S) : x∈Ioc b (b+π) := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ht
    exact hl _ hx
  have hm := RootMass.of_orders loc (w := fun _ => 1) hh le_rfl
  have hu := hm.degree (hp.sub ((vanish_form S).scale c)) (sub_ne_zero.mpr hn)
  simp [Finset.card_insert_of_notMem hne] at hu

theorem imaginary_perp (s : ℝ) : ‖Polynomial.aeval Complex.I (perpendicular s)‖=1 := by
  have he : perpendicular s=axis 1 (s+π/2) := by
    simp [perpendicular,axis,atom,cos_add_pi_div_two,sin_add_pi_div_two]
  rw [he,imaginary_axis,circle_norm]

theorem imaginary_vanishing (S : Finset ℝ) : ‖Polynomial.aeval Complex.I (vanishAt S)‖=1 := by
  rw [vanishAt,map_prod,norm_prod]
  simp [imaginary_perp]

theorem imaginary_rotor (d : ℕ) (P : ℝ[X]) :
    Polynomial.aeval Complex.I (rotor d P)=
      -Complex.I*d*Polynomial.aeval Complex.I P := by
  rw [rotor,edge,map_add,map_mul,map_sub,map_mul,map_smul,aeval_X,Complex.real_smul,
    Complex.ofReal_natCast]
  linear_combination (Polynomial.aeval Complex.I (derivative P))*Complex.I_sq

end
end StructureCompetition.BinaryForms
