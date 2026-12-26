module

public import TensorFrontiers.TR10.Cubic.Upper.Check.Cup
public import TensorFrontiers.TR10.Cubic.Upper.Check.Link

/-! A finite table suffices for the five marked links and the three core entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ} {f b : Edges n} {near : Near n}
    {F : Faces n m} {p : Fin m → Fin n → ℂ} {c : Fin m → ℂ}

theorem rotate_vol (x y z : Vec) : vol x y z = vol y z x := by
  unfold vol
  ring

variable (hn : 12 ≤ n) (hc : Circuits θ F p c) (hb : cubes c p = 0)
    (hs : FullKernel θ p) (hv : ∀ u, valid F f b near u = true)
    (i : Fin 12) (hp : (∑ u, periodTerm F f i u) ≠ 0)

include hp in
def ringAt :
    (build hn hc hb hs hv).RingAt (group i)
      (vertex hn i 0) (vertex hn i 1) (vertex hn i 2) := by
  refine (build hn hc hb hs hv).ringOfFaces (vertex_tag hn i 0)
    (vertex_tag hn i 1) (vertex_tag hn i 2)
    (vertex_ne hn i (by decide) (by decide) (by decide))
    (vertex_ne hn i (by decide) (by decide) (by decide))
    (link F i) (fun u => F u 0) (fun u => F u 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u
    simp only [link,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hits_support hn hc (row_ok (hv u)) i
  · intro u _ h
    exact (by decide : (0 : Fin 4) ≠ 1) (hc.distinct u h)
  · exact fun u _ => (row_ok (hv u)).left
  · exact fun u _ => (row_ok (hv u)).right
  · intro u hu v hv'
    obtain ⟨s,rfl⟩ := support hc hv'
    obtain ⟨h₂,h₃⟩ := link_eq hn hu
    fin_cases s
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl h₂
    exact Or.inr (Or.inl h₃)
  · intro u hu
    obtain ⟨h₂,h₃⟩ := link_eq hn hu
    change c u * p u (vertex hn i 1) * p u (vertex hn i 2) * p u (F u 0) * p u (F u 1) = 1
    rw [← h₂,← h₃,← hc.inverse u,Fin.prod_univ_four]
    ring
  · intro u hu
    obtain ⟨h₂,h₃⟩ := link_eq hn hu
    change p u (F u 0) = vol (θ (vertex hn i 1)) (θ (vertex hn i 2)) (θ (F u 1))
    rw [← h₂,← h₃,hc.signed]
    exact rotate_vol (θ (F u 1)) _ _
  · intro u hu
    obtain ⟨h₂,h₃⟩ := link_eq hn hu
    change p u (F u 1) = -vol (θ (vertex hn i 1)) (θ (vertex hn i 2)) (θ (F u 0))
    rw [← h₂,← h₃,hc.signed]
    exact congrArg Neg.neg (rotate_vol (θ (F u 0)) _ _)
  change (∑ u ∈ link F i, primaryEdge f (group i) (F u 1) (F u 0)) ≠ 0
  rw [period_eq]
  exact_mod_cast hp

include hp in
theorem ring_square :
    let D := build hn hc hb hs hv
    Normalize.squareMap p c (fun u => D.A u (vertex hn i 0))
      (vertex hn i 1) (vertex hn i 2) ≠ 0 :=
  (build hn hc hb hs hv).ring_square (vertex_tag hn i 1)
    (ringAt hn hc hb hs hv i hp)

include hp in
theorem ring_trace :
    let D := build hn hc hb hs hv
    let x := vertex hn i 0
    let y := vertex hn i 1
    let z := vertex hn i 2
    (∑ u, c u * (D.A u x * p u y * p u z +
      p u x * D.A u y * p u z + p u x * p u y * D.A u z)) ≠ 0 :=
  (build hn hc hb hs hv).ring_trace (vertex_tag hn i 1)
    (ringAt hn hc hb hs hv i hp)

end TensorFrontiers.TR10.Cubic.Upper.Check
