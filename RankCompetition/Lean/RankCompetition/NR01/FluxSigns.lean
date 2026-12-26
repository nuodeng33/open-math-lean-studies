module

public import RankCompetition.NR01.FluxGridH
public import RankCompetition.NR01.FluxGridLam
public import RankCompetition.NR01.FluxGridJ
public import RankCompetition.NR01.FluxMatrix

/-! Converting the integer coefficient checks back to the real fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

theorem lambda_nonneg (u v : ℝ) (hp : u^2+v^2+v ≤ 2) : 0 ≤ lam u v := by
  have hi := Packed.Lam.result u v hp
  have he : Packed.evalP (u^2) v Packed.Lam.terms = 750 * lam u v := by
    simp only [Packed.Lam.terms,Packed.evalP,lam]
    push_cast
    ring
  rw [he] at hi
  linarith

theorem h_pos (u v : ℝ) (hp : u^2+v^2+v ≤ 2) : 0 < h u v := by
  have hi := Packed.H.result u v hp
  have he : Packed.evalP (u^2) v Packed.H.terms = 750 * h u v - 1 := by
    simp only [Packed.H.terms,Packed.evalP,h,curl,g1v,g2u,lam]
    push_cast
    ring
  rw [he] at hi
  linarith

set_option maxHeartbeats 1800000 in
theorem det_pos (u v : ℝ) (hp : u^2+v^2+v ≤ 2) : 0 < det u v := by
  have hi := Packed.J.result u v hp
  have he : Packed.evalP (u^2) v Packed.J.terms = 562500 * det u v - 1 := by
    simp only [Packed.J.terms,Packed.evalP,det,h,g,g1,g2,curl,g1v,g2u,lam,nu]
    push_cast
    ring
  rw [he] at hi
  linarith

end RankCompetition.NR01.Flux
