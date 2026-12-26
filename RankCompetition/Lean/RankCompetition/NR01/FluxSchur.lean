module

public import RankCompetition.NR01.FluxGridS
public import RankCompetition.NR01.FluxMatrix

/-! Recovering the Schur complement from the integer test on the disk. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem schur_nonneg (u v : ℝ) (hp : u^2+v^2+v ≤ 2) : 0 ≤ schur u v := by
  have hi := Packed.S.result u v hp
  have he : Packed.evalP (u^2) v Packed.S.terms = 15187500000 * schur u v := by
    simp only [Packed.S.terms,Packed.evalP,schur,zz,a,b,c,e,det,h,g,
      d,a0,b0,radius,curl,f1,f2,f1u,f1v,f2u,f2v,g1,g2,g1v,g2u,lam,nu]
    push_cast
    ring
  rw [he] at hi
  linarith

end RankCompetition.NR01.Flux
