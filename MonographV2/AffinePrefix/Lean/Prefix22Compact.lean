import PrefixTwentyPath
noncomputable section
namespace MF25.Prefix22
abbrev Pt := (Fin 3 → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)
abbrev u (p : Pt) := p.1 0
abbrev v (p : Pt) := p.1 1
abbrev w (p : Pt) := p.1 2
abbrev W (p : Pt) := p.2.1
abbrev R (p : Pt) := p.2.2
def qa (p : Pt) := 2*W p 10-u p
def qb (p : Pt) := -W p 9-(W p 10)^2+2*(W p 10)*u p+2*v p
def qc (p : Pt) := u p*(W p 9-(W p 10)^2)+2*w p-W p 8+W p 10*W p 9
def P3 (p : Pt) (z : ℝ) := -z^3+qa p*z^2+qb p*z+qc p
def L1 (p : Pt) (z : ℝ) := R p 9-u p*R p 10-z*R p 10
def Y0 (p : Pt) (z : ℝ) := (W p 9+2*W p 10*z-(W p 10)^2-z^2)/2
def yn (p : Pt) (z T : ℝ) := (1-T)*Y0 p z+T*R p 10/2
def ln (p : Pt) (z T : ℝ) := u p*yn p z T+(1-T)*(v p*z+w p)
def hn (p : Pt) (z T : ℝ) (i : ℕ) := T*R p i+(1-T)*(W p (i-1)+(2*z-W p 10)*W p i)
def bn (p : Pt) (z T : ℝ) := ((1-T)*hn p z T 8-(yn p z T)^2-2*z*ln p z T*(1-T))/2
def cn (p : Pt) (z T : ℝ) := ((1-T)*hn p z T 7-2*z*bn p z T-2*yn p z T*ln p z T)/2
def F (p : Pt) (z T : ℝ) :=
  (1-T)^3*hn p z T 3-2*bn p z T*cn p z T-
  u p*((1-T)^3*hn p z T 4-(bn p z T)^2-2*(1-T)*ln p z T*cn p z T)-
  v p*((1-T)^3*hn p z T 5-2*(1-T)*yn p z T*cn p z T-2*(1-T)*bn p z T*ln p z T)-
  w p*((1-T)^3*hn p z T 6-2*(1-T)^2*z*cn p z T-2*(1-T)*bn p z T*yn p z T-(1-T)^2*(ln p z T)^2)
def base : Pt :=
  ⟨fun _=>0,(fun i=>if i=11 ∨ i=9 ∨ i=2 then 1 else 0),
  (fun i=>if i=10 ∨ i=9 then -1 else if i=3 then 1 else 0)⟩
theorem at_base (z T : ℝ) :
    P3 base z = -z^3-z ∧ L1 base z = z-1 ∧
    F base z T=(1-T)^3+z*(yn base z T)^4/2 := by
  constructor
  · norm_num [P3,qa,qb,qc,u,v,w,W,R,base];ring
  constructor
  · norm_num [L1,u,R,base];ring
  · norm_num [F,bn,cn,ln,hn,u,v,w,W,R,base];ring

def bad (p : Pt) (z T : ℝ) := 0≤P3 p z*L1 p z ∧
  (1-T)*P3 p z=T*L1 p z ∧ F p z T=0

theorem good_base (z T : ℝ) (ht : T∈Set.Icc (0:ℝ) 1) : ¬bad base z T := by
  obtain ⟨h₁,h₂,h₃⟩ := at_base z T
  rintro ⟨sg,eq,van⟩
  rw [h₁,h₂] at sg eq
  rw [h₃] at van
  have hz : 0≤z := by
    by_contra! neg
    have hp : 0 < -z^3-z := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) neg.le]
    exact (not_lt_of_ge sg) (mul_neg_of_pos_of_neg hp (by linarith))
  rcases ht.2.eq_or_lt with e|lt
  · subst T
    norm_num at eq
    have ez : z=1 := by linarith
    subst z
    norm_num [yn,base,R] at van
  · have pp := pow_pos (sub_pos.mpr lt) 3
    nlinarith [mul_nonneg hz (sq_nonneg ((yn base z T)^2))]
end MF25.Prefix22
