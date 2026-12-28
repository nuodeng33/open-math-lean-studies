import PrefixTwentyNumerator
noncomputable section
open Polynomial
namespace MF25.PrefixTwenty
namespace Data
variable (s : Data) (x : ℝ)
def rz := x+s.z₀
def ry := s.ybar.poly.eval x / x
def rl := s.θ.u*s.ry x+s.θ.v*s.rz x+s.θ.w
def rd1 := s.rz x-s.h/2
def rd0 := s.ry x+((s.rz x-s.h)^2-s.W.coeff 8)/2
def rhs (i : ℕ) := s.R.coeff i+s.W.coeff (i-2)+2*s.rd1 x*s.W.coeff (i-1)+2*s.rd0 x*s.W.coeff i+(if i=3 then 1 else 0)*s.rd1 x+(if i=4 then 1/4 else 0)
def rb := (s.rhs x 8-(s.ry x)^2-2*s.rz x*s.rl x)/2
def rc := (s.rhs x 7-2*s.rz x*s.rb x-2*s.ry x*s.rl x)/2
def r3 := s.rhs x 3-2*s.rb x*s.rc x
def r4 := s.rhs x 4-(s.rb x)^2-2*s.rl x*s.rc x
def r5 := s.rhs x 5-2*s.ry x*s.rc x-2*s.rb x*s.rl x
def r6 := s.rhs x 6-2*s.rz x*s.rc x-2*s.rb x*s.ry x-(s.rl x)^2
def residual := s.r3 x -s.θ.u*s.r4 x-s.θ.v*s.r5 x-s.θ.w*s.r6 x

theorem evY (hx : x≠0) : s.ybar.poly.eval x=x*s.ry x := by unfold ry; field_simp
set_option linter.unusedSimpArgs false in
theorem evz : (s.z).poly.eval x=s.rz x := by
  unfold rz
  simp only [z, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X]
set_option linter.unusedSimpArgs false in
theorem evlbar (hx : x≠0) : (s.lbar).poly.eval x=x*s.rl x := by
  unfold rl
  simp only [lbar, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evdlin : (s.dlin).poly.eval x=s.rd1 x := by
  unfold rd1
  simp only [dlin, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x]
set_option linter.unusedSimpArgs false in
theorem evdbar (hx : x≠0) : (s.dbar).poly.eval x=x*s.rd0 x := by
  unfold rd0
  simp only [dbar, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evextra (i : ℕ) : (s.extra i).poly.eval x=(if i=3 then 1 else 0)*s.rd1 x+(if i=4 then 1/4 else 0) := by
  simp only [extra, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evdlin s x]
set_option linter.unusedSimpArgs false in
theorem evHbar (hx : x≠0) (i : ℕ) : (s.Hbar i).poly.eval x=x*s.rhs x i := by
  unfold rhs
  simp only [Hbar, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evbbar (hx : x≠0) : (s.bbar).poly.eval x=x^2*s.rb x := by
  unfold rb
  simp only [bbar, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evcbar (hx : x≠0) : (s.cbar).poly.eval x=x^2*s.rc x := by
  unfold rc
  simp only [cbar, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evbbar s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evj3 (hx : x≠0) : (s.j3).poly.eval x=x^4*s.r3 x := by
  unfold r3
  simp only [j3, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evbbar s x hx, evcbar s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evj4 (hx : x≠0) : (s.j4).poly.eval x=x^4*s.r4 x := by
  unfold r4
  simp only [j4, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evbbar s x hx, evcbar s x hx, evj3 s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evj5 (hx : x≠0) : (s.j5).poly.eval x=x^4*s.r5 x := by
  unfold r5
  simp only [j5, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evbbar s x hx, evcbar s x hx, evj3 s x hx, evj4 s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evj6 (hx : x≠0) : (s.j6).poly.eval x=x^4*s.r6 x := by
  unfold r6
  simp only [j6, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evbbar s x hx, evcbar s x hx, evj3 s x hx, evj4 s x hx, evj5 s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem evnum (hx : x≠0) : (s.num).poly.eval x=x^4*s.residual x := by
  unfold residual
  simp only [num, Box.add, Box.sub, Box.mul, Box.raise, Box.scale, cn, ind, eval_mul, eval_add, eval_sub, eval_C, eval_X, evz s x, evlbar s x hx, evdlin s x, evdbar s x hx, evextra s x, evHbar s x hx, evbbar s x hx, evcbar s x hx, evj3 s x hx, evj4 s x hx, evj5 s x hx, evj6 s x hx, evY s x hx]
  ring
set_option linter.unusedSimpArgs false in
theorem row9 (hx : x≠0) :
    2*(s.rz x+s.θ.u-s.h)*s.ry x =
    s.R.coeff 9+s.W.coeff 7+2*(s.rz x-s.h/2)*s.W.coeff 8+s.h*((s.rz x-s.h)^2-s.W.coeff 8)-2*(s.θ.v*s.rz x+s.θ.w) := by
  have h : s.rz x+s.θ.u-s.h=x := by unfold rz z₀; ring
  rw [h]
  unfold ry
  field_simp
  simp only [ybar, Box.add, Box.mul, Box.scale, Box.raise, cn, ind,eval_mul,eval_add,eval_C,eval_X,rz,pole,z₀]
  ring
theorem legal_rows (hd : s.delta ≠ 0) (ha : s.h/2-5*s.θ.u/4 ≠ 0) (hp : s.pole ≠ 0) :
    ∃ x : ℝ, x ≠ 0 ∧ s.residual x = 0 := by
  obtain ⟨x,hx,hn⟩:=s.legal_root hd ha hp
  rw [evnum s x hx] at hn
  exact ⟨x,hx,(mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hx)⟩
#print axioms legal_rows
end Data
end MF25.PrefixTwenty
