import TrioAtom
namespace TrioBox
open TrioCore TrioAtom

theorem expensive {d : ℤ} (hd : 3 ≤ d) :
    atom d (pair d) ∧ d^4 ≤ cost d (pair d) := by
  refine ⟨primitive hd,?_⟩
  have h := (TrioCost.sandwich hd (pair d)).1
  simp only [pair,abs_neg,abs_of_nonneg (sq_nonneg d),abs_of_nonneg (sq_nonneg (d+1)),abs_zero] at h
  have h' := mul_nonneg (sq_nonneg d) (sq_nonneg (d+1))
  unfold pair
  linarith only [h,h']

theorem oneSide {d t x : ℤ} (hd : 3 ≤ d) (h : x ≤ 4*d^2)
    (h0 : 0 ≤ t) (h1 : t ≤ 3) : x*(d+t)^2 ≤ 16*d^4 := by
  have hh : (d+t)^2 ≤ 4*d^2 := by nlinarith
  have he := mul_le_mul h hh (sq_nonneg _) (show 0 ≤ 4*d^2 by nlinarith)
  linarith only [he]

theorem reverseBound {d x t : ℤ} (hd : 3 ≤ d)
    (h : -48*d^4 ≤ x*(d+t)^2) (h0 : 0 ≤ t) : -48*d^2 ≤ x := by
  have hu : d^2 ≤ (d+t)^2 := by nlinarith
  have hm := mul_le_mul_of_nonpos_left hu (show -48*d^2 ≤ 0 by nlinarith)
  apply le_of_mul_le_mul_right _ (show 0 < (d+t)^2 by nlinarith)
  linarith only [h,hm]

theorem upperBox {d : ℤ} (hd : 3 ≤ d) (v : Row) (h : relation d v)
    (hu : ∀ i, coord v i ≤ 4*d^2) : small (48*d^2) v := by
  have a := hu 0
  have b := hu 1
  have c := hu 2
  have e := hu 3
  simp [coord] at a b c e
  have ha := oneSide (t:=0) hd a (by omega) (by omega)
  rw [add_zero] at ha
  have hb := oneSide (t:=1) hd b (by omega) (by omega)
  have hc := oneSide (t:=2) hd c (by omega) (by omega)
  have he := oneSide (t:=3) hd e (by omega) (by omega)
  unfold relation balance at h
  have la := reverseBound (t:=0) (x:=v.a) hd (by rw [add_zero];linarith) (by omega)
  have lb := reverseBound (t:=1) (x:=v.b) hd (by linarith) (by omega)
  have lc := reverseBound (t:=2) (x:=v.c) hd (by linarith) (by omega)
  have le := reverseBound (t:=3) (x:=v.e) hd (by linarith) (by omega)
  simp only [small,abs_le]
  omega

theorem wtBound {d : ℤ} (hd : 3 ≤ d) (i : Fin 4) : 0 < wt d i ∧ wt d i ≤ 4*d^2 := by
  have hi : (i.val:ℤ) ≤ 3 := by omega
  have hl : (0:ℤ) ≤ i.val := by omega
  unfold wt
  constructor <;> nlinarith

end TrioBox
