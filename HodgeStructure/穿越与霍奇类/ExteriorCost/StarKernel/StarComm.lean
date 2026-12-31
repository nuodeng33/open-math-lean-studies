import StarProduct

namespace StarKernel

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {q : Form V} {b a u c d : V}

def loop (q : Form V) (b a u c d x : V) : V :=
  three q b a c d (three q b u c d (three q b a c d (three q b u c d x)))

theorem loop_act (h : Four q b a u c d) (x : V) :
    loop q b a u c d x = x + (2*q (axis b a u c d) x) • (a-u) +
      (8*q (axis b a u c d) x - 2*q (a-u) x) • axis b a u c d := by
  obtain ⟨he,hew,hw⟩ := axis_pair h
  have hwe : q (a-u) (axis b a u c d) = 0 := by rw [h.left.symm,hew]
  unfold loop
  rw [product h,product h]
  simp only [step,map_add,map_smul,smul_eq_mul,he,hew,hwe,hw]
  module

def diff (q : Form V) (b a u c d x : V) : V := loop q b a u c d x - x

theorem diff_val (h : Four q b a u c d) (x : V) :
    diff q b a u c d x = (2*q (axis b a u c d) x) • (a-u) +
      (8*q (axis b a u c d) x - 2*q (a-u) x) • axis b a u c d := by
  unfold diff
  rw [loop_act h]
  module

theorem square (h : Four q b a u c d) (x : V) :
    diff q b a u c d (diff q b a u c d x) =
      (16*q (axis b a u c d) x) • axis b a u c d := by
  obtain ⟨he,hew,hw⟩ := axis_pair h
  have hwe : q (a-u) (axis b a u c d) = 0 := by rw [h.left.symm,hew]
  simp only [diff_val h,map_add,map_smul,smul_eq_mul,he,hew,hwe,hw]
  module

theorem nil3 (h : Four q b a u c d) (x : V) :
    diff q b a u c d (diff q b a u c d (diff q b a u c d x)) = 0 := by
  obtain ⟨he,hew,_⟩ := axis_pair h
  rw [square h]
  simp only [diff,loop_act h,map_add,map_sub,map_smul,smul_eq_mul,he,hew]
  module

theorem not_nil2 (h : Four q b a u c d) (x : V)
    (hx : q (axis b a u c d) x ≠ 0) :
    diff q b a u c d (diff q b a u c d x) ≠ 0 := by
  have he : axis b a u c d ≠ 0 := by
    intro he'
    apply hx
    rw [he',map_zero,LinearMap.zero_apply]
  rw [square h]
  exact smul_ne_zero (mul_ne_zero (by decide) hx) he

theorem shift (h : Four q b a u c d) (t : ℚ) :
    loop q b a u c d (a+t • axis b a u c d) =
      a + (t+4) • axis b a u c d := by
  obtain ⟨he,hew,_⟩ := axis_pair h
  have hwe : q (a-u) (axis b a u c d) = 0 := by rw [h.left.symm,hew]
  have ha : q (axis b a u c d) a = 0 := by
    rw [h.left.symm]
    simp only [axis,map_add,h.left.symm a b,h.left.ba,h.left.aa,h.left.ac,h.left.ad,h.au]
    ring
  have hw : q (a-u) a = -2 := by
    rw [h.left.symm, map_sub,h.left.aa,h.au,sub_zero]
  rw [loop_act h]
  simp only [map_add,map_smul,smul_eq_mul,ha,he,hwe,hw]
  module

theorem repetitions (h : Four q b a u c d) (n : ℕ) :
    (loop q b a u c d)^[n] a = a + (4*n : ℚ) • axis b a u c d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,shift h,Nat.cast_succ]
    module

theorem orbit_injective (h : Four q b a u c d) (he : axis b a u c d ≠ 0) :
    Function.Injective (fun n : ℕ => (loop q b a u c d)^[n] a) := by
  intro m n hm
  simp only [repetitions h,add_right_inj] at hm
  have hv := smul_left_injective ℚ he hm
  have hn : (m : ℚ) = (n : ℚ) := mul_left_cancel₀ (by decide : (4:ℚ) ≠ 0) hv
  exact Nat.cast_injective hn

end StarKernel
