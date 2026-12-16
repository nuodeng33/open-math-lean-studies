import ParitySameSignTilt
import ParityAligned

/-! Actual transverse drift feeding the tilted no-mixing lemma. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open Mixed Filter Finset SingleTail
open scoped Topology
attribute [local irreducible] live
set_option maxHeartbeats 900000

variable {η : ℝ} {Y : ℕ → State} {U : Hidden} {t : Site} {A B : Finset Site} {j : ℕ}

def transverse (Y : ℕ → State) (U l : Hidden) (j n : ℕ) :=
  dot l (u (Y (J j n))-U)

theorem Aligned.transverse_step (h : Aligned η Y U t A B j) (l : Hidden) :
    ∀ᶠ n in atTop,
      transverse Y U l j (n+1)-transverse Y U l j n =
        η*(P Y j n*(label t*dot l (gradient (Y (J j n)) A)) -
          N Y j n*(label t*dot l (gradient (Y (J j n+1)) (mid Y j n)))) := by
  filter_upwards [h.pos,h.neg,h.low] with n hp hn hm
  have h₀ : u (Y (J j n+1)) = u (Y (J j n)) +
      (η*a (Y (J j n))) • gradient (Y (J j n)) A := by
    rw [h.hy (J j n), hidden_step_gradient]
    rw [show live L (u (Y (J j n)))=A from hm]
  have h₁ : u (Y (J j (n+1))) = u (Y (J j n+1)) +
      (η*a (Y (J j n+1))) • gradient (Y (J j n+1)) (mid Y j n) := by
    rw [J_next,show J j n+2=J j n+1+1 by omega,h.hy (J j n+1),hidden_step_gradient]
    rfl
  unfold transverse
  rw [dot_sub_right,dot_sub_right,h₁,dot_add_right,dot_smul_right]
  rw [show dot l (u (Y (J j n+1))) = _ by rw [h₀,dot_add_right,dot_smul_right]]
  rw [oriented_as_amplitude hp,oriented_as_neg_amplitude hn]
  unfold P N amplitude
  ring

theorem Aligned.transverse_limit (h : Aligned η Y U t A B j) (l : Hidden) :
    Tendsto (transverse Y U l j) atTop (𝓝 0) := by
  have hC : Continuous (fun x : Hidden => dot l (x-U)) := by unfold dot; fun_prop
  have hh := (hC.tendsto U).comp (h.hu.comp (J_tendsto j))
  simpa [transverse,dot] using hh

theorem Aligned.transverse_bound (h : Aligned η Y U t A B j) (l : Hidden)
    (h₀ : dot l (gradient0 A)=0)
    (h₁ : label t*dot l (gradient0 B)<0) :
    ∃ gain>0, (∀ᶠ n in atTop, mid Y j n=B →
      gain*P Y j n ≤ transverse Y U l j (n+1)-transverse Y U l j n) ∧
      ∀ ε>0, ∀ᶠ n in atTop, mid Y j n=A →
        -ε*P Y j n ≤ transverse Y U l j (n+1)-transverse Y U l j n := by
  obtain ⟨lo,hi,hlo,hhi,hR⟩ := h.ratio
  let d := -(label t*dot l (gradient0 B))/2
  let gain := η*lo*d/2
  have hd : 0 < d := by unfold d; linarith only [h₁]
  have hg : 0 < gain := by unfold gain; exact div_pos (mul_pos (mul_pos h.he hlo) hd) (by norm_num)
  have hCont : Continuous (fun x : Hidden => label t*dot l x) := by unfold dot; fun_prop
  have hFA (r : ℝ) (hr : 0<r) : ∀ᶠ k in atTop,
      |label t*dot l (gradient (Y k) A)|<r := by
    have hh := ((hCont.tendsto _).comp (gradient_limit h.ha h.hu A)).abs
    simp only [h₀,mul_zero,abs_zero] at hh
    exact hh.eventually (gt_mem_nhds hr)
  have hFB : ∀ᶠ k in atTop, label t*dot l (gradient (Y k) B) < -d := by
    have hh : Tendsto (fun n => label t*dot l (gradient (Y n) B)) atTop
        (𝓝 (label t*dot l (gradient0 B))) := (hCont.tendsto _).comp (gradient_limit h.ha h.hu B)
    exact hh.eventually (gt_mem_nhds (by unfold d; linarith only [h₁] : label t*dot l (gradient0 B) < -d))
  have hJ := J_tendsto j
  have hJ₁ : Tendsto (fun n => J j n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hJ
  refine ⟨gain,hg,?_,?_⟩
  · have htol : 0<lo*d/2 := by positivity
    filter_upwards [h.transverse_step l,hR,hJ.eventually (hFA _ htol),hJ₁.eventually hFB]
      with n hEq hr hPA hMB hmask
    rw [hmask] at hEq
    have hA := mul_le_mul_of_nonneg_left (abs_lt.mp hPA).1.le (h.Ppos n).le
    have hn : 0 < N Y j n := abs_pos.mpr (h.ha0 _)
    have hB := mul_le_mul_of_nonneg_left hMB.le hn.le
    have hL := mul_le_mul_of_nonneg_right hr.1 hd.le
    unfold gain
    have hk : lo*d/2*P Y j n ≤ P Y j n*(label t*dot l (gradient (Y (J j n)) A)) -
      N Y j n*(label t*dot l (gradient (Y (J j n+1)) B)) := by nlinarith only [hA,hB,hL]
    rw [hEq]
    convert mul_le_mul_of_nonneg_left hk h.he.le using 1 <;> ring
  · intro ε hε
    let r := ε/(η*(1+hi))
    have hr : 0 < r := div_pos hε (mul_pos h.he (by linarith only [hhi]))
    have hmul : η*(1+hi)*r=ε := by unfold r;field_simp [h.he.ne']
    filter_upwards [h.transverse_step l,hR,hJ.eventually (hFA r hr),hJ₁.eventually (hFA r hr)]
      with n hEq hRat hPA hMA hmask
    rw [hmask] at hEq
    have hA := mul_le_mul_of_nonneg_left (abs_lt.mp hPA).1.le (h.Ppos n).le
    have hB := mul_le_mul_of_nonneg_left (abs_lt.mp hMA).2.le
      (show 0 ≤ N Y j n from abs_nonneg _)
    have hL := mul_le_mul_of_nonneg_right hRat.2.1 hr.le
    have hk : -((1+hi)*r)*P Y j n ≤ P Y j n*(label t*dot l (gradient (Y (J j n)) A)) -
      N Y j n*(label t*dot l (gradient (Y (J j n+1)) A)) := by nlinarith only [hA,hB,hL]
    rw [hEq]
    convert mul_le_mul_of_nonneg_left hk h.he.le using 1
    linear_combination (P Y j n)*hmul

#print axioms Aligned.transverse_step
#print axioms Aligned.transverse_bound
end MAIS.CoinLine.Parity.Sparse

