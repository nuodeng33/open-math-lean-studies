import ParityValPole
import ParityValData
/-! Full two-obstruction theorem at transcendental t, with no assumptions
on curvature, eigenvalues or residue places, for integer coordinates. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


variable {ℓ : ℕ} [Fact ℓ.Prime] {U V : ℤ}

theorem line_test {x x' : Vec K} (hx : OnCut d x) (hx' : OnCut d x')
    (ha : x.1=1) (ha' : x'.1=1) (hne : x≠x')
    (h : OnCut d (walk z t G E p q x n)) (h' : OnCut d (walk z t G E p q x' n)) :
    OnCut d (walk z t G E p q (ua K) n) ∧ OnCut d (walk z t G E p q (ub d) n) := by
  let y := walk z t G E p q (ua K) n
  let w := walk z t G E p q (ub d) n
  have hlin (v : Vec K) (hv : OnCut d v) (h₁ : v.1=1)
      (hv' : OnCut d (walk z t G E p q v n)) :
      y.2.1-d*y.2.2+v.2.2*(w.2.1-d*w.2.2)=0 := by
    have he : v = (1:K) • ua K + v.2.2 • ub d := by
      rw [one_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [ua,ub,h₁,show v.2.1=d*v.2.2 from hv,mul_comm]
    have he' : walk z t G E p q v n = y + v.2.2 • w := by
      calc
        _ = walk z t G E p q ((1:K) • ua K + v.2.2 • ub d) n := congrArg (fun u => walk z t G E p q u n) he
        _ = _ := by rw [walk_affine,one_smul]
    unfold OnCut at hv'
    rw [he'] at hv'
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hv'
    linear_combination hv'
  have hd : x.2.2≠x'.2.2 := by
    intro he
    apply hne
    exact Prod.ext (ha.trans ha'.symm) (Prod.ext (by
      rw [show x.2.1=d*x.2.2 from hx,show x'.2.1=d*x'.2.2 from hx',he]) he)
  have hl := hlin x hx ha h
  have hr := hlin x' hx' ha' h'
  have hw : w.2.1-d*w.2.2=0 := by
    apply (mul_eq_zero.mp (show (x.2.2-x'.2.2)*(w.2.1-d*w.2.2)=0 by
      linear_combination hl-hr)).resolve_left (sub_ne_zero.mpr hd)
  rw [hw,mul_zero,add_zero] at hl
  exact ⟨sub_eq_zero.mp hl,sub_eq_zero.mp hw⟩

namespace WordData
variable (H : WordData ℓ G E U V p q)
include H

theorem cut (ht : Transcendental ℤ t) (hn : 0<n) {x x' : Vec K}
    (hx : OnCut (slope K G E U V) x) (hx' : OnCut (slope K G E U V) x')
    (ha : x.1=1) (ha' : x'.1=1)
    (h : OnCut (slope K G E U V) (walk z t G E p q x n))
    (h' : OnCut (slope K G E U V) (walk z t G E p q x' n)) : x=x' := by
  by_contra hne
  obtain ⟨h₁,h₂⟩ := line_test hx hx' ha ha' hne h h'
  apply by_residue ht ℓ
  intro L _ _ _ P T hT ht'
  have hw := H.common P hT
  obtain ⟨hd,hδ,_⟩ := H.cut_data P
  by_cases hz : z∈P.V
  · obtain ⟨Z,hZ⟩ := P.reduce hz
    obtain ⟨α,β,hs⟩ := H.spec L Z ht'
    exact hw.finite_line hZ hs hd hδ hn h₁ h₂
  · have hz₀ : z≠0 := by rintro rfl;exact hz P.V.zero_mem
    exact hw.pole_line hz₀ (P.inv_zero_of_out hz) hd hn h₁

theorem no_loop (H' : WordData ℓ G E U V p' q') (ht : Transcendental ℤ t)
    (hn : 3≤n) (hD : (D:K)≠0) (hp : ∀ j, p j=p' j+D*u j) (hq : ∀ j, q j=q' j+D*v j)
    (hv : (v 0:ZMod ℓ)≠0) (hu₁ : u 1=0) (hv₁ : v 1=0)
    (hfirst : hit (G:K) E (u 0) (v 0) x=0)
    (hx : OnCut (slope K G E U V) x) (ha : x.1=1)
    (hl : Returns z t G E p q x n) (hl' : Returns z t G E p' q' x n) : False := by
  apply by_residue ht ℓ
  intro L _ _ _ P T hT ht'
  have hw := H.common P hT
  have hw' := H'.common P hT
  obtain ⟨hd,hδ,had⟩ := H.cut_data P
  by_cases hz : z∈P.V
  · obtain ⟨Z,hZ⟩ := P.reduce hz
    obtain ⟨α,β,hs⟩ := H.spec L Z ht'
    exact hw.finite_loop hw' hZ hs hd hδ had (by omega : 2≤n) hD hp hq
      (cast_lift L hv) hu₁ hv₁ hfirst hx ha hl hl'
  · have hz₀ : z≠0 := by rintro rfl;exact hz P.V.zero_mem
    exact hw.pole_loop hw' hz₀ (P.inv_zero_of_out hz) ht' hd hδ had hn hD hp hq
      (cast_lift L hv) hu₁ hv₁ hfirst hx ha hl hl'

end WordData
#print axioms WordData.cut
#print axioms WordData.no_loop

end MAIS.CoinLine.Parity.Val
