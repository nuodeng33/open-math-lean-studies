import RankBridge
import ForwardDiffOriginal
open MF25.DoubleOrbit.Chart Polynomial Filter Set Finset
open scoped Topology fwdDiff
namespace MF25.ChapterSix.OpenRanks
noncomputable section
def fd {R : Type*} [CommRing R] (e : Term 57) (x0 : Fin 57 → R) (d : ℕ) : R :=
  ∑ k ∈ range (d+1), (((-1:ℤ)^(d-k)*d.choose k : ℤ) : R) * e.ev (k:R) x0
theorem fd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (e : Term 57) (d : ℕ) :
    f (fd e (0 : Fin 57 → R) d) = fd e (0 : Fin 57 → S) d := by
  simp [fd, Term.ev_map, map_sum]
  rfl
theorem fd_real_eq (e : Term 57) (d : ℕ) (z : E) :
    fd e z d = Δ_[(1:ℝ)]^[d] (fun x => e.ev x z) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [fd,zsmul_eq_mul]
theorem exact_degree_guard {e : Term 57} {p : Polynomial ℝ} {d : ℕ}
    (literal : ∀ x, e.ev x (0:E) = p.eval x)
    (hcap : p.natDegree ≤ d) (h : fd e (0 : Fin 57 → ZMod 101) d ≠ 0) :
    p.natDegree = d := by
  apply le_antisymm hcap
  apply le_of_not_gt
  intro bad
  have hr : fd e (0:E) d = 0 := by
    rw [fd_real_eq, funext literal, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt bad]; rfl
  have hi : fd e (0 : Fin 57 → ℤ) d = 0 := by
    rw [← fd_map (Int.castRingHom ℝ) e d] at hr
    exact Int.cast_injective (α:=ℝ) (hr.trans (Int.cast_zero).symm)
  apply h
  rw [← fd_map (Int.castRingHom (ZMod 101)) e d, hi, map_zero]
theorem guard_nhds {e : Term 57} {p : E → Polynomial ℝ} {d : ℕ}
    (literal : ∀ z x, e.ev x z = (p z).eval x)
    (hcap : ∀ z, (p z).natDegree ≤ d) (h : fd e (0 : Fin 57 → ZMod 101) d ≠ 0) :
    {z : E | (p z).natDegree = d} ∈ 𝓝 0 := by
  have ha : ContinuousAt (fun z : E => fd e z d) 0 := by
    unfold fd
    classical
    have hc (k : ℕ) : ContinuousAt (fun z : E => e.ev (k:ℝ) z) 0 := (e.analytic _).continuousAt
    have finite (s : Finset ℕ) : ContinuousAt
        (fun z : E => ∑ k ∈ s, (((-1:ℤ)^(d-k)*d.choose k : ℤ) : ℝ) * e.ev (k:ℝ) z) 0 := by
      induction s using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | @insert a s hnot ih =>
        simp only [Finset.sum_insert hnot]
        exact (continuousAt_const.mul (hc a)).add ih
    exact finite _
  have hn : fd e (0:E) d ≠ 0 := by
    intro hr
    rw [← fd_map (Int.castRingHom ℝ) e d] at hr
    have hi := Int.cast_injective (α:=ℝ) (hr.trans (Int.cast_zero).symm)
    apply h
    rw [← fd_map (Int.castRingHom (ZMod 101)) e d,hi,map_zero]
  filter_upwards [ha.eventually_ne hn] with z hz
  apply le_antisymm (hcap z)
  apply le_of_not_gt
  intro bad
  apply hz
  rw [fd_real_eq,funext (literal z),Polynomial.fwdDiff_iter_eq_zero_of_degree_lt bad]; rfl
#print axioms guard_nhds
end
end MF25.ChapterSix.OpenRanks
