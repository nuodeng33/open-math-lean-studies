import MassWalls
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Transfer of the integral residue relations to a finite-coefficient additive group. -/
namespace MassOrder
open Finset
open scoped Classical
open MassWalls
variable {P W I B : Type*} [Fintype I] [AddCommGroup B]
  {N : ℤ} {d : I → ℤ} {r : I → P → ℤ} {x : I → B}

def faithful (r : I → P → ℤ) (x : I → B) : Prop :=
  ∀ c z : I → ℤ, (∀ p, ∑ i, c i * r i p = ∑ i, z i * r i p) →
     ∑ i, c i • x i = ∑ i, z i • x i

theorem killed (hr : faithful r x) (hexp : ∀ i, N • x i = 0) (i : I)
    (h : ∀ p, d i * (∑ j, r j p) = N * r i p) :
    d i • (∑ j, x j) = 0 := by
  let z : I → ℤ := fun j => if j = i then N else 0
  have he : ∀ p, ∑ j, d i * r j p = ∑ j, z j * r j p := by
    intro p
    rw [← mul_sum,h]
    simp [z,ite_mul]
  have hc := hr (fun _ => d i) z he
  simpa [smul_sum,z,ite_smul,hexp] using hc

theorem each (hb : ∀ p i, |r i p| ≤ d i) (hd : ∀ i, 0 < d i)
    (he : ∑ i, d i = N) (hn : ∃ p, ∑ i, r i p ≠ 0) (hm : ∀ p, N ∣ (∑ i, r i p))
    (hr : faithful r x) (hexp : ∀ i, N • x i = 0)
    (order : ∀ k : ℤ, k • (∑ i, x i) = 0 → N ∣ k)
    (i : I) (F : Fan (fun p => ∑ j, r j p) (r i) (d i) W) :
    d i = N := by
  have e := killed hr hexp (d:=d) i (relation hb hd he hn hm i F)
  have hl := Int.le_of_dvd (hd i) (order _ e)
  exact le_antisymm
    ((single_le_sum (f:=d) (fun j _ => (hd j).le) (mem_univ i)).trans_eq he) hl

theorem one (hb : ∀ p i, |r i p| ≤ d i) (hd : ∀ i, 0 < d i)
    (he : ∑ i, d i = N) (hn : ∃ p, ∑ i, r i p ≠ 0) (hm : ∀ p, N ∣ (∑ i, r i p))
    (hr : faithful r x) (hexp : ∀ i, N • x i = 0)
    (order : ∀ k : ℤ, k • (∑ i, x i) = 0 → N ∣ k)
    (F : ∀ i, Fan (fun p => ∑ j, r j p) (r i) (d i) W) :
    ∃ i : I, d i = N ∧ ∀ j : I, j = i := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero hp
  have hi := each hb hd he ⟨p,hp⟩ hm hr hexp order i (F i)
  refine ⟨i,hi,fun j => ?_⟩
  by_contra hji
  have hin : j ∈ univ.erase i := mem_erase.mpr ⟨hji,mem_univ j⟩
  have hj := single_le_sum (f:=d) (fun k _ => (hd k).le) hin
  rw [sum_erase_eq_sub (mem_univ i),he,hi,sub_self] at hj
  exact not_lt_of_ge hj (hd j)

end MassOrder
