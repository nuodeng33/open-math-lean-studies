import CycleResponse

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}


/-- One single menu, chosen before the number of future requests is known. -/
def Forever (r m e b j : ℕ) : Prop :=
  ∃ T : Finset (All r × Profile r), T.Nonempty ∧ T.card ≤ j ∧
    ∀ n : ℕ, ∃ x ∈ T, ∀ z : All r × Profile r, ∀ c : ℕ,
      Pay (spectrum z.1) m z.2 (b+n) c → Pay (spectrum x.1) m x.2 (b+n) (c+e)

theorem repeat_ends (F : Modes r) (hr : 2 ≤ r) (h : Returns F r) (x : Profile r)
    {e : ℕ} (he : Ends F x e n) (k : ℕ) : Ends F x e (n+r*k) := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    intro i hi hu
    let z : Fin r := ⟨0,by omega⟩
    rw [Nat.mul_succ r k,show n+(r*k+r)+i=n+r*k+i+r by omega]
    calc
      _ = (F.a z)^r * read F x (n+r*k+i) := by
        rw [read,read,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_add, h j z]
        ring
      _ = 0 := by rw [ih _ hi hu,mul_zero]

theorem forever_iff (hr : 2 ≤ r) (hm : r ≤ m) (b e j : ℕ) (hj : 0 < j) :
    Forever r m e b j ↔ r ≤ j*(e+1) := by
  constructor
  · rintro ⟨T,ht,hc,h⟩
    have hs : Covers (slack (@spectrum r) m e b r) j := ⟨T,ht,hc,fun i => h i.val⟩
    simpa using (continuum_cover hr hm b r e j hj).mp hs
  intro h
  obtain ⟨a,ha⟩ := circle hr le_rfl
  let F := fun _ : Unit => spectrum a
  have hp : Returns (F ()) r := (ha r).mpr dvd_rfl
  obtain ⟨T,ht,hc,he⟩ := periodic_upper (N := r) (e := e) F hr hm () hp hj
    ((min_le_left _ _).trans h) b
  let map (x : Unit × Profile r) := (a,x.2)
  refine ⟨T.image map,ht.image _,card_image_le.trans hc,?_⟩
  intro n
  let i : Fin r := ⟨n%r,Nat.mod_lt _ (by omega)⟩
  obtain ⟨x,hx,hx'⟩ := he i
  have hh := (slack_iff F hr hm x i).mp hx'
  have hrepeat := repeat_ends (spectrum a) hr hp x.2 hh (n/r)
  have heq : b+i.val+r*(n/r)=b+n := by
    change b+n%r+r*(n/r)=_
    rw [Nat.add_assoc,Nat.mod_add_div]
  rw [heq] at hrepeat
  refine ⟨map x,mem_image_of_mem _ hx,?_⟩
  let z : Fin (n+1) := ⟨n,by omega⟩
  exact (slack_iff (b := b) (e := e) spectrum hr hm (map x) z).mpr hrepeat

theorem forty_two_forever (e j b : ℕ) (hj : 0 < j) :
    Forever 42 42 e b j ↔ 42 ≤ j*(e+1) :=
  forever_iff (by decide) (by decide) b e j hj

end Renewal
end SpectralMenu
end
