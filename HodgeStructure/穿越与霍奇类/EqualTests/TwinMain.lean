import TwinCounter
import TwinCount
import SpokeNear

namespace LocalArity
open Polynomial Finset
noncomputable section

def linked (p q k d n : ℕ) (c e : ℤ[X]) : Prop :=
  let w := scheme p q k d false c
  let w' := scheme p q k d true e
  let L := relations w (law (q*p^n))
  let H := relations w' (law (q*p^n))
  let h := p^(q*(k+1)^2)
  let v := row (Fin (d+1)) ((p:ℤ[X])^(k+1))
  (∀ (S : Type) [CommRing S] (f : ℤ[X] →+* S), (∀ a b : S, a ∣ b ∨ b ∣ a) →
    (inputs (opposite w)).map f = (inputs (opposite w')).map f ∧
    (coefficients L).map f = (coefficients H).map f) ∧
  Nat.card (shifted L ⧸ spent L) = h ∧ Nat.card (shifted H ⧸ spent H) = h ∧
  (∀ m : ℕ, row _ (m:ℤ[X]) ∈ shifted L ∧ row _ (m:ℤ[X]) ∈ shifted H ∧
    (row _ (m:ℤ[X]) ∈ proper L ↔ p^(k+1) ∣ m) ∧
    (row _ (m:ℤ[X]) ∈ proper H ↔ p^(2*k+1) ∣ m)) ∧
  v ∈ proper L ∧ v ∉ proper H

theorem comparison {p q k d n : ℕ} (hp : p.Prime) (hq : 0 < q) (ho : Odd p)
    (hd : 0 < d) (hc : d*(k+1)+2*k ≤ n) (hk : 0 < k) (c e : ℤ[X]) :
    linked p q k d n c e := by
  refine ⟨fun S _ f h => ⟨same_tests _ _ _ _ c e f h,both_images hp hq ho hd hc c e f h⟩,
    same_size hp hq ho hd hc false c,same_size hp hq ho hd hc true e,?_,?_⟩
  · intro m
    have h1 := both_orders hp hq ho hd hc false c m
    have h2 := both_orders hp hq ho hd hc true e m
    simp only [debit,opposite_space,Bool.false_eq_true,ite_false,ite_true] at h1 h2
    simpa only [proper,Fintype.card_fin] using And.intro h1.1 (And.intro h2.1 (And.intro h1.2 h2.2))
  · have he := (counter hp hq ho hd hc hk c e).2.2
    simpa only [debit,opposite_space,proper,Fintype.card_fin] using he

theorem both_163 : Nat.Prime 163 ∧ 163 = 2*(1*3^4)+1 ∧ linked 3 1 1 1 4 2 2 :=
  ⟨by norm_num,by decide,comparison Nat.prime_three (by decide) (by decide) (by decide)
    (by decide) (by decide) _ _⟩

theorem many_pairs {p k d : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hd : 0 < d) (N : ℕ) :
    let b := d*(k+1)+2*k
    ∃ q : ℕ, 0 < q ∧ ¬p ∣ q ∧ N < q*p^b ∧ (2*(q*p^b)+1).Prime ∧
      ∀ c e : ℤ[X], linked p q k d b c e := by
  intro b
  obtain ⟨q,hq,hnd,hn,hpr⟩ := exact_prime hp (show 0 < b by unfold b; omega) N
  exact ⟨q,hq,hnd,hn,hpr,comparison hp hq ho hd le_rfl hk⟩

end
end LocalArity
