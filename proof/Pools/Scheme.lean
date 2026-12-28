module

public import Pools.Chain

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

structure Scheme (slots f d h r a : ℕ) (p w ρ : ℝ) where
  i : ℕ
  m : ℕ
  j : ℕ
  k : ℕ
  u : ℕ
  c : ℝ
  b₁ : ℝ
  b₂ : ℝ
  C : ℝ
  B : ℝ
  chain : Chain slots f p w d i m u c
  first : Room true j f (1/(m:ℝ)) b₁
  last : Room true k f (1/(j:ℝ)) b₂
  live : 0 < m
  previous : 0 < j
  positive : 0 < k
  enough : 2*a ≤ k
  total : i+j+k ≤ slots
  arity : 8*(h+1) ≤ u
  cp : 1 ≤ c
  loss : b₂*b₁^2*c^4 ≤ C
  ww : 1 ≤ w
  pp : 0 ≤ ρ
  scale : ((r:ℝ)+1)*ρ ≤ B
  low : 1 ≤ B*w^4
  diff : 1 ≤ ρ*w^8
  small : 2*(C*B)+((k:ℝ)*C)^(2*(h+1))*ρ^h < 1

variable {A : Type} [Fintype A] [Nonempty A] {d n r start stop f slots count h a : ℕ}
  {g fees : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {x : A → ℕ} {p w ρ : ℝ}

theorem Scheme.success (s : Scheme count f d h r a p w ρ)
    (path : Timeline fees start stop f slots g) (enough : count ≤ slots)
    (game : Branches n r fees initial states) (end' : stop ≤ n)
    (src : ∀ i, x i ∈ initial start) (cap : ∀ i, atom x i ≤ p)
    (tail : ∀ i, atom (samples x (2^d)) i ≤ ρ) :
    ∃ D M, states stop D ∧ M ⊆ D ∧ (∀ z ∈ M, r < z) ∧ a ≤ M.card ∧ ¬Repeated M (h+1) := by
  have old := Chain.run path game end' s.ww src cap (s.chain.more enough)
  obtain ⟨Ω,S,_,_,_,_,X,Y,stage,ref,cmp⟩ := path.finish game end' old s.live s.previous
    (s.total.trans enough) s.first s.last s.cp s.loss
  have bound : ∀ i, atom Y i ≤ ρ := fun i => (ref.atoms i).trans_le (tail i)
  have cost : 0 ≤ s.C := le_trans
    (mul_nonneg (mul_nonneg (zero_le_one.trans s.last.cost) (sq_nonneg _))
      (by positivity)) s.loss
  obtain ⟨ω,many,avoid⟩ := cmp.avoid s.arity bound s.pp s.scale s.low s.ww s.diff cost
    s.small (fun ω => (stage ω).1) s.enough s.positive
  obtain ⟨_,D,now,mem⟩ := stage ω
  refine ⟨D,above r (X ω),now,?_,?_,many,avoid⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hi).2

end
end MultiplicationBudget.Pools
