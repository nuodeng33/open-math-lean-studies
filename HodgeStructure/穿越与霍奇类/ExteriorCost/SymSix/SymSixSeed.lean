import SymSixLower

namespace SymCost
open Finset

def firstHalf : Point 6 := {0,1,2}

structure Seed (α : Type) [Fintype α] (r D k : ℕ) where
  size : Fintype.card α = 2*D
  row : α → Vec 6
  bound : ∀ i, Bounded (row i)
  perm : ∀ σ : Equiv.Perm (Fin 6), ∃ ρ : Equiv.Perm α,
    ∀ j, row (ρ j) = row j ∘ σ
  opp : ∃ ρ : Equiv.Perm α, ∀ j, row (ρ j) = -(row j)
  chosen : Finset α
  degree : #chosen=k
  weight : ∀ i, ∑ j ∈ chosen, row j i = r*vector firstHalf i

variable {r D k a b c : ℕ} {α β : Type} [Fintype α] [Fintype β]

def Seed.sum (x : Seed α r D k) (y : Seed β a b c) :
    Seed (α ⊕ β) (r+a) (D+b) (k+c) where
  size := by rw [Fintype.card_sum,x.size,y.size,Nat.mul_add]
  row := Sum.elim x.row y.row
  bound := by
    rintro (i|i)
    · exact x.bound i
    · exact y.bound i
  perm σ := by
    obtain ⟨g,hg⟩ := x.perm σ
    obtain ⟨f,hf⟩ := y.perm σ
    refine ⟨Equiv.sumCongr g f,?_⟩
    rintro (i|i)
    · exact hg i
    · exact hf i
  opp := by
    obtain ⟨g,hg⟩ := x.opp
    obtain ⟨f,hf⟩ := y.opp
    refine ⟨Equiv.sumCongr g f,?_⟩
    rintro (i|i)
    · exact hg i
    · exact hf i
  chosen := x.chosen.disjSum y.chosen
  degree := by rw [card_disjSum,x.degree,y.degree]
  weight i := by
    rw [sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr,x.weight i,y.weight i,Nat.cast_add,add_mul]

theorem Seed.read (x : Seed α r D k) (P : Point 6) :
    ∃ J : Finset α, P ∈ cloud 6 3 → #J=k ∧
      ∀ i, ∑ j ∈ J, x.row j i = r*vector P i := by
  by_cases hp : P ∈ cloud 6 3
  · have he : #P=#firstHalf := (cloud_iff.mp hp).trans (by decide)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq firstHalf P he.symm
    obtain ⟨ρ,hρ⟩ := x.perm σ.symm
    refine ⟨x.chosen.map ρ.toEmbedding,fun _ => ⟨by rw [card_map,x.degree],fun i => ?_⟩⟩
    rw [sum_map,← hσ]
    have hu := sign_perm firstHalf σ.symm
    rw [Equiv.symm_symm] at hu
    rw [← hu]
    simp only [Equiv.coe_toEmbedding,hρ,Function.comp_apply,x.weight]
  · exact ⟨∅,fun h => (hp h).elim⟩

def Possible (r D k : ℕ) : Prop := ∃ α : Type, ∃ _f : Fintype α, Nonempty (Seed α r D k)

theorem seed_supply (x : Seed α r D k) : Possible r D k :=
  ⟨α,inferInstance,⟨x⟩⟩

theorem combine_seed (h₁ : Possible r D k) (h₂ : Possible a b c) :
    Possible (r+a) (D+b) (k+c) := by
  obtain ⟨α,f,⟨x⟩⟩ := h₁
  obtain ⟨β,g,⟨y⟩⟩ := h₂
  exact seed_supply (x.sum y)

def WithRows (Q : Vec 6 → Prop) (r D k : ℕ) : Prop :=
  ∃ α : Type, ∃ _f : Fintype α, ∃ x : Seed α r D k, ∀ i,Q (x.row i)

theorem with_sum {Q : Vec 6 → Prop} (h₁ : WithRows Q r D k) (h₂ : WithRows Q a b c) :
    WithRows Q (r+a) (D+b) (k+c) := by
  obtain ⟨α,f,x,hx⟩ := h₁
  obtain ⟨β,g,y,hy⟩ := h₂
  refine ⟨α ⊕ β,inferInstance,x.sum y,?_⟩
  rintro (i|i)
  · exact hx i
  · exact hy i

theorem seed_with {Q : Vec 6 → Prop} (hx : WithRows Q r D k) :
    ∃ w : Common 6 3 r D k, Uniform w ∧ ∀ i, Q (w.row i) := by
  classical
  obtain ⟨α,f,x,hh⟩ := hx
  choose J hJ using x.read
  let e : Fin (2*D) ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin,x.size])
  let active := fun i => (cloud 6 3).filter fun P => e i ∈ J P
  have he (P : Point 6) (hp : P ∈ cloud 6 3) :
      (univ.filter fun i => P ∈ active i) = (J P).map e.symm.toEmbedding := by
    ext
    simp [active,hp,mem_map_equiv]
  refine ⟨⟨x.row ∘ e,active,fun j => x.bound _,fun _ => filter_subset _ _,?_,?_⟩,⟨?_,?_⟩,fun _ => hh _⟩
  · intro P hp
    rw [he P hp,card_map,(hJ P hp).1]
  · intro P hp i
    rw [he P hp,sum_map]
    simpa using (hJ P hp).2 i
  · intro σ
    obtain ⟨ρ,hρ⟩ := x.perm σ
    refine ⟨(e.trans ρ).trans e.symm,?_⟩
    intro j
    simpa using hρ (e j)
  · obtain ⟨ρ,hρ⟩ := x.opp
    refine ⟨(e.trans ρ).trans e.symm,?_⟩
    intro j
    simpa using hρ (e j)

theorem seed_coverage (hx : Possible r D k) : ∃ w : Common 6 3 r D k, Uniform w := by
  obtain ⟨α,f,⟨x⟩⟩ := hx
  obtain ⟨w,hw,_⟩ := seed_with (Q:=fun _ => True) (r:=r) (D:=D) (k:=k)
    ⟨α,f,x,fun _ => trivial⟩
  exact ⟨w,hw⟩

end SymCost
