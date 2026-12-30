module

public import LogRank.OracleAlternative

/-! Coordinates certified only at the actual words. Unobserved
parts of the cube need no response, certificate or extension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

structure Chart (J : Type) (r k : ℕ) where
  pts : J → Fin r → Bool
  use : J → Finset (Fin r)
  short : ∀ j, (use j).card ≤ k
  full : ∀ S : Finset (Fin r), S.card ≤ 2*k → ∀ b : Fin r → Bool,
    ∃ j, ∀ i ∈ S, pts j i = b i

namespace Chart
variable (T : Chart J r k)

def atWord (j : J) (b : Fin r → Bool) := ∀ i ∈ T.use j, b i = T.pts j i

def across (i : Fin r) (j z : J) :=
  ∃ b, T.atWord j (Oracle.replace b i false) ∧ T.atWord z (Oracle.replace b i true)

def conflict (j z : J) := (T.use j ∩ T.use z).filter fun i => T.pts j i ≠ T.pts z i

theorem loop (hi : i ∉ T.use j) : T.across i j j := by
  refine ⟨T.pts j,?_,?_⟩ <;> intro x hx <;>
    simp [Oracle.replace,show x ≠ i from fun e => hi (e ▸ hx)]

theorem link (h : ∀ j' ∈ T.conflict j z, j' = i)
    (hj : i ∈ T.use j → T.pts j i = false)
    (hz : i ∈ T.use z → T.pts z i = true) :
    T.across i j z := by
  let b x := if x ∈ T.use j then T.pts j x else T.pts z x
  refine ⟨b,?_,?_⟩
  · intro x hx
    by_cases he : x = i
    · subst x; simp [Oracle.replace,hj hx]
    simp [Oracle.replace,b,hx,he]
  intro x hx
  by_cases he : x = i
  · subst x; simp [Oracle.replace,hz hx]
  by_cases hm : x ∈ T.use j
  · have ha : T.pts j x = T.pts z x := by
      by_contra hn
      exact he (h _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hm,hx⟩,hn⟩))
    simp [Oracle.replace,b,he,hm,ha]
  simp [Oracle.replace,b,he,hm]

theorem sides (i : Fin r) (j : J) :
    (T.pts j i = false ∧ ∃ z, T.across i j z) ∨
    (T.pts j i = true ∧ ∃ z, T.across i z j) := by
  obtain ⟨z,hz⟩ := T.full (T.use j) ((T.short j).trans (by omega))
    (Oracle.replace (T.pts j) i (!(T.pts j i)))
  have hh {x} (hx : x ∈ T.use j) (he : x ≠ i) : T.pts z x = T.pts j x := by
    simpa [Oracle.replace,he] using hz x hx
  by_cases hi : i ∈ T.use j
  · have he := hz i hi
    simp only [Oracle.replace,ite_true] at he
    cases hj : T.pts j i
    · refine .inl ⟨rfl,z,T.link ?_ (fun _ => hj) (fun _ => by simp [he,hj])⟩
      intro x hx
      obtain ⟨hx',hn⟩ := mem_filter.mp hx
      exact Classical.byContradiction fun h => hn (hh (mem_inter.mp hx').1 h).symm
    refine .inr ⟨rfl,z,T.link ?_ (fun _ => by simp [he,hj]) (fun _ => hj)⟩
    intro x hx
    obtain ⟨hx',hn⟩ := mem_filter.mp hx
    exact Classical.byContradiction fun h => hn (hh (mem_inter.mp hx').2 h)
  cases T.pts j i
  · exact .inl ⟨rfl,j,T.loop hi⟩
  exact .inr ⟨rfl,j,T.loop hi⟩

end Chart

end LogRank.Pledge
