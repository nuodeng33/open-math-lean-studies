module

public import LogRank.FibreCube

/-! Each input cube contributes at most six additive quadruples per dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


variable {v w : Fin k → B → ℝ}

theorem Independent.energy (h : Independent v) :
    (cube v).addEnergy (cube v) ≤ 6^k := by
  let P := (((cube v) ×ˢ (cube v)) ×ˢ ((cube v) ×ˢ (cube v))).filter
    fun p => p.1.1 + p.2.1 = p.1.2 + p.2.2
  let g := Function.invFun (point v)
  have hg (a) (ha : a ∈ cube v) : point v (g a) = a := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    exact congrArg _ (Function.leftInverse_invFun h.inj u)
  have hit (p : P) : point v (g p.val.1.1) + point v (g p.val.2.1) =
      point v (g p.val.1.2) + point v (g p.val.2.2) := by
    obtain ⟨hp,he⟩ := mem_filter.mp p.property
    simp only [mem_product] at hp
    rw [hg _ hp.1.1,hg _ hp.2.1,hg _ hp.1.2,hg _ hp.2.2]
    exact he
  let τ (p : P) (j : Fin k) : Tokens :=
    ⟨((g p.val.1.1 j,g p.val.1.2 j),(g p.val.2.1 j,g p.val.2.2 j)),h.token (hit p) j⟩
  have hinj : Set.InjOn g (↑(cube v) : Set (B → ℝ)) :=
    fun a ha b hb he => (hg a ha).symm.trans ((congrArg (point v) he).trans (hg b hb))
  have hi : Function.Injective τ := by
    intro p r he
    have hp := (mem_filter.mp p.property).1
    have hr := (mem_filter.mp r.property).1
    simp only [mem_product] at hp hr
    have hh (j) := congrArg Subtype.val (congrFun he j)
    simp only [τ,Prod.mk.injEq] at hh
    exact Subtype.ext (Prod.ext
      (Prod.ext (hinj hp.1.1 hr.1.1 (funext fun j => (hh j).1.1))
        (hinj hp.1.2 hr.1.2 (funext fun j => (hh j).1.2)))
      (Prod.ext (hinj hp.2.1 hr.2.1 (funext fun j => (hh j).2.1))
        (hinj hp.2.2 hr.2.2 (funext fun j => (hh j).2.2))))
  have ht := Fintype.card_le_of_injective τ hi
  rw [Fintype.card_coe,Fintype.card_fun,tokens_count,Fintype.card_fin] at ht
  exact ht

end LogRank.Fibre
