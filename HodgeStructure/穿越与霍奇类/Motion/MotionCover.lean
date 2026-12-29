import MotionRank

noncomputable section
namespace PeriodMotion
open Matrix
variable {ι κ U F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [Field F] [NeZero (2:F)] [AddCommGroup U] [Module F U]
variable {J : Matrix ι ι F} {K : Matrix κ κ F} {T : Matrix κ ι F}
variable {B : U →ₗ[F] Matrix ι κ F} {g : U →ₗ[F] U →ₗ[F] F} {u : U}

open Module
variable {E W : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module F W]
variable {a : Matrix κ ι F →ₗ[F] E} {b : U →ₗ[F] E}
variable {m : E →ₗ[F] Matrix ι κ F × (U → Matrix κ κ F)}

theorem coverage (hJ : Jᵀ = -J)
    (ha : ∀ x, m (a x) = lhs J B x) (hb : ∀ u, m (b u) = rhs K B g u) :
    Fintype.card κ * J.rank ≤ finrank F E ∧
    (finrank F E = Fintype.card κ * J.rank →
      ∃ t : U →ₗ[F] Matrix κ ι F, ∀ u, a (t u) = b u ∧ full J K B g u (t u)) := by
  have he : ∀ x y, a x = a y → J*xᵀ=J*yᵀ := by
    intro x y h
    exact congrArg Prod.fst ((ha x).symm.trans ((congrArg m h).trans (ha y)))
  obtain ⟨hl,hs⟩ := attain a he
  refine ⟨hl,?_⟩
  intro hr
  obtain ⟨t,ht⟩ := simultaneous a b (fun u => hs hr (b u))
  refine ⟨t,fun u => ⟨ht u,(exact_iff hJ).mpr (first_iff.mpr ?_)⟩⟩
  rw [←ha,ht,hb]

theorem compressed (hJ : Jᵀ = -J)
    (ha : ∀ x, m (a x) = lhs J B x) (hb : ∀ u, m (b u) = rhs K B g u)
    (s : E →ₗ[F] W) (sa : ∀ x, s (a x) = 0) (sb : ∀ u, s (b u) = 0) :
    Fintype.card κ * J.rank + finrank F (LinearMap.range s) ≤ finrank F E ∧
    (finrank F E = Fintype.card κ * J.rank + finrank F (LinearMap.range s) →
      ∃ t : U →ₗ[F] Matrix κ ι F, ∀ u, a (t u) = b u ∧ full J K B g u (t u)) := by
  let a' := a.codRestrict (LinearMap.ker s) sa
  let b' := b.codRestrict (LinearMap.ker s) sb
  let m' := m.comp (LinearMap.ker s).subtype
  have h0 := s.finrank_range_add_finrank_ker
  obtain ⟨hl,hs⟩ := coverage (a:=a') (b:=b') (m:=m') (B:=B) (g:=g) (K:=K) hJ ha hb
  refine ⟨by omega,?_⟩
  intro he
  obtain ⟨t,ht⟩ := hs (by omega)
  exact ⟨t,fun u => ⟨congrArg Subtype.val (ht u).1,(ht u).2⟩⟩

end PeriodMotion
