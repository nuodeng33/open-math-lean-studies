import EllipticLine

noncomputable section
open scoped Classical
namespace KSElliptic
open Module

variable {I V : Type} [Fintype I] [DecidableEq I] [Nontrivial I]
  [AddCommGroup V] [Module ℝ V] {S : System I V}

def join : List (Tree S) → Submodule ℝ V
  | [] => ⊥
  | T :: L => T.P ⊔ join L

theorem offBound (L : List (Tree S)) (i : I) :
    finrank ℝ ((join L).map (S.off i)) ≤
      L.length * (if LinearMap.ker (S.off i) = ⊥ then 2 else 1) := by
  induction L with
  | nil => rw [join,Submodule.map_bot,finrank_bot]; exact Nat.zero_le _
  | cons T L ih =>
    rw [join,Submodule.map_sup,List.length_cons,Nat.add_mul,Nat.one_mul,add_comm (L.length * _)]
    exact le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
      (Nat.add_le_add (T.rowCost i) ih)

variable [FiniteDimensional ℝ V]

omit [Fintype I] [DecidableEq I] [Nontrivial I] in
theorem projectionBound (P : Submodule ℝ V) (f : V →ₗ[ℝ] (I → ℂ)) :
    finrank ℝ P ≤ finrank ℝ (P.map f) + finrank ℝ (LinearMap.ker f) := by
  let g := f.domRestrict P
  let h : LinearMap.ker g →ₗ[ℝ] LinearMap.ker f :=
    (P.subtype.comp (LinearMap.ker g).subtype).codRestrict _ (fun x => x.property)
  have hi : Function.Injective h := by
    intro x y hxy
    have hval := congrArg (fun a : LinearMap.ker f => a.val) hxy
    exact Subtype.ext (Subtype.ext hval)
  have hm := LinearMap.finrank_le_finrank_of_injective hi
  have hr := LinearMap.finrank_range_add_finrank_ker g
  have er : LinearMap.range g = P.map f := LinearMap.range_domRestrict P f
  rw [er] at hr
  omega

theorem rankCover (L : List (Tree S)) (i : I) :
    finrank ℝ (join L) ≤ 2*L.length + if L.length = 1 then 1 else 0 := by
  by_cases hn : L = []
  · simp [hn,join]
  have a := offBound L i
  have b := S.cap i
  have c := projectionBound (join L) (S.off i)
  have hp : 0 < L.length := List.length_pos_of_ne_nil hn
  split at a
  · next h =>
      rw [h,finrank_bot] at c
      omega
  · split <;> omega

end KSElliptic