module

public import RankCompetition.TR05.FanClose
public import RankCompetition.TR05.FanTags

/-!
A binary separating array, repeated seven times, tolerates the
six exceptional coordinates from three independently shifted sites.
It can be based at any chart pivot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable (p : Full n) [Fintype I] (root : I)

theorem binary (hn : ∀ i, 2 ≤ n i) {m : ℕ} (hm : 7*m ≤ S.card)
    (hi : Fintype.card I ^ 3 * 3 ^ m < 4 ^ m) :
    ∃ a : I → Cell n S, Code a ∧ a root = origin p S := by
  let _ : Nonempty I := ⟨root⟩
  obtain ⟨g,hg⟩ := Tags.separate I m hi
  have hh : Fintype.card (Fin m × Fin 7) ≤ Fintype.card S := by
    simpa [Nat.mul_comm] using hm
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hh
  have alt (k : S) : ∃ t : Fin (n k), t ≠ p k := by
    obtain ⟨t,_,ht⟩ := exists_mem_ne
      (show 1 < (univ : Finset (Fin (n k))).card by simpa using (show 1 < n k from hn k)) (p k)
    exact ⟨t,ht⟩
  choose t ht using alt
  let b (x : I) : S → Bool := Function.extend u (fun l => g x l.1) (fun _ => false)
  have hb (x : I) (i : Fin m) (l : Fin 7) : b x (u (i,l)) = g x i :=
    u.injective.extend_apply _ _ (i,l)
  let a (x : I) : Cell n S := fun j => if b x j = b root j then p j else t j
  have ha (x y : I) (j : S) (he : b x j ≠ b y j) : a x j ≠ a y j := by
    unfold a
    split <;> split
    · exact False.elim (he (by grind))
    · exact (ht _).symm
    · exact ht _
    rename_i hx hy
    exact False.elim ((show ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False from by decide)
      _ _ _ he hx hy)
  refine ⟨a,?_,by funext j; simp [a,origin]⟩
  intro x y z hy hz F hF
  obtain ⟨i,hi₁,hi₂⟩ := hg x y z hy hz
  have out : ∃ l, u (i,l) ∉ F := by
    by_contra! hx
    let v (l : Fin 7) : F := ⟨u (i,l),hx l⟩
    have hv : Function.Injective v :=
      fun _ _ he => congrArg Prod.snd (u.injective (congrArg Subtype.val he))
    have ht' := Fintype.card_le_of_injective _ hv
    simp only [Fintype.card_fin, Fintype.card_coe] at ht'
    omega
  obtain ⟨l,hl⟩ := out
  exact ⟨_,hl,ha x y _ (by rwa [hb,hb]),ha x z _ (by rwa [hb,hb])⟩

end RankCompetition.TR05.Fan
