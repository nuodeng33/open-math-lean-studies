import KSFinalHwGap

namespace KSFinal
namespace HodgeWidth

variable {ι α : Type*} {S : Set (Vec ι)}

theorem finite_endpoints (h : S.Finite) (n : ℕ) : {x | Word S n x}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (0 : Vec ι)).subset
    intro x hx
    change Word S 0 x at hx
    cases hx
    rfl
  | succ n ih =>
    refine ((h.prod ih).image (fun p => p.1+p.2)).subset ?_
    intro x hx
    change Word S (n+1) x at hx
    cases hx with
    | @step _ y s hs hy => exact ⟨(s,y),⟨hs,hy⟩,rfl⟩

namespace Chamber
variable (c : Chamber S α)

def Compatible : Prop :=
  (∀ i x, Reach S x → c.reflect i (c.reflect i x) = x) ∧
  (∀ i n x, Reach S x → Fits n x → Fits n (c.reflect i x))

def Same (x y : Vec ι) : Prop :=
  (∀ n, Word S n x ↔ Word S n y) ∧ (∀ n, Fits n x ↔ Fits n y)

theorem conjugate (comp : c.Compatible) (fin : S.Finite)
    {x : Vec ι} (h : Reach S x) : ∃ y, Same (S := S) x y ∧ c.dominant y := by
  obtain ⟨n,wx⟩ := h
  let A := {z | Same (S := S) x z}
  have ne : A.Nonempty := ⟨x,⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
  have ff : A.Finite := (finite_endpoints fin n).subset fun _ ht => (ht.1 n).mp wx
  obtain ⟨y,hy,top⟩ := Set.exists_max_image A c.height ff ne
  have ry : Reach S y := ⟨n,(hy.1 n).mp wx⟩
  refine ⟨y,hy,?_⟩
  intro i
  by_contra! hn
  have rr : Reach S (c.reflect i y) := ⟨n,c.reflected i ((hy.1 n).mp wx)⟩
  have inA : c.reflect i y ∈ A := by
    constructor
    · intro m
      refine (hy.1 m).trans ⟨c.reflected i,fun h0 => ?_⟩
      have r := c.reflected i h0
      rwa [comp.1 i y ry] at r
    intro m
    refine (hy.2 m).trans ⟨comp.2 i m y ry,fun h0 => ?_⟩
    have r := comp.2 i m _ rr h0
    rwa [comp.1 i y ry] at r
  have bad := top _ inA
  rw [reflect,map_sub,map_zsmul,smul_eq_mul] at bad
  linarith [mul_neg_of_neg_of_pos hn (c.positive i)]

theorem criterion_path [Nonempty ι] (comp : c.Compatible) (sig : Signs S)
    (p : Paired S) (ne : S.Nonempty) (fin : S.Finite) :
    P S = Q S ↔ ∀ (x : Vec ι) (n : ℕ), c.dominant x → Reach S x → Fits n x →
      (∀ m, Fits m x → n ≤ m) → c.Path n x := by
  constructor
  · exact fun h x n d r f _ => c.path_exists sig p fin h n x d r f
  intro q
  apply (exact_at_minimum sig p ne).mpr
  intro x n r f least
  obtain ⟨y,eq,d⟩ := c.conjugate comp fin r
  obtain ⟨k,w⟩ := r
  have ry : Reach S y := ⟨k,(eq.1 k).mp w⟩
  exact (eq.1 n).mpr ((c.word_iff sig fin n y d).mpr
    (q _ _ d ry ((eq.2 n).mp f) (fun m fm => least _ ((eq.2 m).mpr fm))))

end Chamber

end HodgeWidth
end KSFinal
