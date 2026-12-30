import KSFullGridSigns

namespace KSGrid
open NineTable Finset KSTower

variable {R : Type*} [Ring R] (D : Pair R)

def compatible (w : Weight) (X : Diagram R) :=
   ∀ b i j, ∃ y, ∀ k, w i k ≠ 0 → w k j ≠ 0 → X b i k * X b k j - y ∈ D.d.range

def crosses (X Y : Diagram R) :=
   ∀ i j k l, signed i k ≠ 0 → signed l j ≠ 0 →
      X j i k * Y k j l + Y i j l * X l i k ∈ D.d.range

theorem paths (w : Weight) (X : Diagram R) (hw : cancels w) (hx : compatible D w X)
    (b i j : V) :
    ∑ k, side w X b i k * side w X b k j ∈ D.d.range := by
  obtain ⟨y,hy⟩ := hx b i j
  have e : (∑ k, (w i k*w k j) • (X b i k * X b k j - y)) ∈ D.d.range := by
    apply D.d.range.sum_mem
    intro k _
    by_cases a : w i k = 0
    · simp [a]
    by_cases c : w k j = 0
    · simp [c]
    exact D.d.range.zsmul_mem (hy k a c) _
  simp only [smul_sub,sum_sub_distrib,←sum_smul,hw _ _,zero_smul,sub_zero] at e
  simp only [side,smul_mul_assoc,mul_smul_comm,smul_smul]
  simpa only [mul_comm (w i _)] using e

theorem laneProducts (w : Weight) (X : Diagram R) (hw : cancels w) (hx : compatible D w X)
    (p q : Node) : (lanes w X * lanes w X) p q ∈ D.d.range := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have z (m : V) :
      (∑ n : V, lanes w X (i,j) (m,n) * lanes w X (m,n) (k,l)) =
      if j=l then side w X j i m * side w X j m k else 0 := by
    rw [sum_eq_single j]
    · simp [lanes]
    · intro n _ hn
      simp [lanes,Ne.symm hn]
    · simp
  simp only [z]
  by_cases h : j=l
  · simpa [h] using paths D w X hw hx j i k
  simp [h]

theorem turnProducts (B : Matrix Node Node R) :
    turn B * turn B = turn (B*B) := by
  ext p q
  rw [Matrix.mul_apply]
  change (∑ m : Node, B p.swap m.swap * B m.swap q.swap) = (B*B) p.swap q.swap
  rw [Matrix.mul_apply]
  exact Equiv.sum_comp (Equiv.prodComm _ _) (fun m => B p.swap m * B m q.swap)

theorem crossProducts (X Y : Diagram R) (h : crosses D X Y)
    (p q : Node) : (L X * Rv Y + Rv Y * L X) p q ∈ D.d.range := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  have lr : (L X * Rv Y) (i,j) (k,l) = (signed i k • X j i k) * (signed l j • Y k j l) := by
    rw [Matrix.mul_apply,sum_eq_single (k,j)]
    · simp [entryL,entryR]
    · rintro ⟨a,b⟩ _ e
      by_cases f : a = k
      · have g : j ≠ b := fun h => e (Prod.ext f h.symm)
        simp [entryL,g]
      · simp [entryR,f]
    · simp
  have rl : (Rv Y * L X) (i,j) (k,l) = (signed l j • Y i j l) * (signed i k • X l i k) := by
    rw [Matrix.mul_apply,sum_eq_single (i,l)]
    · simp [entryL,entryR]
    · rintro ⟨a,b⟩ _ e
      by_cases f : a = i
      · have g : b ≠ l := fun h => e (Prod.ext f h)
        simp [entryL,g]
      · simp [entryR,Ne.symm f]
    · simp
  rw [Matrix.add_apply,lr,rl,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  by_cases a : signed i k = 0
  · simp [a]
  by_cases b : signed l j = 0
  · simp [b]
  rw [mul_comm (signed l j),←smul_add]
  exact D.d.range.zsmul_mem (h i j k l a b) _

theorem obstruction (X Y : Diagram R) (hx : compatible D signed X)
    (hy : compatible D rev Y) (h : crosses D X Y) :
    ∃ T, (D.blocks Node).d T = table X Y * table X Y := by
  have a (p q : Node) : (table X Y * table X Y) p q ∈ D.d.range := by
    have x : (L X * L X) p q ∈ D.d.range := laneProducts D _ _ leftCancellation hx p q
    have y : (Rv Y * Rv Y) p q ∈ D.d.range := by
      rw [Rv,turnProducts]
      exact laneProducts D _ _ rightCancellation hy p.swap q.swap
    have c := crossProducts D _ _ h p q
    rw [table,add_mul,mul_add,mul_add,add_assoc,←add_assoc (L X * Rv Y),
      ←add_assoc,Matrix.add_apply,Matrix.add_apply]
    exact D.d.range.add_mem (D.d.range.add_mem x c) y
  choose T hT using a
  exact ⟨Matrix.of T,by ext i j; exact hT i j⟩

end KSGrid
