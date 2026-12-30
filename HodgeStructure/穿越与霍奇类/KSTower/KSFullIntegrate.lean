import KSFullGridProducts
namespace KSGrid
open NineTable Finset KSTower

variable {R : Type*} [Ring R] (D : Pair R)

theorem primary (X Y : Diagram R)
    (ex : ∀ b i j, X b i j ∈ D.one ∧ D.d (X b i j) = 0)
    (ey : ∀ b i j, Y b i j ∈ D.one ∧ D.d (Y b i j) = 0)
    (hx : compatible D signed X) (hy : compatible D rev Y) (h : crosses D X Y) :
    (D.blocks Node).primary (table X Y) := by
  refine ⟨?_, ?_, obstruction D _ _ hx hy h⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    rw [table,Matrix.add_apply,entryL,entryR]
    apply D.one.add_mem
    · split
      · exact D.one.zsmul_mem (ex j i k).1 _
      · exact D.one.zero_mem
    · split
      · exact D.one.zsmul_mem (ey i j l).1 _
      · exact D.one.zero_mem
  · ext ⟨i,j⟩ ⟨k,l⟩
    rw [Pair.block_d,table,Matrix.add_apply,entryL,entryR,map_add]
    split_ifs <;> simp only [map_zero,smul_zero,add_zero,Matrix.zero_apply,map_zsmul,(ex j i k).2,(ey i j l).2]

/-- A single ambient degree-one element. The entire product vanishes
after adding its differential. Adjacent cohomology classes survive
with their arrows and no non-increasing block is introduced. -/
theorem integrate (C : Corners D Node) (X Y : Diagram R)
    (ex : ∀ b i j, X b i j ∈ D.one ∧ D.d (X b i j) = 0)
    (ey : ∀ b i j, Y b i j ∈ D.one ∧ D.d (Y b i j) = 0)
    (hx : compatible D signed X) (hy : compatible D rev Y) (h : crosses D X Y)
    (hs : C.supported (table X Y)) :
    ∃ B, B ∈ D.one ∧ D.d B + B*B = 0 ∧
      (∀ i j, height i ≤ height j → C.p i * (B * C.p j) = 0) ∧
      (∀ i j, height i = height j + 1 →
        ∃ u, u ∈ D.zero ∧ C.p i * (B * C.p j) = table X Y i j + D.d u) ∧
      (∀ i j, height i = height j + 1 → table X Y i j ∉ D.d.range →
        C.p i * (B * C.p j) ∉ D.d.range) := by
  obtain ⟨H,T,sH,sT,hH,hT,_,_,e⟩ := D.finiteMC hs 8 heightBound (tableWeight X Y)
    (primary D X Y ex ey hx hy h)
  let A := table X Y + (D.blocks Node).d H + (D.blocks Node).δ T
  have s : C.supported A :=
    Corners.plus (Corners.plus hs (Corners.take_d sH (Or.inl hH)))
        (Corners.take_delta sT (Or.inl hT))
  refine ⟨Corners.assemble A,D.one.sum_mem (fun i _ => D.one.sum_mem
    (fun j _ => e.1 i j)), Corners.flat s e.2.2.1,?_,?_,?_⟩
  · intro i j hij
    rw [Corners.actualComponent s]
    exact e.2.1 i j (by omega)
  · intro i j hij
    rw [Corners.actualComponent s]
    exact e.2.2.2 i j hij
  · intro i j hij
    rw [Corners.actualComponent s]
    exact D.retain e i j hij

end KSGrid
