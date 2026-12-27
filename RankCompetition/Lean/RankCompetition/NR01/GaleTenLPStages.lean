module

public import RankCompetition.NR01.GaleTenLPMap
public import RankCompetition.NR01.TransferTenCandidates

/-!
# Partial elimination on a list of packed cut blocks
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

abbrev Batch := List Chunk × ℕ

def Paid (d : ℕ) (ns : List ℕ) (b : Batch) : Prop :=
  ∃ ink ids, funded (sheet b.1) d ns ink ids b.2

def Prepared (p : ℕ) (bs : List Batch) : Prop :=
  bs.flatMap Prod.fst = blocks p 42 ∧
    ∃ d ns, catalogued p d ns ∧ ∀ b ∈ bs, Paid d ns b

theorem paid_cons {d : ℕ} {ns : List ℕ} {b : Batch} {bs : List Batch} (h : Paid d ns b)
    (hs : ∀ v ∈ bs, Paid d ns v) : ∀ v ∈ b :: bs, Paid d ns v := by
  intro v hv
  exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ h) (hs v)

theorem paid_nil (d : ℕ) (ns : List ℕ) : ∀ v ∈ ([] : List Batch), Paid d ns v := by
  simp

end RankCompetition.NR01.Odd.Ten.Verify.Triples
