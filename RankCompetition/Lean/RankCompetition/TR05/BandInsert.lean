module

public import RankCompetition.TR05.BandDiff
public import RankCompetition.TR05.GroupBlock

/-!
Separate the pivot coordinate and the remaining coordinates
of one newly inserted Segre factor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Insert
variable {d : ℕ} {n : Fin d → ℕ} (p : Full n) (S : Finset (Fin d)) (i : Fin d)
abbrev Rest := Pt (Coord p S)
abbrev Big := Pt (Coord p (insert i S))

def lower : Big p S i →ₗ[ℝ] Rest p S :=
  LinearMap.pi fun k => LinearMap.proj (⟨⟨k.1,mem_insert_of_mem k.1.property⟩,k.2⟩ :
    Coord p (insert i S))

def head (a : Fin (n i)) : Big p S i →ₗ[ℝ] ℝ :=
  if ha : a = p i then 0 else LinearMap.proj ⟨⟨i,mem_insert_self ..⟩,a,ha⟩

def put (b : Fin (n i)) (x : Rest p S) : Big p S i := fun k =>
  if h : k.1.val ∈ S then x ⟨⟨k.1,h⟩,k.2⟩ else
    if e : k.1.val = i then (if (e ▸ k.2.val : Fin (n i)) = b then 1 else 0) else 0

theorem lower_put (b : Fin (n i)) (x : Rest p S) :
    lower p S i (put p S i b x) = x := by
  funext k
  change put p S i b x ⟨⟨k.1,mem_insert_of_mem k.1.property⟩,k.2⟩ = _
  simp [put,k.1.property]

theorem head_put (hi : i ∉ S) (b a : Fin (n i)) (x : Rest p S) :
    head p S i a (put p S i b x) = if a = p i then 0 else if a = b then 1 else 0 := by
  by_cases he : a = p i <;> simp [head,he,put,hi]

theorem unique (v : Big p S i) (hv : ∀ b, head p S i b v = 0)
    (hl : lower p S i v = 0) : v = 0 := by
  funext k
  obtain ⟨⟨j,hj⟩,a⟩ := k
  rcases mem_insert.mp hj with rfl|hj'
  · have ha : a.val ≠ p j := a.property
    simpa [head,ha] using hv a.val
  exact congrFun hl ⟨⟨j,hj'⟩,a⟩

def join (b : Fin (n i)) (q : Cell n S) : Cell n (insert i S) := fun k =>
  if h : k.val ∈ S then q ⟨k,h⟩ else if e : k.val = i then e.symm ▸ b else p k

theorem peel (hi : i ∉ S) (f : ↥(insert i S) → ℝ) :
    ∏ k, f k = f ⟨i,mem_insert_self ..⟩ *
      ∏ k : S, f ⟨k,mem_insert_of_mem k.property⟩ := by
  let g (a : Fin d) := if h : a ∈ insert i S then f ⟨a,h⟩ else 1
  have he : (∏ k, f k) = ∏ j ∈ insert i S, g j := by
    rw [prod_subtype (p:=fun j => j ∈ insert i S) _ (fun _ => Iff.rfl)]
    exact prod_congr rfl (fun j _ => by simp only [g,dite_eq_left j.property])
  rw [he,prod_insert hi,prod_subtype (p:=fun j => j ∈ S) _ (fun _ => Iff.rfl)]
  congr 1
  · simp [g]
  exact prod_congr rfl fun k _ => dite_eq_left (mem_insert_of_mem k.property)

theorem split (hi : i ∉ S) (x : Big p S i) (b : Fin (n i)) (q : Cell n S) :
    (chart p (insert i S)).val x (join p S i b q) =
      (if b = p i then 1 else head p S i b x) * (chart p S).val (lower p S i x) q := by
  rw [val_eq,val_eq,peel S i hi]
  congr 1
  · by_cases e : b = p i <;> simp [head,join,hi,e]
  refine prod_congr rfl fun k _ => ?_
  simp [join,k.property,lower]

end Insert

end RankCompetition.TR05.Confluence.Band
