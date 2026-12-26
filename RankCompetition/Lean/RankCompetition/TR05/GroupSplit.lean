import RankCompetition.TR05.GroupBlock
import RankCompetition.TR05.GroupPacket
import RankCompetition.TR05.Response

/-!
Splitting the pivot parameters into two mode groups and putting them
back into the stated real tensor model.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n} (S : Finset (Fin d))


def join (l : Cell n S) (q : Cell n Sᶜ) : Entry n := fun i =>
  if hi : i ∈ S then l ⟨i,hi⟩ else q ⟨i,mem_compl.mpr hi⟩

theorem join_left (l : Cell n S) (q : Cell n Sᶜ) (i : S) :
    join S l q i = l i := by simp [join,i.property]

theorem join_right (l : Cell n S) (q : Cell n Sᶜ) (i : ↥(Sᶜ)) :
    join S l q i = q i := by simp [join,mem_compl.mp i.property]

theorem join_split (u : Entry n) :
    join S (fun i => u i) (fun i => u i) = u := by
  ext i : 1
  unfold join
  split <;> rfl

def read (u : Space p r) (i : Fin r) (k : Coord p S) : ℝ :=
  u ⟨i,some ⟨k.1.val,k.2⟩⟩

def amps (u : Space p r) (i : Fin r) : ℝ := u (time p i)

def pack (p : Entry n) (y : Fin r → Coord p S → ℝ)
    (x : Fin r → Coord p Sᶜ → ℝ) (m : Fin r → ℝ) : Space p r :=
  WithLp.toLp 2 fun k =>
    match k.2 with
    | none => m k.1
    | some ⟨j,t⟩ =>
      if h : j ∈ S then y k.1 ⟨⟨j,h⟩,t⟩ else x k.1 ⟨⟨j,mem_compl.mpr h⟩,t⟩

variable (y : Fin r → Coord p S → ℝ) (x : Fin r → Coord p Sᶜ → ℝ) (m : Fin r → ℝ)

@[simp] theorem read_pack : read S (pack S p y x m) = y := by
  ext l ⟨i,j⟩
  simp [read,pack,i.property]

@[simp] theorem read_compl_pack : read Sᶜ (pack S p y x m) = x := by
  ext l ⟨i,j⟩
  simp [read,pack,mem_compl.mp i.property]

@[simp] theorem amps_pack : amps (pack S p y x m) = m := rfl

theorem pack_read (u : Space p r) :
    pack S p (read S u) (read Sᶜ u) (amps u) = u := by
  ext ⟨i,o⟩
  cases o with
  | none => rfl
  | some k =>
    obtain ⟨j,t⟩ := k
    simp only [pack, WithLp.ofLp_toLp]
    split <;> rfl

theorem product (u : Space p r) (i : Fin r) (q : Cell n S) :
    (chart p S).val (read S u i) q = ∏ j : S, base u i j (q j) := by
  rw [val_eq]
  apply prod_congr rfl
  intro j _
  simp [base,read,factor,anchors]

theorem factor_join (g : Directions n) (l : Cell n S) (q : Cell n Sᶜ) :
    (∏ j, g j (join S l q j)) =
      (∏ j : S, g j (l j)) * (∏ j : ↥(Sᶜ), g j (q j)) := by
  rw [← prod_mul_prod_compl S, prod_subtype (p:=fun i => i ∈ S) S (fun _ => Iff.rfl),
    prod_subtype (p:=fun i => i ∈ Sᶜ) (Sᶜ) (fun _ => Iff.rfl)]
  simp only [join_left,join_right]
  all_goals infer_instance

theorem outer (u : Space p r) (i : Fin r) (l : Cell n S) (q : Cell n Sᶜ) :
    Outer (base u i) (join S l q) =
      (chart p S).tensor (chart p Sᶜ) (read S u i) (read Sᶜ u i) l q := by
  rw [Chart.tensor,product,product]
  exact factor_join S (base u i) l q

theorem summand (u : Space p r) (i : Fin r) (l : Cell n S) (q : Cell n Sᶜ) :
    summands (anchors p r) u i (join S l q) =
      amps u i * (chart p S).tensor (chart p Sᶜ) (read S u i) (read Sᶜ u i) l q := by
  rw [← outer]
  rfl

end RankCompetition.TR05.Pair.Block
