module

public import StructureCompetition.PencilSelection.MovingRank

/-!
# Eleven observations varying continuously over the moving table

ONE-DIRECTION-SHARED.md §2. Keep all six components of the symmetric
product on the old space. The final observation is X³. Extend each
chosen coordinate functional to the full polynomial ring.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

inductive Channel
  | rm | ra | rb | rc | rd | rp | ri | rj | rx | ry | rz
  deriving DecidableEq, Fintype

abbrev Observers := Channel → PolyRow

def light (i j : Channel) : ℝ := if i=j then 1 else 0

def unitReadings (i : Channel) : List ℝ :=
  [light i .rb,light i .rm,light i .ra,light i .rc,light i .rd,
    light i .rp,light i .ri,light i .rj,light i .rx,light i .ry,light i .rz]

def observe (r : Observers) (f : ℝ[X]) : FullTrace ℝ :=
  ⟨⟨r .rm f,r .ra f,r .rb f,r .rc f,r .rd f,r .rp f,r .ri f,r .rj f,r .rx f,r .ry f⟩,r .rz f⟩

def observingGauge (P : Prefix) (D : Data) (r : Observers) : FullGauge ℝ :=
  let w := D.h*D.fourth P
  let k := D.fourth P*D.fourth P
  ⟨⟨r .rp w,r .ri w,r .rj w,r .rx w,r .ry w,r .rx k,r .ry k⟩,r .rz w,r .rz k⟩

structure Scans (P : Prefix) (D : Data) (r : Observers) : Prop where
  values : ∀ i, (D.allTable P).reads (r i) (unitReadings i)
  low : (D.lowTable P D.u).space = D.e*D.e
  mid : (D.midTable P).space = D.u*D.u

structure AlongScans (P : Prefix) (B : ℕ → Data) (r : ℕ → Observers) (l : Observers) : Prop where
  near : AlongPrefix P B
  moving : ∀ᶠ n in atTop, Scans P (B n) (r n)
  limit : Scans P (reference P) l
  row : ∀ i, RowLimit (fun n => r n i) (l i)

variable {P : Prefix} {D : Data} {B : ℕ → Data} {r : Observers}

theorem AlongPrefix.observers (h : AlongPrefix P B) (hh : P.h ≠ 0) :
    ∃ r l, AlongScans P B r l := by
  choose s j hv hw ht using fun i => (h.fit_all hh).fit (unitReadings i) rfl
  have he : ∀ᶠ n in atTop, ∀ i, ((B n).allTable P).reads (s i n) (unitReadings i) :=
    eventually_all.mpr hv
  have ha := reference_along P
  obtain ⟨n,hl,hg⟩ := (ha.low_eq.and ha.mid_eq).exists
  refine ⟨fun n i => s i n,j,h,?_,⟨hw,hl,hg⟩,ht⟩
  filter_upwards [he,h.low_eq,h.mid_eq] with n hu hf hg
  exact ⟨hu,hf,hg⟩

theorem Scans.old (h : Scans P D r) (i : Channel) {f : ℝ[X]} (hf : f ∈ D.v) :
    r i f = 0 := (h.values i).1 f hf

theorem Scans.cols (h : Scans P D r) (i : Channel) :
    r i (D.t*D.fourth P) = light i .rb ∧ r i (D.t*D.t) = light i .rm ∧
    r i (D.t*D.h) = light i .ra ∧ r i (D.t*D.axis) = light i .rc ∧
    r i (D.t*X) = light i .rd ∧ r i (D.h*D.h) = light i .rp ∧
    r i (D.h*D.axis) = light i .ri ∧ r i (D.h*X) = light i .rj ∧
    r i (D.fourth P*D.axis) = light i .rx ∧ r i (D.fourth P*X) = light i .ry ∧
    r i (X^3) = light i .rz := by
  simpa only [Data.allTable,Data.headTable,Data.midTable,Table.push,unitReadings,
    List.map_cons,List.map_nil,List.cons.injEq,and_true] using (h.values i).2

end
end StructureCompetition.PencilSelection
