module

public import AIndexGeometry.Cuts

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set Finset
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
structure ZeroGrid (Z : Finset (ℝ × ℝ)) (a b c d : ℝ) where
  m : ℕ
  n : ℕ
  hm : 0<m
  hn : 0<n
  X : ℕ → ℝ
  Y : ℕ → ℝ
  monoX : Monotone X
  monoY : Monotone Y
  x0 : X 0=a
  xm : X m=b
  y0 : Y 0=c
  yn : Y n=d
  xbound : ∀ i, a≤X i ∧ X i≤b
  ybound : ∀ j, c≤Y j ∧ Y j≤d
  xavoid : ∀ i q, q∈Z → X i≠q.1
  yavoid : ∀ j q, q∈Z → Y j≠q.2
  xstrict : ∀ i<m, X i<X (i+1)
  ystrict : ∀ j<n, Y j<Y (j+1)
  cell : ℝ × ℝ → ℕ × ℕ
  cell_range : ∀ q∈Z, (cell q).1<m ∧ (cell q).2<n
  cell_inside : ∀ q∈Z, X (cell q).1<q.1 ∧ q.1<X ((cell q).1+1) ∧ Y (cell q).2<q.2 ∧ q.2<Y ((cell q).2+1)
  cell_unique : ∀ i<m, ∀ j<n, ∀ q∈Z, X i≤q.1 → q.1≤X (i+1) → Y j≤q.2 → q.2≤Y (j+1) → cell q=(i,j)
  cell_inj : Set.InjOn cell Z

theorem zeroGrid_exists (Z : Finset (ℝ × ℝ)) (a b c d : ℝ) (hab : a<b) (hcd : c<d)
    (hZ : ∀ q∈Z, a<q.1 ∧ q.1<b ∧ c<q.2 ∧ q.2<d) : Nonempty (ZeroGrid Z a b c d) := by
  classical
  let ZX := Z.image Prod.fst
  let ZY := Z.image Prod.snd
  have hZX (x : ℝ) (hx : x∈ZX) : a<x ∧ x<b := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hZ q hq).1,(hZ q hq).2.1⟩
  have hZY (y : ℝ) (hy : y∈ZY) : c<y ∧ y<d := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact (hZ q hq).2.2
  obtain ⟨m,hm,X,hX,hx0,hxm,hxb,hxa,hxs,hxc,hxu⟩ := avoiding_partition ZX a b hab hZX
  obtain ⟨n,hn,Y,hY,hy0,hyn,hyb,hya,hys,hyc,hyu⟩ := avoiding_partition ZY c d hcd hZY
  let ix (q : ℝ × ℝ) : ℕ := if h : q∈Z then (hxc q.1 (Finset.mem_image.mpr ⟨q,h,rfl⟩)).exists.choose else 0
  let iy (q : ℝ × ℝ) : ℕ := if h : q∈Z then (hyc q.2 (Finset.mem_image.mpr ⟨q,h,rfl⟩)).exists.choose else 0
  have hx (q : ℝ × ℝ) (hq : q∈Z) : ix q<m ∧ X (ix q)<q.1 ∧ q.1<X (ix q+1) := by
    unfold ix
    rw [dite_eq_left hq]
    exact (hxc q.1 (Finset.mem_image.mpr ⟨q,hq,rfl⟩)).exists.choose_spec
  have hy (q : ℝ × ℝ) (hq : q∈Z) : iy q<n ∧ Y (iy q)<q.2 ∧ q.2<Y (iy q+1) := by
    unfold iy
    rw [dite_eq_left hq]
    exact (hyc q.2 (Finset.mem_image.mpr ⟨q,hq,rfl⟩)).exists.choose_spec
  have xa (i : ℕ) (q : ℝ × ℝ) (hq : q∈Z) : X i≠q.1 := by
    intro he; exact hxa i (he.symm ▸ Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have ya (i : ℕ) (q : ℝ × ℝ) (hq : q∈Z) : Y i≠q.2 := by
    intro he; exact hya i (he.symm ▸ Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  refine ⟨{
    m := m
    n := n
    hm := hm
    hn := hn
    X := X
    Y := Y
    monoX := hX
    monoY := hY
    x0 := hx0
    xm := hxm
    y0 := hy0
    yn := hyn
    xbound := hxb
    ybound := hyb
    xavoid := xa
    yavoid := ya
    xstrict := hxs
    ystrict := hys
    cell := fun q => (ix q,iy q)
    cell_range := fun q hq => ⟨(hx q hq).1,(hy q hq).1⟩
    cell_inside := fun q hq => ⟨(hx q hq).2.1,(hx q hq).2.2,(hy q hq).2.1,(hy q hq).2.2⟩
    cell_unique := ?_
    cell_inj := ?_ }⟩
  · intro i hi j hj q hq h1 h2 h3 h4
    exact Prod.ext (distinct_cells X hX (hx q hq).2 ⟨lt_of_le_of_ne h1 (xa i q hq),lt_of_le_of_ne h2 (Ne.symm (xa (i+1) q hq))⟩)
      (distinct_cells Y hY (hy q hq).2 ⟨lt_of_le_of_ne h3 (ya j q hq),lt_of_le_of_ne h4 (Ne.symm (ya (j+1) q hq))⟩)
  · intro q hq w hw he
    have hx' := congrArg Prod.fst he
    have hy' := congrArg Prod.snd he
    change ix q=ix w at hx'
    change iy q=iy w at hy'
    have hxx := hx w hw
    have hyy := hy w hw
    rw [← hx'] at hxx
    rw [← hy'] at hyy
    apply Prod.ext
    · exact hxu (ix q) (hx q hq).1 q.1 (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
        w.1 (Finset.mem_image.mpr ⟨w,hw,rfl⟩) (hx q hq).2.1 (hx q hq).2.2 hxx.2.1 hxx.2.2
    · exact hyu (iy q) (hy q hq).1 q.2 (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
        w.2 (Finset.mem_image.mpr ⟨w,hw,rfl⟩) (hy q hq).2.1 (hy q hq).2.2 hyy.2.1 hyy.2.2

namespace ZeroGrid
variable {Z : Finset (ℝ × ℝ)} {a b c d : ℝ} (G : ZeroGrid Z a b c d)
def exceptional : Finset (ℕ × ℕ) := Z.image G.cell

theorem exceptional_range : G.exceptional ⊆ (range G.m).product (range G.n) := by
  intro ij hij
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hij
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (G.cell_range q hq).1,Finset.mem_range.mpr (G.cell_range q hq).2⟩

theorem cell_bounds (i j : ℕ) (s : I × I) : pointCell G.X G.Y i j s ∈ box a b c d := by
  exact ⟨(linear_bounds (G.xbound i) (G.xbound (i+1)) s.1).1,
    (linear_bounds (G.xbound i) (G.xbound (i+1)) s.1).2,
    (linear_bounds (G.ybound j) (G.ybound (j+1)) s.2).1,
    (linear_bounds (G.ybound j) (G.ybound (j+1)) s.2).2⟩

theorem hEdge_avoids (i j : ℕ) (s : I) : pointH G.X G.Y i j s ∈ box a b c d ∧ pointH G.X G.Y i j s∉Z := by
  refine ⟨?_,?_⟩
  · exact ⟨(linear_bounds (G.xbound i) (G.xbound (i+1)) s).1,
      (linear_bounds (G.xbound i) (G.xbound (i+1)) s).2,(G.ybound j).1,(G.ybound j).2⟩
  · intro he; exact G.yavoid j _ he rfl

theorem vEdge_avoids (i j : ℕ) (s : I) : pointV G.X G.Y i j s ∈ box a b c d ∧ pointV G.X G.Y i j s∉Z := by
  refine ⟨?_,?_⟩
  · exact ⟨(G.xbound i).1,(G.xbound i).2,(linear_bounds (G.ybound j) (G.ybound (j+1)) s).1,
      (linear_bounds (G.ybound j) (G.ybound (j+1)) s).2⟩
  · intro he; exact G.xavoid i _ he rfl

theorem good_cell_avoids {i j : ℕ} (hi : i<G.m) (hj : j<G.n) (he : (i,j)∉G.exceptional) (s : I × I) :
    pointCell G.X G.Y i j s ∉ Z := by
  intro hZ
  have hx := bend_linear (G.X i) (G.X (i+1)) (G.monoX (Nat.le_succ i)) s.1
  have hy := bend_linear (G.Y j) (G.Y (j+1)) (G.monoY (Nat.le_succ j)) s.2
  exact he (Finset.mem_image.mpr ⟨_,hZ,G.cell_unique i hi j hj _ hZ hx.1 hx.2 hy.1 hy.2⟩)

def planeData (F : ℝ × ℝ → ℂ) (hF : ContinuousOn F (box a b c d))
    (hz : ∀ q ∈ box a b c d, F q=0 ↔ q∈Z) : PlaneData where
  X := G.X
  Y := G.Y
  D := box a b c d
  field := F
  fieldContinuous := hF
  hEdge i j s := ⟨(G.hEdge_avoids i j s).1,fun he => (G.hEdge_avoids i j s).2 ((hz _ (G.hEdge_avoids i j s).1).mp he)⟩
  vEdge i j s := ⟨(G.vEdge_avoids i j s).1,fun he => (G.vEdge_avoids i j s).2 ((hz _ (G.vEdge_avoids i j s).1).mp he)⟩

theorem sum_local_faces (F : ℝ × ℝ → ℂ) (hF : ContinuousOn F (box a b c d))
    (hz : ∀ q ∈ box a b c d, F q=0 ↔ q∈Z) :
    let P := G.planeData F hF hz
    loopWinding (P.edges.outerLoop G.m G.n) = ∑ q∈Z, loopWinding (P.edges.faceLoop (G.cell q).1 (G.cell q).2) := by
  dsimp only
  rw [PlaneData.winding_exception (G.planeData F hF hz) G.m G.n G.exceptional G.exceptional_range]
  · unfold exceptional
    rw [Finset.sum_image]
    exact G.cell_inj
  · intro i hi j hj hE s
    exact ⟨G.cell_bounds i j s,fun he => G.good_cell_avoids (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hE s
      ((hz _ (G.cell_bounds i j s)).mp he)⟩
end ZeroGrid
end
end MultiplicationBudget.AIndexGeometry
