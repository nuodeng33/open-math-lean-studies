import DyadicJet
import SignedGraphGlobalTail
namespace ChapterSixVolume
noncomputable section
variable {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def DyadicJet.add (x y:DyadicJet ι κ):DyadicJet ι κ := ⟨x.c.add y.c,fun i=>(x.a i).add (y.a i),fun i j=>(x.H i j).add (y.H i j),fun k=>(x.k k).add (y.k k)⟩
def DyadicJet.scale (S:ℤ) (c:DyadicIvl) (x:DyadicJet ι κ):DyadicJet ι κ := ⟨DyadicIvl.mul S c x.c,fun i=>DyadicIvl.mul S c (x.a i),fun i j=>DyadicIvl.mul S c (x.H i j),fun k=>DyadicIvl.mul S c (x.k k)⟩
def DyadicJet.mulAt (S:ℤ) (x y:DyadicJet ι κ) (f:κ):DyadicJet ι κ :=
  let m:=DyadicIvl.mul S
  let b:=DyadicJet.freshBound S x y
  ⟨m x.c y.c,fun i=>(m x.c (y.a i)).add (m y.c (x.a i)),
    fun i j=>((m x.c (y.H i j)).add (m y.c (x.H i j))).add (m ((m (x.a i) (y.a j)).add (m (x.a j) (y.a i))) (DyadicIvl.ofFrac S 1 2)),
    fun k=>if k=f then ⟨b,b⟩ else (m x.c (y.k k)).add (m y.c (x.k k))⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem DyadicJet.add_sound {S:ℤ} {X Y:DyadicJet ι κ} {x y:TaylorModel ι κ} (hx:X.Sound S x) (hy:Y.Sound S y) : (X.add Y).Sound S (x.add y) := by
  exact ⟨DyadicIvl.add_holds hx.1 hy.1,fun i=>DyadicIvl.add_holds (hx.2.1 i) (hy.2.1 i),fun i j=>DyadicIvl.add_holds (hx.2.2.1 i j) (hy.2.2.1 i j),fun k=>DyadicIvl.add_holds (hx.2.2.2 k) (hy.2.2.2 k)⟩

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem DyadicJet.scale_sound {S:ℤ} (hS:0<S) {C:DyadicIvl} {c:ℝ} (hc:C.Holds S c) {X:DyadicJet ι κ} {x:TaylorModel ι κ} (hx:X.Sound S x) : (DyadicJet.scale S C X).Sound S (x.smul c) := by
  exact ⟨DyadicIvl.mul_holds hS hc hx.1,fun i=>DyadicIvl.mul_holds hS hc (hx.2.1 i),fun i j=>DyadicIvl.mul_holds hS hc (hx.2.2.1 i j),fun k=>DyadicIvl.mul_holds hS hc (hx.2.2.2 k)⟩

theorem DyadicJet.mulAt_sound {S:ℤ} (hS:0<S) {X Y:DyadicJet ι κ} {x y:TaylorModel ι κ} (hx:X.Sound S x) (hy:Y.Sound S y) (f:κ) (hxf:x.k f=0) (hyf:y.k f=0) :
    (DyadicJet.mulAt S X Y f).Sound S (x.mulAt y ((DyadicJet.freshBound S X Y:ℝ)/S) f) := by
  have hh: (DyadicIvl.ofFrac S 1 2).Holds S (1/2:ℝ) := by simpa using (DyadicIvl.ofFrac_holds (S:=S) (a:=1) (b:=2) (by norm_num))
  refine ⟨DyadicIvl.mul_holds hS hx.1 hy.1,fun i=>DyadicIvl.add_holds (DyadicIvl.mul_holds hS hx.1 (hy.2.1 i)) (DyadicIvl.mul_holds hS hy.1 (hx.2.1 i)),?_,?_⟩
  · intro i j
    have ha:=DyadicIvl.add_holds (DyadicIvl.mul_holds hS hx.1 (hy.2.2.1 i j)) (DyadicIvl.mul_holds hS hy.1 (hx.2.2.1 i j))
    have hb:=DyadicIvl.mul_holds hS (DyadicIvl.add_holds (DyadicIvl.mul_holds hS (hx.2.1 i) (hy.2.1 j)) (DyadicIvl.mul_holds hS (hx.2.1 j) (hy.2.1 i))) hh
    simpa [DyadicJet.mulAt,TaylorModel.mulAt,div_eq_mul_inv] using DyadicIvl.add_holds ha hb
  · intro k; by_cases hk:k=f
    · subst k
      have hs: (S:ℝ)≠0 := by exact_mod_cast hS.ne'
      simp [DyadicJet.mulAt,TaylorModel.mulAt,hxf,hyf,DyadicIvl.Holds,mul_div_cancel₀ _ hs]
    · simpa [DyadicJet.mulAt,TaylorModel.mulAt,hk] using DyadicIvl.add_holds (DyadicIvl.mul_holds hS hx.1 (hy.2.2.2 k)) (DyadicIvl.mul_holds hS hy.1 (hx.2.2.2 k))
#print axioms DyadicJet.mulAt_sound
end
end ChapterSixVolume
