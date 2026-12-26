import DyadicJetOps
namespace ChapterSixVolume

/- The original source file was lost in the work-volume rollback. The
interface below is re-proved from the exact surviving dependent sources
and the old compiled applications of array_getD_ofFn_fin. The numerical
coordinate order and defaults are the original ones. No original object
or source identity is asserted for this reconstructed helper. -/
structure FrozenDyadicJet where
  c : DyadicIvl
  a : Array DyadicIvl
  H : Array (Array DyadicIvl)
  k : Array DyadicIvl

def DyadicJet.freeze {n K:ℕ} (D:DyadicJet (Fin n) (Fin K)):FrozenDyadicJet :=
  ⟨D.c,Array.ofFn D.a,Array.ofFn (fun i=>Array.ofFn (D.H i)),Array.ofFn D.k⟩

def FrozenDyadicJet.thaw (D:FrozenDyadicJet) (n K:ℕ):DyadicJet (Fin n) (Fin K) :=
  ⟨D.c,fun i=>D.a.getD i.val ⟨0,0⟩,
    fun i j=>(D.H.getD i.val #[]).getD j.val ⟨0,0⟩,
    fun k=>D.k.getD k.val ⟨0,0⟩⟩

theorem array_getD_ofFn_fin {α:Type*} {n:ℕ} (f:Fin n→α) (i:Fin n) (d:α):
    (Array.ofFn f).getD i.val d=f i:=by
  simp [Array.getD_eq_getD_getElem?,i.isLt]

theorem thaw_freeze {n K:ℕ} (D:DyadicJet (Fin n) (Fin K)):
    D.freeze.thaw n K=D:=by
  cases D with
  | mk c a H k =>
    change DyadicJet.mk c (fun i=>(Array.ofFn a).getD i.val ⟨0,0⟩)
      (fun i j=>((Array.ofFn (fun q:Fin n=>Array.ofFn (H q))).getD i.val #[]).getD j.val ⟨0,0⟩)
      (fun i=>(Array.ofFn k).getD i.val ⟨0,0⟩)=DyadicJet.mk c a H k
    simp only [array_getD_ofFn_fin]

def FrozenDyadicJet.add (x y:FrozenDyadicJet) (n K:ℕ):FrozenDyadicJet :=
  ((x.thaw n K).add (y.thaw n K)).freeze

def FrozenDyadicJet.scale (x:FrozenDyadicJet) (S:ℤ) (c:DyadicIvl) (n K:ℕ):FrozenDyadicJet :=
  (DyadicJet.scale S c (x.thaw n K)).freeze

def FrozenDyadicJet.mulAt (x y:FrozenDyadicJet) (S:ℤ) (n K:ℕ) (f:Fin K):FrozenDyadicJet :=
  (DyadicJet.mulAt S (x.thaw n K) (y.thaw n K) f).freeze

#print axioms array_getD_ofFn_fin
#print axioms thaw_freeze
end ChapterSixVolume
