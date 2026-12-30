import KSFullDeckClass

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal

def rows : AddSubgroup ((V → Pair) × (Γ →+ Period)) where
  carrier := {v | ContDiff ℂ ω v.1 ∧
    ∀ l z, v.1 (shift l z) = v.1 z + holonomy (v.2 l)}
  zero_mem' := by
    refine ⟨contDiff_const,fun l z => ?_⟩
    change (0:Pair) = 0 + holonomy 0
    rw [map_zero,add_zero]
  add_mem' := by
    rintro u v ⟨h,e⟩ ⟨t,k⟩
    refine ⟨h.add t,fun l z => ?_⟩
    change u.1 _ + v.1 _ = u.1 z + v.1 z + holonomy (u.2 l + v.2 l)
    rw [e,k,map_add,add_add_add_comm]
  neg_mem' := by
    rintro u ⟨h,e⟩
    refine ⟨h.neg,fun l z => ?_⟩
    change -u.1 _ = -u.1 z + holonomy (-(u.2 l))
    rw [e,map_neg,neg_add]

abbrev Slot := ↥rows
abbrev Key := Pair × Period

def input (u : Slot) (z : V) := u.val.1 z
def charge (u : Slot) := u.val.2

theorem entire (u : Slot) : ContDiff ℂ ω (input u) := u.property.1

theorem translate (u : Slot) (a : Γ) (z : V) :
    input u (shift a z) = input u z + displacement (charge u a) := u.property.2 _ _

def read (a : Γ) (z : V) : Slot →+ Key where
  toFun u := (input u z,charge u a)
  map_zero' := rfl
  map_add' _ _ := rfl

def first : Slot :=
  ⟨(fun z => (z 2,z 3),0),by fun_prop,fun l z => by simp [shift,offset]⟩

def secondKey : Slot :=
  ⟨(fun z => (z 0,z 1),0),by fun_prop,fun l z => by simp [shift,offset]⟩

def spectatorA : Slot :=
  ⟨(fun z => (z 4,z 5),AddMonoidHom.fst _ _),by fun_prop,fun _ _ => rfl⟩

def spectatorB : Slot :=
  ⟨(fun z => (z 6,z 7),AddMonoidHom.snd _ _),by fun_prop,fun _ _ => rfl⟩

def slots (k : Fin 6) : KSLocal.Chart Slot :=
  KSLocal.Chart.unsplit k ⟨first,secondKey,spectatorA,spectatorB⟩

def compare (v : KSLocal.Chart Slot) (a : Γ) (z : V) : KSLocal.Chart Key :=
  ⟨read a z v.x,read a z v.w,read a z v.a,read a z v.b⟩

theorem parameters (k : Fin 6) (a : Γ) (z : V) :
    KSLocal.Chart.split k (compare (slots k) a z) =
      ⟨((z 2,z 3),0),((z 0,z 1),0),((z 4,z 5),a.1),((z 6,z 7),a.2)⟩ := by
  have h := KSPatch.natural k (read a z) (KSPatch.vector (slots k))
  rw [KSPatch.split,KSPatch.split,KSPatch.tupleVec,slots,KSLocal.Chart.forwards] at h
  have e := congrArg KSPatch.tuple h
  rw [KSPatch.tupleVec] at e
  exact e

theorem lies (k : Fin 6) (a : Γ) {z : V} (h : plane z) :
    (compare (slots k) a z).meets k := by
  obtain ⟨r,s,t,u⟩ := h
  have q := parameters k a z
  rw [r,s,t,u] at q
  exact ⟨congrArg KSLocal.Chart.x q,congrArg KSLocal.Chart.w q⟩

end
end KSDeck