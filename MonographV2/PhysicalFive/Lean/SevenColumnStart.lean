import SevenColumnRows

/-! Extraction of all regular and augmented Jacobian columns, and of the cubic correction. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 1250000

def seed (x b c : K) (i : ℕ) : Block :=
  ⟨x.val,Columns.radix^i,1,b.val,0,0,2*c.val,0⟩

def start (a b c : Input K) : Input Block :=
  ((fun i => seed (a.1 i) (b.1 i) (c.1 i) i.val),
   (fun i => seed (a.2.1 i) (b.2.1 i) (c.2.1 i) (11+i.val)),
   (fun i => seed (a.2.2.1 i) (b.2.2.1 i) (c.2.2.1 i) (24+i.val)),
   seed a.2.2.2.1 b.2.2.2.1 c.2.2.2.1 37,seed a.2.2.2.2 b.2.2.2.2 c.2.2.2.2 38)

theorem seed_ok (x b c : K) (i j : ℕ) :
    Check j (seed x b c i) (liftJ x (if i=j then 1 else 0) 0)
      (liftJ x b 0) (liftJ x b c) := by
  refine ⟨ZMod.natCast_zmod_val x,Columns.Holds.single j i,?_,?_⟩ <;>
    simp [seed,liftJ]

theorem initial (a b c : Input K) (j : Fin 39) :
    CheckInput j.val (start a b c) (jetZ a (basisK j) 0) (jetZ a b 0) (jetZ a b c) := by
  refine ⟨fun i => seed_ok _ _ _ _ _,fun i => seed_ok _ _ _ _ _,fun i => seed_ok _ _ _ _ _,?_,?_⟩
  · simpa only [jetZ,basisK,eq_comm (a:=j.val)] using!
      seed_ok a.2.2.2.1 b.2.2.2.1 c.2.2.2.1 37 j.val
  simpa only [jetZ,basisK,eq_comm (a:=j.val)] using!
    seed_ok a.2.2.2.2 b.2.2.2.2 c.2.2.2.2 38 j.val

def word (w : Block) : ℕ := w.g + 211*w.e * Columns.radix^37
def bound (w : Block) : ℕ := w.m + 211*w.e*1
def third (w : Block) (s : ℕ) : ℕ := (w.s+(s+420)*w.f)%421

theorem decoded {n : ℕ} {T : Rows n} {a b c : Input K} {j : Fin 39} {i : Fin n}
    {w : Block}
    (h : Check j.val w (T (jetZ a (basisK j) 0) i) (T (jetZ a b 0) i) (T (jetZ a b c) i))
    (hb : bound w < Columns.radix) :
    (Columns.digit (word w) j.val : K) = augK T a b (basisK j) i := by
  have ht := (h.linear.add ((Columns.Holds.single j.val 37).mul (211*w.e))).extract hb
  have he := congrArg Jet.e h.left
  change (w.e:K) = _ at he
  unfold augK
  refine ht.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,he,mul_comm (211 * _)]
  simp only [basisK,eq_comm (a:=j.val)]

theorem observed {n : ℕ} {T : Rows n} {a b c : Input K} {j : Fin 39} {i : Fin n}
    {w : Block}
    (h : Check j.val w (T (jetZ a (basisK j) 0) i) (T (jetZ a b 0) i) (T (jetZ a b c) i)) :
    (third w c.2.2.2.1.val : K) = cubicK T a b c i := by
  have hf := congrArg Jet.f h.left
  have hs := congrArg Jet.f h.right
  change (w.f:K) = _ at hf
  change (w.s:K) = _ at hs
  rw [third,cast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    ZMod.natCast_zmod_val,hf,hs,show (420:K) = -1 by decide,← sub_eq_add_neg]
  rfl

#print axioms initial
#print axioms decoded
#print axioms observed
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
