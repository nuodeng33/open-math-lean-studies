import GraphPairBase

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def form (q : Form V) (h : ℚ) : Form (V × V) :=
  LinearMap.mk₂ ℚ (fun x y => q x.1 y.1 + h*q x.2 y.2)
    (by intros; simp [map_add]; ring)
    (by intros; simp [map_smul]; ring)
    (by intros; simp [map_add]; ring)
    (by intros; simp [map_smul]; ring)

def plane (J : Module.End ℚ V) (h x y z : ℚ) : Module.End ℚ (V × V) where
  toFun p := (x • J p.1 - (h*y) • p.2 + (h*z) • J p.2,
              y • p.1 + z • J p.1 - x • J p.2)
  map_add' := by intros; ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> module
  map_smul' := by intros; ext <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,
      RingHom.id_apply] <;> module

theorem form_eq (q : Form V) (h : ℚ) (x y : V × V) :
    form q h x y = q x.1 y.1 + h*q x.2 y.2 := rfl

theorem plane_eq (J : Module.End ℚ V) (h x y z : ℚ) (p : V × V) :
    plane J h x y z p = (x • J p.1 - (h*y) • p.2 + (h*z) • J p.2,
                        y • p.1 + z • J p.1 - x • J p.2) := rfl

end GraphPair
