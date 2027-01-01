import GraphPairFour

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def change (B : Module.End ℚ V) (s : ℚ) : Module.End ℚ (V × V) where
  toFun p := (s • p.2, B p.1)
  map_add' := by intros; simp [smul_add]
  map_smul' := by
    intros
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
    module

theorem change_eq (B : Module.End ℚ V) (s : ℚ) (p : V × V) :
    change B s p = (s • p.2, B p.1) := rfl

theorem change_sim {q : Form V} {B : Module.End ℚ V} {s : ℚ} (hb : Sim q B (s^2)) :
    Sim (both q) (change B s) (s^2) := by
  intro x y
  rw [change_eq,change_eq,both_eq,both_eq]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [hb]
  ring

end GraphPair
