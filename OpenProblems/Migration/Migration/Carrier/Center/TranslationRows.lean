import Migration.Carrier.Center.CentralResidual

/-! # Fourier coefficients of every complexified translation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution
variable {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℤ → E}

def normalX (s : ℝ) : ℂ := -(ty s:ℂ)
def normalY (s : ℝ) : ℂ := tx s

theorem translation_rows {g : ℝ → ℂ} (d : Translation g) :
    ∃ a b : ℂ, ∀ l, cf 0 g l = a * cf 0 normalX l + b * cf 0 normalY l := by
  obtain ⟨u,v,w,z,rfl⟩ := d
  let a : ℂ := ⟨u,w⟩
  let b : ℂ := ⟨v,z⟩
  have e : pairC (translate u v) (translate w z) =
      fun x => a * normalX x + b * normalY x := by
    funext x
    apply Complex.ext <;> simp [pairC,translate,normalX,normalY,a,b] <;> ring
  have r : Continuous normalX := (Complex.continuous_ofReal.comp ty_cont).neg
  have t : Continuous normalY := Complex.continuous_ofReal.comp tx_cont
  refine ⟨a,b,fun l => ?_⟩
  rw [e,cf_add (f := fun x => a * normalX x) (g := fun x => b * normalY x)
      0 l (continuous_const.mul r) (continuous_const.mul t),
    cf_const_mul,cf_const_mul]

def Orthogonal (f : ℤ → E) :=
  HasSum (fun l => conj (cf 0 normalX l) • f l) 0 ∧
  HasSum (fun l => conj (cf 0 normalY l) • f l) 0

theorem Orthogonal.vanish (q : Orthogonal f) {g : ℝ → ℂ} (d : Translation g) :
    HasSum (fun l => conj (cf 0 g l) • f l) 0 := by
  obtain ⟨a,b,e⟩ := translation_rows d
  have y := (q.1.const_smul (conj a)).add (q.2.const_smul (conj b))
  rw [smul_zero,smul_zero,add_zero] at y
  apply y.congr_fun
  intro l
  rw [e,map_add,map_mul,map_mul,add_smul,mul_smul,mul_smul]

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.translation_rows
#print axioms MigrationGeometry.Carrier.Center.Orthogonal.vanish
