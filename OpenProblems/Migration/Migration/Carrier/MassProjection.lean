import Migration.Carrier.CellMass

/-! # The orthogonal projection away from both translations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


theorem translate_cont (U V : ℝ) : Continuous (translate U V) :=
  (ty_cont.neg.mul continuous_const).add (tx_cont.mul continuous_const)

theorem moment_translate (cg : Continuous g) (U V : ℝ) :
    moment g (translate U V) = -U*moment g ty + V*moment g tx := by
  rw [show translate U V = (fun s => -U * ty s + V * tx s) by
    funext s; unfold translate; ring]
  exact moment_mix cg ty_cont tx_cont _ _

theorem moment_add (cg : Continuous g) (ca : Continuous a) (cb : Continuous b) :
    moment g (fun s => a s + b s) = moment g a + moment g b := by
  simpa only [one_mul] using moment_mix cg ca cb 1 1

def remove (f : ℝ → ℝ) (s : ℝ) :=
  f s + translate (moment ty f / (4*π/3)) (-moment tx f / (2*π/3)) s

theorem remove_balanced (c : Continuous f) : Balanced (remove f) := by
  have h := pi_pos
  unfold remove Balanced
  constructor
  · rw [moment_add ty_cont c (translate_cont _ _),moment_translate ty_cont,
      mass_ty,mass_cross]
    field_simp
    ring
  rw [moment_add tx_cont c (translate_cont _ _),moment_translate tx_cont,
    mass_tx,moment_comm tx ty,mass_cross]
  field_simp
  ring

theorem remove_fix (h : Balanced f) : remove f = f := by
  funext s
  simp [remove,translate,h.1,h.2]

theorem balanced_translate {U V : ℝ} (h : Balanced (translate U V)) : U = 0 ∧ V = 0 := by
  obtain ⟨m,n⟩ := h
  rw [moment_translate ty_cont,mass_cross,mass_ty,mul_zero,add_zero] at m
  rw [moment_translate tx_cont,mass_tx,moment_comm tx ty,mass_cross,mul_zero,zero_add] at n
  exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (by positivity)),
    (mul_eq_zero.mp n).resolve_right (by positivity)⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.remove_balanced
#print axioms MigrationGeometry.Carrier.balanced_translate
