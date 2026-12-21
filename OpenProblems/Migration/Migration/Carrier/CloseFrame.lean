import Migration.Carrier.ForcedFrame

/-! # Eliminate the period defect using a single similarity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


theorem Chart.adjust (j : Chart f a b x y) (A B U V : ℝ) :
    Chart f (fun s => a s + A) (fun s => b s + B)
      (fun s => x s + (A*X s - B*Y s + U)) (fun s => y s + (A*Y s + B*X s + V)) := by
  constructor
  · exact fun s => (j.da s).add_const _
  · exact fun s => (j.db s).add_const _
  · intro s
    apply ((j.dx s).add ((((X_d s).const_mul A).sub
      ((Y_d s).const_mul B)).add_const U)).congr_deriv
    ring
  intro s
  apply ((j.dy s).add ((((Y_d s).const_mul A).add
    ((X_d s).const_mul B)).add_const V)).congr_deriv
  ring

def horiz (f : ℝ → ℝ) := -run f (2*π)/step
def vert (f : ℝ → ℝ) := -rise f (2*π)/step
def lifted (f : ℝ → ℝ) (U V : ℝ) (s : ℝ) :=
  Chart.v (run f) (rise f) s + mode (horiz f) (vert f) U V s

theorem lifted_period (c : Continuous f) (q : Function.Periodic f (2*π))
    (z : Balanced f) (U V : ℝ) : Function.Periodic (lifted f U V) (2*π) := by
  obtain ⟨t,b⟩ := force_period c q z
  intro s
  have h : run f (s+2*π) = run f s + run f (2*π) := by
    apply prim_shift (((flux_cont c).mul tx_cont).sub ((spin_cont c).mul ty_cont))
    intro r
    simp only [Pi.sub_apply,Pi.mul_apply,t r,b r,tx_period r,ty_period r]
  have v : rise f (s+2*π) = rise f s + rise f (2*π) := by
    apply prim_shift (((flux_cont c).mul ty_cont).add ((spin_cont c).mul tx_cont))
    intro r
    simp only [Pi.add_apply,Pi.mul_apply,t r,b r,tx_period r,ty_period r]
  have e := mode_shift (horiz f) (vert f) U V s
  rw [sub_eq_iff_eq_add] at e
  unfold lifted
  rw [e]
  simp only [Chart.v,h,v,tx_period s,ty_period s,translate,horiz,vert]
  have i := step_pos
  field_simp
  ring

theorem lifted_solves (c : Continuous f) (U V : ℝ) :
    ∃ W : Jet, W.v = lifted f U V ∧ ∀ s, W.J s = f s := by
  apply (chart_iff c).mpr
  refine ⟨_,_,_,_,(forced c).adjust (horiz f) (vert f) U V,?_⟩
  funext s
  simp only [lifted,mode,Chart.v]
  ring

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.lifted_period
#print axioms MigrationGeometry.Carrier.lifted_solves
