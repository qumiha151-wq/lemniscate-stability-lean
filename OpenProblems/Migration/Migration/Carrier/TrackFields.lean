import Migration.Carrier.ScaledFields

/-! # Evaluate the actual geometric jets on the modulated trajectory -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def expanded (Y : ℝ → ℝ → ℂ) (p : CellPoint) := (sample Y p).asFields p.1

def reference (Y : ℝ → ℝ → ℂ) (p : CellPoint) := frozen (sample Y p).z

theorem RegularOn.track_fields (d : RegularOn Y J) (g : Follows Y J) (b : e ≠ 0)
    (h : slowTime e τ ∈ J) (x : ℝ) :
    fields (track Y e) τ x = expanded Y (e,x,slowTime e τ,e*x) := by
  have j := d.smooth _ h
  have s := fun a => da_smooth (j a)
  have m := fun a => da_smooth (s a)
  have o := smooth_slice fun a => da_smooth (m a)
  let p := (e,x,slowTime e τ,e*x)
  let z := modulation e (da Y (slowTime e τ)) (da (da (da Y)) (slowTime e τ))
  have w : deriv (track Y e τ) = z * T := funext (d.tangent b h)
  have v : (sample Y p).Matches e z x :=
    jet e x (fast (smooth_slice s)) (fast (smooth_slice m)) o _ _
  have l := time_slice (j (e*x))
  rw [g _ h] at l
  have a : dt (track Y e) τ x = (sample Y p).velocity e :=
    (motion_rate (τ := τ) (x := x) b rfl l (time_slice (s _)) (time_slice (m _))).deriv
  simp only [fields,frame_eq w,v.base,v.slope,v.two,v.three,a]
  rfl

def region (J : Set ℝ) (δ : ℝ) : Set CellPoint :=
  {p | p.1 ∈ Icc (-δ) δ ∧ p.2.2.1 ∈ J}

theorem Control.full (h : Control Y J δ) (r : Cyclic Y) {p : CellPoint}
    (hp : p ∈ region J δ) : factor Y p ≠ 0 := by
  obtain ⟨l,_,a,b⟩ := h.range r
  exact norm_pos_iff.mp (a.trans_le (b p.1 hp.1 _ hp.2 p.2.1 p.2.2.2).1)

theorem Control.expansion (h : Control Y J δ) (r : Cyclic Y) :
    Expands Prod.fst (region J δ) (fun p => jac p.2.1 (expanded Y p))
      (fun p => jac p.2.1 (reference Y p)) :=
  Scale.expansion_jac (E := CellPoint) (K := region J δ) (D := sample Y)
    (e := Prod.fst) (x := fun p : CellPoint => p.2.1)
    (fun p hp => h.base.sample_smooth (p := p) hp.2) (fun _ _ => contDiffAt_fst)
    (fun _ _ => contDiffAt_snd.fst) (fun p hp => h.full r (p := p) hp)
    (fun p hp => h.base.regular p.2.2.1 hp.2 p.2.2.2)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.track_fields
#print axioms MigrationGeometry.Carrier.Modulation.Control.full
#print axioms MigrationGeometry.Carrier.Modulation.Control.expansion
