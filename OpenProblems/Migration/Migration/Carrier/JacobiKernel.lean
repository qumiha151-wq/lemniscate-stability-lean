import Migration.Carrier.JacobiRecovery

/-! # Every homogeneous field is the normal component of an infinitesimal similarity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

def mode (A B U V : ℝ) :=
  Chart.v (fun s => A*X s-B*Y s+U) (fun s => A*Y s+B*X s+V)

theorem mode_chart (A B U V : ℝ) :
    Chart 0 (fun _ => A) (fun _ => B)
      (fun s => A*X s-B*Y s+U) (fun s => A*Y s+B*X s+V) := by
  constructor
  · intro s; simpa using hasDerivAt_const s A
  · intro s; simpa using hasDerivAt_const s B
  · intro s
    simpa using (((X_d s).const_mul A).sub ((Y_d s).const_mul B)).add_const U
  intro s
  simpa using (((Y_d s).const_mul A).add ((X_d s).const_mul B)).add_const V

theorem zero_d (j : ∀ s, HasDerivAt f 0 s) (s : ℝ) : f s = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (j t).differentiableAt)
    (fun t => (j t).deriv) s 0

theorem Chart.kernel (j : Chart 0 a b x y) :
    Chart.v x y = mode (a 0) (b 0) (x 0) (y 0) := by
  have h := zero_d (f := a) (fun s => by simpa using j.da s)
  have k := zero_d (f := b) (fun s => by simpa using j.db s)
  have e : x = (fun s => a 0*X s - b 0*Y s+x 0) := by
    funext s
    have d (t : ℝ) : HasDerivAt (fun t => x t - (a 0*X t-b 0*Y t)) 0 t := by
      apply ((j.dx t).sub (((X_d t).const_mul (a 0)).sub
        ((Y_d t).const_mul (b 0)))).congr_deriv
      simp [h t,k t]
    simpa [sub_eq_iff_eq_add,add_comm] using zero_d d s
  have u : y = (fun s => a 0*Y s + b 0*X s+y 0) := by
    funext s
    have d (t : ℝ) : HasDerivAt (fun t => y t - (a 0*Y t+b 0*X t)) 0 t := by
      apply ((j.dy t).sub (((Y_d t).const_mul (a 0)).add
        ((X_d t).const_mul (b 0)))).congr_deriv
      simp [h t,k t]
    simpa [sub_eq_iff_eq_add,add_comm] using zero_d d s
  exact congrArg₂ Chart.v e u

def Null (u : ℝ → ℝ) : Prop := ∃ V : Jet, V.v = u ∧ ∀ s, V.J s = 0

theorem null_iff : Null f ↔ ∃ A B U V, f = mode A B U V := by
  change (∃ V : Jet, V.v = f ∧ ∀ s, V.J s = (0:ℝ → ℝ) s) ↔ _
  rw [chart_iff (f := 0) continuous_const]
  constructor
  · rintro ⟨a,b,x,y,j,rfl⟩
    exact ⟨_,_,_,_,j.kernel⟩
  rintro ⟨A,B,U,V,rfl⟩
  exact ⟨_,_,_,_,mode_chart A B U V,rfl⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chart.kernel
#print axioms MigrationGeometry.Carrier.null_iff
