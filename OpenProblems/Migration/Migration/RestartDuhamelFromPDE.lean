import Migration.RestartDuhamelSlab

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.PhysicalModes
namespace SmoothSlab
variable {h : ℝ} (c : SmoothSlab h)

/-- Clamp the time only to give Lean a total function. The PDE is imposed
exclusively on the open interval; the geometric data are forward in time. -/
def extend (hh:0<h) (t:ℝ) := c.angle (projIcc 0 h hh.le t)

def initialData (hh:0<h) : Data :=
  ⟨fun n=>c.spectrum n ⟨0,le_rfl,hh.le⟩,(lp.memℓp c.spectrum).mono'
    (fun n=>(c.spectrum n).norm_coe_le_norm ⟨0,le_rfl,hh.le⟩)⟩

/-- Passing the PDE through the Fourier integral and then integrating in
time identifies the entire trajectory with its Picard expression. -/
theorem fixed_of_pde (hh:0<h) {N:ℝ→ℝ→ℂ}
    (cN:ContinuousOn (fun z:ℝ×ℝ=>N z.1 z.2) (Ioo 0 h ×ˢ Icc 0 period))
    (cn:∀t∈Ioo 0 h,Continuous (N t))
    (pde:∀t∈Ioo 0 h,∀s∈Icc 0 period,HasDerivAt (fun r=>c.extend hh r s)
        (N t s-iteratedDeriv 4 (c.extend hh t) s) t)
    (nonlinear:∀t∈Ioo 0 h,∀n,coeff (N t) n=IccExtend hh.le (angleRhs c.spectrum n) t) :
    picard hh (c.initialData hh) c.spectrum=c.spectrum := by
  apply fixed_of_strong hh _ _ (fun _=>rfl)
  intro n t ht
  have cm : Continuous (fun z:ℝ×ℝ=>(projIcc 0 h hh.le z.1,z.2)) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have d:=project_pde (F:=c.extend hh) isOpen_Ioo (c.continuous.comp cm).continuousOn cN
    (c.continuousFourth.comp cm).continuousOn (fun _ _=>c.periodic _) (fun _ _=>c.smooth _) cn pde n ht
  rw [nonlinear t ht n] at d
  exact d

end SmoothSlab
end MigrationGeometry.RestartDuhamel.PhysicalModes
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab.fixed_of_pde
