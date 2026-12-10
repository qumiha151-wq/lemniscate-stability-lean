import Migration.InitialMeanFourier

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Table

theorem project_const_index (f:ℤ→ℤ→ℤ) (t:Table) (u v:ℤ) :
    t.project (fun _=>f) u=t.project (fun _=>f) v := by
  induction t generalizing u v with
  | entry=>rfl
  | join n l r hl hr=>simp only [project,hl u v,hr (u+n) (v+n)]

theorem wave_combine (f g:ℤ→ℤ→ℤ→ℤ) (k:ℤ) (t:Table) (x:ℝ) :
    t.wave (fun j r i=>(f j r i:ℂ)) k x+
      t.wave (fun j r i=>(g j r i:ℂ)) k x*Complex.I=
      t.wave (fun j r i=>(f j r i:ℂ)+(g j r i:ℂ)*Complex.I) k x := by
  induction t generalizing k with
  | entry=>simp only [wave_entry];ring
  | join n l r hl hr=>
    simp only [wave_join]
    rw [←hl,←hr]
    ring

theorem asPair_value (k:ℤ) (t:Table) (x:ℝ) :
    carrier k x*pairValue (asPair t) x=t.signal k x := by
  rw [asPair,pairValue,mul_add,←mul_assoc,project_const_index (fun r _=>r) t 0 k,
    project_const_index (fun _ i=>i) t 0 k,value_project,value_project]
  exact wave_combine _ _ k t x

theorem derivative_value (m:ℕ) (t:Table) (x:ℝ) :
    carrier (-(m:ℤ)) x*pairValue (angularDerivative m t) x=t.dsignal (-(m:ℤ)) x := by
  rw [angularDerivative,pairValue,mul_add,←mul_assoc,value_project,value_project,wave_combine]
  simp only [dsignal,Int.cast_mul,Int.cast_neg]

theorem wave_continuous (f:ℤ→ℤ→ℤ→ℂ) (k:ℤ) (t:Table) : Continuous (t.wave f k) := by
  induction t generalizing k with
  | entry r i =>
    exact (show Continuous (fun x=>f k r i*carrier k x) from
      continuous_const.mul (continuous_iff_continuousAt.mpr (fun x=>(carrier_deriv k x).continuousAt))).congr
        (fun x=>(wave_entry f k r i x).symm)
  | join n l r hl hr=>exact ((hl k).add (hr (k+n))).congr (fun x=>(wave_join f k n l r x).symm)

theorem wave_periodic (f:ℤ→ℤ→ℤ→ℂ) (k:ℤ) (t:Table) :
    Function.Periodic (t.wave f k) PhysicalModes.period := by
  intro x
  induction t generalizing k with
  | entry r i=>simp only [wave_entry,carrier_periodic k x]
  | join n l r hl hr=>simp only [wave_join,hl,hr]

theorem signal_norm_le (k:ℤ) (t:Table) (x:ℝ) : ‖t.signal k x‖≤(t.mass:ℝ) := by
  induction t generalizing k with
  | entry r i =>
    rw [signal,wave_entry,norm_mul,carrier_unit,mul_one]
    apply (norm_add_le _ _).trans
    simp [mass,Complex.norm_I]
  | join n l r hl hr =>
    rw [signal,wave_join,mass,Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add (hl k) (hr (k+n)))

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Table
