import Migration.SupportWitness
import Migration.InitialMeanSignal
import Migration.RestartFieldCoefficient

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

abbrev Row := ℤ×ℤ×ℤ
def reflectRow (r:Row) : Row := (-r.1,r.2.1,-r.2.2)
def signalRow (r:Row) (x:ℝ) := ((r.2.1:ℂ)+(r.2.2:ℂ)*Complex.I)*carrier r.1 x
def zpair (r:ℤ×ℤ) : ℂ := (r.1:ℂ)+(r.2:ℂ)*Complex.I
def combineZ (p q:ℤ×ℤ) : ℤ×ℤ := (p.1+q.1,p.2+q.2)
def moment (onlyZero:Bool) (k:ℤ) : Table→ℤ×ℤ
  | .entry r i=>if onlyZero && k != 0 then (0,0) else (r,i)
  | .join n l r=>combineZ (moment onlyZero k l) (moment onlyZero (k+n) r)

theorem reflect_row (r:Row) (x:ℝ) :
    signalRow (reflectRow r) x=star (signalRow r x) := by
  simp only [signalRow,reflectRow,star_mul,star_add,Complex.star_def,
    Complex.conj_I,Int.cast_neg]
  rw [carrier,carrier,←Complex.exp_conj]
  simp
  ring

theorem reflect_signal {t u:Table} {k j:ℤ}
    (h:u.rows j=((t.rows k).map reflectRow).reverse) (x:ℝ) :
    u.signal j x=star (t.signal k x) := by
  change ((u.rows j).map (fun r=>signalRow r x)).sum=star (((t.rows k).map (fun r=>signalRow r x)).sum)
  rw [h,List.map_reverse,List.sum_reverse,List.map_map]
  induction t.rows k with
  | nil=>simp
  | cons a v ih=>simp only [List.map_cons,List.sum_cons,star_add,Function.comp_apply,reflect_row,ih]

theorem zpair_add (p q:ℤ×ℤ) : zpair (combineZ p q)=zpair p+zpair q := by
  simp only [zpair,combineZ,Int.cast_add];ring

theorem at_origin (t:Table) (k:ℤ) : t.signal k 0=zpair (moment false k t) := by
  induction t generalizing k with
  | entry r i=>simp [Table.signal,Table.wave_entry,carrier,moment,zpair]
  | join n l r hl hr=>rw [Table.signal,Table.wave_join,moment,zpair_add,←hl,←hr];rfl

theorem carrier_mean (k:ℤ) : average (carrier k)=if k=0 then 1 else 0 := by
  have h:=Field.coeff_wave k 0
  rw [Field.coeff_integral] at h
  have p (x:ℝ) : Field.wave k x=carrier k x := by unfold Field.wave carrier;push_cast;ring_nf
  simp only [neg_zero,show ∀x:ℝ,Field.wave 0 x=1 from fun x=>by simp [Field.wave],one_mul,p,one_div] at h
  by_cases hk:k=0
  · simpa [average,hk] using h
  · simpa [average,hk,Pi.single_eq_of_ne (Ne.symm hk)] using h

theorem mean_signal (t:Table) (k:ℤ) : average (t.signal k)=zpair (moment true k t) := by
  induction t generalizing k with
  | entry r i=>
    have e : Table.signal k (.entry r i)=fun x=>((r:ℂ)+(i:ℂ)*Complex.I)*carrier k x :=
      funext fun x=>Table.wave_entry _ _ _ _ _
    rw [e,average,intervalIntegral.integral_const_mul,←mul_smul_comm,←average,carrier_mean]
    by_cases eq:k=0 <;> simp [moment,zpair,eq]
  | join n l r hl hr=>
    have e : Table.signal k (.join n l r)=fun x=>l.signal k x+r.signal (k+n) x :=
      funext fun x=>Table.wave_join _ _ _ _ _ _
    rw [e,average,intervalIntegral.integral_add (f:=l.signal k) (g:=r.signal (k+n))
      ((Table.wave_continuous _ _ _).intervalIntegrable ..) ((Table.wave_continuous _ _ _).intervalIntegrable ..),
      smul_add,moment,zpair_add,←hl,←hr];rfl

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
