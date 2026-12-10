import Migration.InitialMeanPrimitive

noncomputable section
open Finset
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

def angleQ : ℚ := 17412732842540848559153196648355025/10384593717069655257060992658440192
def startR : ℚ := -476438165996451/2^52
def startI : ℚ := 4478327397329999/2^52
def mulI : ℕ→ℚ×ℚ
  | 0=>(1,0)
  | n+1=>let p:=mulI n;(-p.2,p.1)
def taylorQ (q:ℚ) : ℕ→ℚ×ℚ
  | 0=>(0,0)
  | n+1=>
    let s:=taylorQ q n
    let a:=q^n/(n.factorial:ℚ)
    let i:=mulI n
    (s.1+a*i.1,s.2+a*i.2)
def qc (p:ℚ×ℚ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I

theorem mulI_cast (n:ℕ) : qc (mulI n)=Complex.I^n := by
  induction n with
  | zero=>simp [mulI,qc]
  | succ n ih=>
    rw [pow_succ,←ih]
    simp only [mulI,qc,Rat.cast_neg]
    linear_combination -((mulI n).2:ℂ)*Complex.I_sq

theorem taylor_cast (q:ℚ) (n:ℕ) :
    qc (taylorQ q n)=∑j∈range n, ((q:ℂ)*Complex.I)^j/(j.factorial:ℂ) := by
  induction n with
  | zero=>simp [taylorQ,qc]
  | succ n ih=>
    rw [sum_range_succ,←ih,mul_pow,←mulI_cast]
    simp only [taylorQ,qc,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
    ring

theorem angle_origin : initialAngle 0=(angleQ:ℝ) := by
  have s (ms:List Mode) : series ms 0=(((ms.map fun m=>m.2.1).sum:ℤ):ℝ) := by
    simp [series,List.map_map,Function.comp_def]
  have n : (referenceModes.map fun m=>m.2.1).sum=7702480837506 := by decide +kernel
  rw [initialAngle,raw,s,n]
  norm_num [angleQ]

theorem field_origin_estimate :
    ‖field 0-qc (startR,startI)‖≤2/(10:ℝ)^12 := by
  let z:ℂ:=(angleQ:ℂ)*Complex.I
  have e : field 0=Complex.exp z := by
    unfold field GeometricRate.direction z
    rw [angle_origin]
    norm_cast
  have hn : ‖z‖=(angleQ:ℝ) := by
    simp [z,angleQ]
  have approx := Complex.exp_bound' (x:=z) (n:=33) (by rw [hn];norm_num [angleQ])
  have eq : (∑m∈range 33,z^m/(m.factorial:ℂ))=qc (taylorQ angleQ 33) :=
    (taylor_cast angleQ 33).symm
  rw [eq,hn] at approx
  have tail : ‖Complex.exp z-qc (taylorQ angleQ 33)‖≤1/(10:ℝ)^15 := by
    apply approx.trans
    norm_num [angleQ,Nat.factorial]
  have number :
      |(taylorQ angleQ 33).1-startR|+|(taylorQ angleQ 33).2-startI|≤1999/(10:ℚ)^15 := by
    decide +kernel
  have dist : ‖qc (taylorQ angleQ 33)-qc (startR,startI)‖≤1999/(10:ℝ)^15 := by
    let s:=taylorQ angleQ 33
    have eqn : qc s-qc (startR,startI)=((s.1-startR:ℚ):ℂ)+((s.2-startI:ℚ):ℂ)*Complex.I := by
      simp only [qc,Rat.cast_sub];ring
    change ‖qc s-qc (startR,startI)‖≤_
    rw [eqn]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one]
    have casted : ((|s.1-startR|+|s.2-startI|:ℚ):ℝ)≤((1999/10^15:ℚ):ℝ) :=
      Rat.cast_le.mpr number
    convert casted using 1 <;> norm_cast
    norm_num
  rw [e]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add tail dist).trans (by norm_num))

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
