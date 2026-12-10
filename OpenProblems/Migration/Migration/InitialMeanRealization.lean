import Migration.InitialMeanSymbol
import Migration.InitialMeanSignal
import Migration.InitialMeanIntegral

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

def trialPrimitive (m b:ℕ) (g:Table) (x:ℝ) := g.signal (-(m:ℤ)) x/(2:ℂ)^b

theorem trial_deriv (m b:ℕ) (g:Table) (x:ℝ) :
    HasDerivAt (trialPrimitive m b g) (g.dsignal (-(m:ℤ)) x/(2:ℂ)^b) x :=
  (Table.signal_deriv _ _ _).div_const _

theorem trial_error (m b:ℕ) (g r:Table) (hr:(equation m b g r).1.poly=0)
    (hi:(equation m b g r).2.poly=0) (x:ℝ) :
    1-deriv (trialPrimitive m b g) x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*trialPrimitive m b g x=
      -(r.signal (-(m:ℤ)-500) x)/(2:ℂ)^(115+b) := by
  let k:ℤ:= -(m:ℤ)-500
  let ak:=carrier (-500) x
  let gk:=carrier (-(m:ℤ)) x
  let rk:=carrier k x
  have split : rk=ak*gk := by
    dsimp only [rk,ak,gk,k]
    rw [←carrier_add]
    exact congrArg (fun j:ℤ=>carrier j x) (show -(m:ℤ)-500= -500+ -(m:ℤ) by omega)
  have shift : rk*carrier (500:ℤ) x=gk := by
    dsimp only [rk,gk,k]
    rw [←carrier_add]
    exact congrArg (fun j:ℤ=>carrier j x) (show -(m:ℤ)-500+500= -(m:ℤ) by omega)
  have cancel : rk*carrier ((m+500:ℕ):ℤ) x=1 := by
    dsimp only [rk,k]
    rw [←carrier_add,show -(m:ℤ)-500+((m+500:ℕ):ℤ)=0 by omega,carrier_zero]
  have equation_zero : pairValue (equation m b g r) x=0 := by simp [pairValue,Expr.value,hr,hi]
  simp only [equation,value_pairAdd,value_pairMul,value_pairShift,value_pairScale,value_pairNeg,value_pairScalar,
    Int.cast_pow,Int.cast_ofNat] at equation_zero
  have unpack :
      pairValue (asPair r) x=pairValue (angleSymbol referenceModes) x*pairValue (asPair g) x+
        carrier 500 x*((2:ℂ)^115*pairValue (angularDerivative m g) x)-
        carrier ((m+500:ℕ):ℤ) x*(2:ℂ)^(115+b) := by linear_combination -equation_zero
  have identity : r.signal k x=(2:ℂ)^115*Complex.I*((deriv initialAngle x:ℝ):ℂ)*g.signal (-(m:ℤ)) x+
      (2:ℂ)^115*g.dsignal (-(m:ℤ)) x-(2:ℂ)^(115+b) := by
    calc r.signal k x=rk*pairValue (asPair r) x := (Table.asPair_value k r x).symm
         _ = (ak*pairValue (angleSymbol referenceModes) x)*(gk*pairValue (asPair g) x)+
             (2:ℂ)^115*(gk*pairValue (angularDerivative m g) x)-(2:ℂ)^(115+b) := by
             rw [unpack,mul_sub,mul_add,←mul_assoc rk (carrier 500 x),shift,
               ←mul_assoc rk (carrier ((m+500:ℕ):ℤ) x),cancel,one_mul,split]
             ring
         _ = _ := by
             rw [show ak*pairValue (angleSymbol referenceModes) x=_ from symbol_is_angle x,
               show gk*pairValue (asPair g) x=_ from Table.asPair_value _ _ x,
               show gk*pairValue (angularDerivative m g) x=_ from Table.derivative_value _ _ x]
  rw [show r.signal (-(m:ℤ)-500) x=_ from identity,(trial_deriv m b g x).deriv,trialPrimitive,pow_add]
  field_simp
  ring

theorem mean_eq_finite_residual (m b:ℕ) (g r:Table) (hr:(equation m b g r).1.poly=0)
    (hi:(equation m b g r).2.poly=0) :
    discarded=average (fun x=>field x*(-(r.signal (-(m:ℤ)-500) x)/(2:ℂ)^(115+b))) := by
  apply discarded_eq_residual (trialPrimitive m b g) _ (fun x=>(trial_deriv m b g x).differentiableAt)
  · intro x
    unfold trialPrimitive Table.signal
    rw [Table.wave_periodic _ _ _ x]
  · have eq:deriv (trialPrimitive m b g)=(fun x=>g.dsignal (-(m:ℤ)) x/(2:ℂ)^b) :=
      funext fun x=>(trial_deriv m b g x).deriv
    rw [eq]
    exact (Table.wave_continuous _ _ _).div_const _
  · exact trial_error m b g r hr hi

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.mean_eq_finite_residual
