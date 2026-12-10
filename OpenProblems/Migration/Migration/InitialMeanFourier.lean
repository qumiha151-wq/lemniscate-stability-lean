import Migration.InitialMeanEquation
import Migration.InitialMeanPrimitive

noncomputable section
open Polynomial
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

def carrier (k:ℤ) (x:ℝ) := Complex.exp ((k:ℂ)*((x:ℂ)*Complex.I))

theorem carrier_add (k l:ℤ) (x:ℝ) :
    carrier (k+l) x=carrier k x*carrier l x := by
  simp only [carrier,Int.cast_add,add_mul,Complex.exp_add]

@[simp] theorem carrier_zero (x:ℝ) : carrier 0 x=1 := by simp [carrier]

theorem carrier_nat (n:ℕ) (x:ℝ) : carrier (n:ℤ) x=(carrier 1 x)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Nat.cast_succ,carrier_add,ih,pow_succ]

theorem carrier_unit (k:ℤ) (x:ℝ) : ‖carrier k x‖=1 := by
  simp [carrier,Complex.norm_exp,Complex.mul_re]

theorem carrier_periodic (k:ℤ) : Function.Periodic (carrier k) PhysicalModes.period := by
  intro x
  change Complex.exp ((k:ℂ)*(((x+2*Real.pi:ℝ):ℂ)*Complex.I))=_
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [add_mul,mul_add,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rfl

theorem carrier_deriv (k:ℤ) (x:ℝ) :
    HasDerivAt (carrier k) ((k:ℂ)*Complex.I*carrier k x) x := by
  have f:=(((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).const_mul (k:ℂ)).cexp
  apply f.congr_deriv
  simp [carrier,mul_comm]

def Expr.value (e:Expr) (x:ℝ) : ℂ := aeval (carrier 1 x) e.poly
def pairValue (p:Pair) (x:ℝ) : ℂ := p.1.value x+p.2.value x*Complex.I

@[simp] theorem value_scalar (a:ℤ) (x:ℝ) : (Expr.scalar a).value x=(a:ℂ) := by simp [Expr.value,Expr.poly]
@[simp] theorem value_add (a b:Expr) (x:ℝ) : (Expr.add a b).value x=a.value x+b.value x := by simp [Expr.value,Expr.poly]
@[simp] theorem value_mul (a b:Expr) (x:ℝ) : (Expr.mul a b).value x=a.value x*b.value x := by simp [Expr.value,Expr.poly]
@[simp] theorem value_neg (a:Expr) (x:ℝ) : (Expr.neg a).value x= -a.value x := by simp [Expr.value,Expr.poly]
@[simp] theorem value_shift (n:ℕ) (a:Expr) (x:ℝ) : (Expr.shift n a).value x=a.value x*carrier (n:ℤ) x := by
  simp [Expr.value,Expr.poly,carrier_nat]

@[simp] theorem value_pairAdd (a b:Pair) (x:ℝ) :
    pairValue (pairAdd a b) x=pairValue a x+pairValue b x := by
  simp only [pairValue,pairAdd,value_add];ring
@[simp] theorem value_pairNeg (a:Pair) (x:ℝ) : pairValue (pairNeg a) x= -pairValue a x := by
  simp only [pairValue,pairNeg,value_neg];ring
@[simp] theorem value_pairMul (a b:Pair) (x:ℝ) :
    pairValue (pairMul a b) x=pairValue a x*pairValue b x := by
  simp only [pairValue,pairMul,value_add,value_mul,value_neg]
  linear_combination -(a.2.value x*b.2.value x)*Complex.I_sq
@[simp] theorem value_pairShift (n:ℕ) (a:Pair) (x:ℝ) :
    pairValue (pairShift n a) x=carrier (n:ℤ) x*pairValue a x := by
  simp only [pairValue,pairShift,value_shift];ring
@[simp] theorem value_pairScale (n:ℤ) (a:Pair) (x:ℝ) :
    pairValue (pairScale n a) x=(n:ℂ)*pairValue a x := by
  simp only [pairValue,pairScale,value_mul,value_scalar];ring
@[simp] theorem value_pairScalar (n:ℤ) (x:ℝ) : pairValue (pairScalar n) x=(n:ℂ) := by
  simp [pairValue,pairScalar]

namespace Table
def rows (k:ℤ) : Table→List (ℤ×ℤ×ℤ)
  | entry re im=>[(k,re,im)]
  | join n l r=>l.rows k++r.rows (k+n)

def wave (f:ℤ→ℤ→ℤ→ℂ) (k:ℤ) (t:Table) (x:ℝ) :=
  ((t.rows k).map fun (j,r,i)=>f j r i*carrier j x).sum

theorem wave_entry (f:ℤ→ℤ→ℤ→ℂ) (k r i:ℤ) (x:ℝ) :
    wave f k (.entry r i) x=f k r i*carrier k x := by simp [wave,rows]
theorem wave_join (f:ℤ→ℤ→ℤ→ℂ) (k:ℤ) (s:ℕ) (l r:Table) (x:ℝ) :
    wave f k (.join s l r) x=wave f k l x+wave f (k+s) r x := by simp [wave,rows]

theorem value_project (f:ℤ→ℤ→ℤ→ℤ) (k:ℤ) (t:Table) (x:ℝ) :
    carrier k x*(t.project f k).value x=t.wave (fun j r i=>(f j r i:ℂ)) k x := by
  induction t generalizing k with
  | entry r i=>simp [project,wave_entry,mul_comm]
  | join n l r hl hr=>
    simp only [project,value_add,value_shift,wave_join]
    rw [←hl,←hr,carrier_add]
    ring

def signal (k:ℤ) (t:Table) := t.wave (fun _ r i=>(r:ℂ)+(i:ℂ)*Complex.I) k
def dsignal (k:ℤ) (t:Table) := t.wave (fun j r i=>(-(j:ℂ)*i)+(j*r:ℤ)*Complex.I) k

theorem signal_deriv (k:ℤ) (t:Table) (x:ℝ) : HasDerivAt (signal k t) (dsignal k t x) x := by
  induction t generalizing k with
  | entry r i =>
    have h:= (carrier_deriv k x).const_mul ((r:ℂ)+(i:ℂ)*Complex.I)
    rw [show signal k (.entry r i)=(fun y=>((r:ℂ)+(i:ℂ)*Complex.I)*carrier k y) from
      funext fun y=>wave_entry _ k r i y]
    apply h.congr_deriv
    simp only [dsignal,wave_entry,Int.cast_mul]
    linear_combination (k:ℂ)*i*carrier k x*Complex.I_sq
  | join n l r hl hr =>
    rw [show signal k (.join n l r)=signal k l+signal (k+n) r from funext fun y=>wave_join _ k n l r y]
    exact (hl k).add (hr (k+n)) |>.congr_deriv (wave_join _ k n l r x).symm

end Table
end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
