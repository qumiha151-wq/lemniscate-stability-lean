import Migration.FourierLaunchError
import Migration.InitialMeanSymbol
import Migration.InitialMeanFast

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel.ExactInitial
open MigrationGeometry.RestartDuhamel.ExactInitial.Packed

def lane (s : Bool) (m : JetMode) : ℤ := if s then m.2.2 else m.2.1
def expression (s : Bool) : List JetMode→Expr
  | []=>.scalar 0
  | m::ms=>.add (.shift m.1 (.scalar (lane s m))) (expression s ms)
def stats (w : ℕ) (s : Bool) (v : List JetMode) := summary w (expression s v)

theorem stat_cons (w : ℕ) (s : Bool) (m : JetMode) (v : List JetMode) :
    stats w s (m::v)=(Stats.shift w m.1 (.scalar (lane s m))).add (stats w s v) := rfl

private theorem sassoc (p q r : Stats) : (p.add q).add r=p.add (q.add r) := by
  cases p;cases q;cases r;simp only [Stats.add,max_assoc,Nat.add_assoc,Int.add_assoc]

theorem stat_append (w : ℕ) (s : Bool) (x y : List JetMode) :
    stats w s (x++y)=(stats w s x).add (stats w s y) := by
  induction x with
  | nil=>
    change stats w s y=(Stats.scalar 0).add (stats w s y)
    cases stats w s y;simp [Stats.add,Stats.scalar]
  | cons a x ih=>simp only [List.cons_append,stat_cons,ih,sassoc]

theorem stat_join {w : ℕ} {s : Bool} {x y : List JetMode} {u v : Stats}
    (hx : stats w s x=u) (hy : stats w s y=v) :
    stats w s (x++y)=u.add v := (stat_append w s x y).trans (congrArg₂ Stats.add hx hy)

theorem raw_stat_join {w : ℕ} {s : Bool} {z : ℤ} {x y : List Raw} {u v : Stats}
    (hx : stats w s (project z x)=u) (hy : stats w s (project z y)=v) :
    stats w s (project z (x++y))=u.add v := by
  rw [show project z (x++y)=project z x++project z y from by simp [project,scaled]]
  exact stat_join hx hy

theorem value_parts (ms : List JetMode) (x : ℝ) :
    series ms x=((expression false ms).value x).re+((expression true ms).value x).im := by
  induction ms with
  | nil=>simp [series,expression]
  | cons m ms ih=>
    have cr : (carrier (m.1:ℤ) x).re=Real.cos ((m.1:ℝ)*x) := by
      rw [carrier_trig]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,Int.cast_natCast]
    have ci : (carrier (m.1:ℤ) x).im=Real.sin ((m.1:ℝ)*x) := by
      rw [carrier_trig]
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_one,zero_mul,zero_add,add_zero,Int.cast_natCast]
    simp only [series_cons',modeValue,expression,value_add,value_shift,value_scalar,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,lane,Bool.false_eq_true,
      if_false,if_true,cr,ci,ih]
    simp
    ring

theorem zero_of_stats (w : ℕ) (ms : List JetMode)
    (small : ∀s,(stats w s ms).cap<2^w) (zero : ∀s,(stats w s ms).val=0) (x : ℝ) :
    series ms x=0 := by
  have v (s : Bool) : (expression s ms).value x=0 := by
    have h:=zero_of_summary (expression s ms) w (small s) (zero s)
    simp [Expr.value,h]
  rw [value_parts,v false,v true];simp

def difference (l : List Raw) (r : List JetMode) :=
  original++(project (-(2^56)) l++scaled (-1) r)

theorem value_from_zero (l : List Raw) (r : List JetMode)
    (zero : ∀x,series (difference l r) x=0) (x : ℝ) :
    series r x=(denom:ℝ)*(initialAngle x-spatialField l (2^57) 0 Real.pi 1 x) := by
  have ap (v w : List JetMode) : series (v++w) x=series v x+series w x := by simp [series]
  have h:=zero x
  rw [difference,ap,ap,original_value,project_value,scaled_value] at h
  simp only [spatialField,one_pow,one_mul]
  unfold denom at *
  push_cast at *
  linear_combination -h

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.zero_of_stats
