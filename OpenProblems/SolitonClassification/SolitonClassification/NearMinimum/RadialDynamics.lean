import SolitonClassification.NearMinimum.AngularKernel

/-! # The common time and exact equations in each orientation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage

variable {p : Profile} {a b c d e x y s t u v R L H A K σ τ q : ℝ}

def base (t : ℝ) := 1+4*t/3
def scale (t : ℝ) := (base t)^((1:ℝ)/4)
def length (t : ℝ) := scale t^3-1
def time (s : ℝ) := (3/4)*((1+s)^((4:ℝ)/3)-1)
def ν (t : ℝ) := (base t)⁻¹
def axial (t : ℝ) := 1-(scale t^3)⁻¹

@[simp] theorem scale_zero : scale 0=1 := by simp [scale,base]
@[simp] theorem length_zero : length 0=0 := by simp [length]
@[simp] theorem time_zero : time 0=0 := by simp [time]
@[simp] theorem axial_zero : axial 0=0 := by simp [axial]

theorem base_one (i : 0≤t) : 1≤base t := by unfold base;linarith
theorem base_pos (i : 0≤t) : 0<base t := zero_lt_one.trans_le (base_one i)
theorem scale_one (i : 0≤t) : 1≤scale t := Real.one_le_rpow (base_one i) (by norm_num)
theorem scale_pos (i : 0≤t) : 0<scale t := zero_lt_one.trans_le (scale_one i)
theorem four (i : 0≤t) : scale t^4=base t := by
  rw [scale,←Real.rpow_mul_natCast (base_pos i).le]
  norm_num

theorem length_nn (i : 0≤t) : 0≤length t :=
  sub_nonneg.mpr (one_le_pow₀ (scale_one i))

theorem time_nn (i : 0≤s) : 0≤time s := by
  have v : 1≤(1+s)^((4:ℝ)/3) := Real.one_le_rpow (by linarith) (by norm_num)
  unfold time;linarith

theorem base_time (s : ℝ) : base (time s)=(1+s)^((4:ℝ)/3) := by unfold base time;ring

theorem scale_time (h : 0≤s) : scale (time s)=(1+s)^((1:ℝ)/3) := by
  rw [scale,base_time,←Real.rpow_mul (by linarith : 0≤1+s)]
  norm_num

theorem length_time (h : 0≤s) : length (time s)=s := by
  rw [length,scale_time h,←Real.rpow_mul_natCast (by linarith : 0≤1+s)]
  norm_num

theorem scale_length (h : 0≤t) : (1+length t)^((1:ℝ)/3)=scale t := by
  rw [length,add_sub_cancel,←Real.rpow_natCast_mul (scale_pos h).le]
  norm_num

theorem time_length (h : 0≤t) : time (length t)=t := by
  rw [time,length,add_sub_cancel,←Real.rpow_natCast_mul (scale_pos h).le,
    show (↑(3:ℕ):ℝ)*(4/3)=↑(4:ℕ) by norm_num,Real.rpow_natCast,four h,base]
  ring

theorem length_le (i : 0≤s) (h : s≤t) : length s≤length t := by
  have b : base s≤base t := by unfold base;linarith only [h]
  exact sub_le_sub (pow_le_pow_left₀ (scale_pos i).le
    (Real.rpow_le_rpow (base_pos i).le b (by norm_num : (0:ℝ)≤1/4)) 3) le_rfl

end Passage

end

/-! ## Exact clock rates, decay and the unforced axial solution -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {a b c d e x y s t u v R L H A K σ τ q : ℝ}

theorem dbase (t : ℝ) : HasDerivAt base (4/3) t := by
  apply ((((hasDerivAt_id' t).const_mul 4).div_const 3).const_add 1).congr_deriv
  ring

theorem ds (h : 0≤t) : HasDerivAt scale (ν t*scale t/3) t := by
  apply ((dbase t).rpow_const (p:=(1:ℝ)/4) (Or.inl (base_pos h).ne')).congr_deriv
  rw [Real.rpow_sub (base_pos h),Real.rpow_one,ν,scale]
  ring

theorem dlength (h : 0≤t) : HasDerivAt length (scale t)⁻¹ t := by
  apply (((ds h).pow 3).sub_const 1).congr_deriv
  rw [ν,←four h]
  have a := scale_pos h
  field_simp
  ring

theorem dν (h : 0≤t) : HasDerivAt ν (-(4/3)*ν t^2) t := by
  apply ((dbase t).inv (base_pos h).ne').congr_deriv
  rw [ν,inv_pow];ring

theorem daxial (h : 0≤t) : HasDerivAt axial (ν t*(1-axial t)) t := by
  have a := scale_pos h
  apply ((((ds h).pow 3).inv (by simpa using (pow_pos a 3).ne')).const_sub 1).congr_deriv
  simp only [Pi.pow_apply,axial]
  field_simp
  ring

theorem positive (h : 0≤t) : 0<ν t := inv_pos.mpr (base_pos h)
theorem at_most (h : 0≤t) : ν t≤1 := inv_le_one_of_one_le₀ (base_one h)
theorem axial_nn (h : 0≤t) : 0≤axial t :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (scale_one h)))
theorem axial_lt (h : 0≤t) : axial t<1 :=
  sub_lt_self _ (inv_pos.mpr (pow_pos (scale_pos h) _))

theorem base_top : Tendsto base atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
  change t≤base t
  unfold base;linarith

theorem scale_top : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp base_top

theorem time_top : Tendsto time atTop atTop := by
  have k := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/3)).comp
    (tendsto_atTop_add_const_left atTop 1 (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  unfold time; simp only [sub_eq_add_neg]
  exact (tendsto_atTop_add_const_right _ (-1) k).const_mul_atTop (by norm_num : (0:ℝ)<3/4)

theorem axial_end : Tendsto axial atTop (𝓝 1) := by
  have k := ((tendsto_pow_atTop (by decide : 3≠0)).comp scale_top).inv_tendsto_atTop
  have i := k.const_sub 1
  rw [sub_zero] at i
  exact i

end Passage

end

/-! ## The radial equations with the original sign of the normal load -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {a b c d e x y s t u v R L H A K σ τ q : ℝ}

variable {z : ℝ → Vector4}

structure Leg where
  k : ℝ → ℝ
  v : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ

namespace Leg
variable (f : Leg)

def total (t : ℝ) := f.k t+f.v t+f.F t
def size (t : ℝ) := f.k t^2+f.v t^2+f.F t^2
def jet (t : ℝ) : Vector4 := ![f.k t,f.v t,-f.F t,f.G t]

theorem size_nn (t : ℝ) : 0≤f.size t := by unfold size;positivity
theorem total_eq (t : ℝ) : f.total t=Radial.coord (f.jet t) := by
  simp [total,jet,Radial.coord]

end Leg

structure Flow (f : Leg) (a b : ℝ) : Prop where
  dk : ∀ t≥0, HasDerivAt f.k (f.v t-ν t*f.k t/3) t
  dv : ∀ t≥0, HasDerivAt f.v (f.F t-f.k t^3/2-2*ν t*f.v t/3) t
  dF : ∀ t≥0, HasDerivAt f.F (f.G t*f.k t-ν t*f.F t-b*ν t) t
  dG : ∀ t≥0, HasDerivAt f.G (ν t*(a-f.G t)-f.k t*f.F t) t

def normalize (z : ℝ → Vector4) : Leg where
  k t := z (length t) 0/scale t
  v t := z (length t) 1/scale t^2
  F t := -z (length t) 2/scale t^3
  G t := z (length t) 3/scale t^3

theorem normalize_jet (z : ℝ → Vector4) (t : ℝ) :
    (normalize z).jet t=rescale (scale t)⁻¹ (z (length t)) := by
  funext i
  fin_cases i <;> simp [Leg.jet,normalize,rescale,inv_pow,div_eq_mul_inv,mul_comm]

theorem radial_system (h : Solves (driven a b) z) : Flow (normalize z) a b := by
  have j (t : ℝ) (g : 0≤t) (i : Fin 4) :=
    (hasDerivAt_pi.mp (h (length t)) i).comp t (dlength g)
  constructor <;> intro t u <;> have m := scale_pos u
  · apply ((j t u 0).div (ds u) m.ne').congr_deriv
    simp [normalize,driven,ν,←four u]
    field_simp
  · apply ((j t u 1).div ((ds u).pow 2) (by simpa using (pow_pos m 2).ne')).congr_deriv
    simp [normalize,driven,ν,←four u]
    field_simp
    ring
  · apply ((j t u 2).neg.div ((ds u).pow 3) (by simpa using (pow_pos m 3).ne')).congr_deriv
    simp [normalize,driven,ν,←four u]
    field_simp
    ring
  apply ((j t u 3).div ((ds u).pow 3) (by simpa using (pow_pos m 3).ne')).congr_deriv
  simp [normalize,driven,ν,←four u]
  field_simp
  ring

end Passage

end

/-! ## Transform each actual outward arclength jet into a radial leg -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {a b c d e x y s t u v R L H A K σ τ q : ℝ}

variable {z : ℝ → Vector4}

def outward (p : Profile) (x e : ℝ) : ℝ → Vector4 :=
  rescaled e (fun s => jet p (x+s))

theorem outgoing (p : Profile) (x : ℝ) (i : e^2=1) :
    Solves (driven p.a p.b) (outward p x e) := by
  have k : Solves (driven p.a p.b) (fun s => jet p (x+s)) := by
    intro t
    apply ((jet_solves p (x+t )).scomp t ((hasDerivAt_id' t).const_add x)).congr_deriv
    simp
  have m := rescale_ode k e
  rw [show e^4=1 by rw [show 4=2*2 by rfl,pow_mul,i,one_pow],one_mul,one_mul] at m
  exact m

def leg (p : Profile) (x e : ℝ) := normalize (outward p x e)

theorem leg_flow (p : Profile) (x : ℝ) (i : e^2=1) : Flow (leg p x e) p.a p.b :=
  radial_system (outgoing p x i)

theorem at_length (p : Profile) (x e : ℝ) (h : 0≤t) :
    (leg p x e).jet t=Radial.scaled p x e (length t) := by
  rw [leg,normalize_jet,outward,rescaled,Radial.twice,Radial.scaled,
    Radial.shrink,scale_length h,mul_comm]
  rfl

theorem at_time (p : Profile) (x e : ℝ) (h : 0≤s) :
    (leg p x e).jet (time s)=Radial.scaled p x e s := by
  rw [at_length p x e (time_nn h),length_time h]

theorem origin (p : Profile) (x : ℝ) (i : e^2=1) :
    (leg p x e).k 0=e*p.c.k x ∧ (leg p x e).v 0=p.c.v x ∧
    (leg p x e).F 0=e*p.orbit.F x ∧ (leg p x e).G 0=e*p.orbit.G x := by
  simp [leg,normalize,outward,rescaled,rescale,jet_eq,i,pow_succ e 2]

theorem axial_eq (h : 0≤t) : Radial.reference (length t)=line (axial t) := by
  have a := scale_pos h
  rw [Radial.reference,length,add_sub_cancel,axial]
  congr 1
  field_simp

end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.time_length
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.length_time
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.dlength
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.daxial
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.time_top
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.radial_system
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.leg_flow
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.at_time
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.origin
