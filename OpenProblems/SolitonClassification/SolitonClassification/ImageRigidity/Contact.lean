import SolitonClassification.ImageRigidity.Limit

/-! # Recovering the support orbit from a quartic constraint -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.HillReturn
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.ImageRigidity

namespace Jet

def Y (z : Jet) := x z^2-y z^2
def U (z : Jet) := x z*A z-y z*B z
def W (z : Jet) := -x z*B z-y z*A z
def V (z : Jet) := A z^2-B z^2

def H (z : Jet) := R z^2-2*Y z
def J (z : Jet) := R z*Q z-U z
def D (z : Jet) := 2*Q z^2+R z*(1+k z*P z)-V z-k z*W z

@[fun_prop] theorem hc : Continuous H := by unfold H Y;fun_prop
@[fun_prop] theorem jc : Continuous J := by unfold J U;fun_prop
@[fun_prop] theorem dc : Continuous D := by unfold D V W;fun_prop

theorem H_zero : ZeroOn H := by
  apply family.limit_zero hc
  rintro δ γ ⟨c,b,_,_,_,m,rfl⟩
  exact m

theorem J_zero : ZeroOn J := by
  apply descend (f:=fun z => H z/4) (fun z h => by simp [H_zero z h])
    (by fun_prop) jc
  intro c b h s
  apply ((((dradius h s).pow 2).sub
    ((((h.dx s).pow 2).sub ((h.dy s).pow 2)).const_mul 2)).div_const 4).congr_deriv
  simp only [J,R,Q,U,x,y,A,B,sample,radius,Curve.tangential]
  ring

theorem D_zero : ZeroOn D := by
  apply descend J_zero jc dc
  intro c b h s
  apply (((dradius h s).mul (h.dT s)).sub
    (((h.dx s).mul (h.dA s)).sub ((h.dy s).mul (h.dB s)))).congr_deriv
  simp only [D,R,P,Q,V,W,x,y,A,B,k,sample,radius,Curve.tangential,Curve.normal]
  ring

end Jet

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

namespace Jet
variable {z : Jet}

theorem frame (a : Exact z) : P z^2+Q z^2=R z := by
  unfold P Q R
  linear_combination (x z^2+y z^2)*exact_unit a

theorem dual (a : Exact z) : U z^2+W z^2=R z := by
  unfold U W R
  linear_combination (x z^2+y z^2)*exact_unit a

theorem mixed (a : Exact z) : Q z*U z+P z*W z=Y z := by
  unfold U W Y Q P
  linear_combination (x z^2-y z^2)*exact_unit a

theorem tangent (a : Exact z) : R z*V z=2*Q z*U z-Y z := by
  unfold V R U Y Q
  linear_combination -(x z^2-y z^2)*exact_unit a

theorem pole (a : Exact z) (q : R z = 0) : P z = 0 ∧ Q z = 0 := by
  have w := frame a
  constructor <;> nlinarith [sq_nonneg (P z),sq_nonneg (Q z)]

theorem gradient (a : Exact z) :
    P z*(R z*P z-W z)=R z^2/2 ∧ (R z*P z-W z)^2=R z := by
  have h := H_zero z a
  have j := J_zero z a
  unfold H at h
  unfold J at j
  constructor
  · linear_combination R z*frame a - mixed a - Q z*j + h/2
  · linear_combination (R z)^2*frame a + dual a - 2*R z*mixed a + R z*h - (R z*Q z-U z)*j

theorem normal_sq (a : Exact z) : P z^2 = R z^3/4 := by
  by_cases u : R z = 0
  · rw [(pole a u).1,u];norm_num
  obtain ⟨j,q⟩ := gradient a
  apply mul_right_cancel₀ u
  linear_combination (P z*(R z*P z-W z)+R z^2/2)*j - P z^2*q

/-- The curvature equation of the algebraic locus, valid through both tips. -/
def defect (z : Jet) := k z*R z+3*P z

theorem curvature : ZeroOn defect := by
  intro z a
  by_cases u : R z = 0
  · simp [defect,u,(pole a u).1]
  have v : V z = 2*Q z^2-R z/2 := by
    apply mul_left_cancel₀ u
    have h := H_zero z a
    have j := J_zero z a
    unfold H at h
    unfold J at j
    linear_combination tangent a - 2*Q z*j + h/2
  have d := D_zero z a
  unfold D at d
  unfold defect
  apply mul_left_cancel₀ u
  linear_combination 2*P z*d + 2*P z*v - 2*k z*(gradient a).1

end Jet

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

namespace Jet

def slope (z : Jet) := v z*R z-k z*Q z
def second (z : Jet) := accel z*R z+v z*Q z-k z*(1+k z*P z)

@[fun_prop] theorem defect_cont : Continuous defect := by unfold defect;fun_prop
@[fun_prop] theorem slope_cont : Continuous slope := by unfold slope;fun_prop
@[fun_prop] theorem second_cont : Continuous second := by unfold second;fun_prop

theorem first : ZeroOn slope := by
  apply descend curvature defect_cont slope_cont
  intro c b h s
  apply ((((h.dk s).mul (dradius h s))).add ((h.dN s).const_mul 3)).congr_deriv
  simp only [slope,k,v,R,Q,x,y,A,B,sample,radius,Curve.tangential]
  ring

theorem next : ZeroOn second := by
  apply descend first slope_cont second_cont
  intro c b h s
  apply (((h.equation s).mul (dradius h s)).sub ((h.dk s).mul (h.dT s))).congr_deriv
  simp only [second,accel,k,v,R,P,Q,pitch,x,y,A,B,sample,radius,Curve.tangential,Curve.normal]
  ring

theorem zero_at_crossing {z} (a : Exact z) (p : R z = 0) : k z = 0 := by
  have j := next z a
  rw [second,p,(pole a p).1,(pole a p).2] at j
  linarith

def square (z : Jet) := 4*k z^2 - 9*R z
theorem square_zero : ZeroOn square := by
  intro z a
  unfold square
  by_cases r : R z = 0
  · rw [zero_at_crossing a r,r];norm_num
  have e := curvature z a
  unfold defect at e
  apply mul_right_cancel₀ (pow_ne_zero 2 r)
  linear_combination 4*(k z*R z-3*P z)*e + 36*normal_sq a

end Jet

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

namespace Jet
def cross (z : Jet) := 4*k z*v z - 9*Q z
def finalTest (z : Jet) := 4*v z^2+4*k z*accel z - 9*(1+k z*P z)

@[fun_prop] theorem square_cont : Continuous square := by unfold square;fun_prop
@[fun_prop] theorem cross_cont : Continuous cross := by unfold cross;fun_prop
@[fun_prop] theorem finalTest_cont : Continuous finalTest := by unfold finalTest;fun_prop

theorem cross_zero : ZeroOn cross := by
  apply descend (f:=fun z => square z/2) (fun z h => by simp [square_zero z h]) (by fun_prop) cross_cont
  intro c b h s
  apply (((((h.dk s).pow 2).const_mul 4).sub ((dradius h s).const_mul 9)).div_const 2).congr_deriv
  simp only [cross,k,v,Q,x,y,A,B,sample,Curve.tangential]
  ring

theorem final_zero : ZeroOn finalTest := by
  apply descend cross_zero cross_cont finalTest_cont
  intro c b h s
  apply (((((h.dk s).const_mul 4).mul (h.equation s))).sub
    ((h.dT s).const_mul 9)).congr_deriv
  simp only [finalTest,accel,k,v,P,Q,pitch,x,y,A,B,sample,Curve.tangential,Curve.normal]
  ring

theorem energy {z} (a : Exact z) : 36*v z^2+4*k z^4=81 := by
  by_cases r : R z = 0
  · have j := final_zero z a
    rw [finalTest,zero_at_crossing a r] at j
    rw [zero_at_crossing a r]
    linarith
  have q := square_zero z a
  have t := cross_zero z a
  unfold square at q
  unfold cross at t
  apply mul_right_cancel₀ r
  linear_combination (R z/4*(4*k z^2+9*R z)-4*v z^2)*q+
    (4*k z*v z+9*Q z)*t-81*normal_sq a+81*frame a

end Jet

end ClosedSimilarity.ImageRigidity

namespace ClosedSimilarity.ImageRigidity

namespace Jet
open Curve Physical

def read (z : Jet) : Point := (root/3*k z,root/3*v z,root/2*P z,Q z/2)
@[fun_prop] theorem read_cont : Continuous read := by unfold read;fun_prop

theorem algebra {z} (a : Exact z) : 27*P z+4*k z^3=0 := by
  have f := curvature z a
  have q := square_zero z a
  unfold defect at f
  unfold square at q
  linear_combination 9*f + k z*q

theorem on_orbit {z} (a : Exact z) : size (read z) = 0 := by
  apply (exact_iff _).mpr
  have t := cross_zero z a
  unfold cross at t
  simp only [e,d,h,read]
  refine ⟨?_,?_,?_⟩
  · linear_combination root/54*algebra a + root*k z^3/27*root_sq
  · linear_combination -t/18 - k z*v z/9*root_sq
  · linear_combination energy a/162 +
      (v z^2/9+(root^2+2)*k z^4/162)*root_sq

end Jet

/-- Recover the entire support trajectory from one-sided image confinement,
with no input bounds on angular velocity, curvature, length or degree. -/
theorem recover_support {η : ℝ} (u : 0 < η) :
    ∃ δ > 0, ∀ ⦃c : Curve⦄ ⦃b⦄, c.Profile b → c.closes → confined c δ →
      Physical.inside η c.support := by
  have a : Continuous (fun z => Physical.size (Jet.read z)) := by fun_prop
  obtain ⟨d,p,w⟩ := Jet.family.transfer (U:={z | Physical.size (Jet.read z)<η})
    (fun z h => (isOpen_lt a continuous_const).mem_nhds
      (show Physical.size (Jet.read z)<η by rw [Jet.on_orbit h];exact u))
  refine ⟨min Jet.tol d,lt_min (by unfold Jet.tol; norm_num) p,?_⟩
  intro c b h l m s
  have k : sample c b ∈ Jet.family.paths d :=
    ⟨c,b,h,l,fun x => (m x).trans (min_le_left _ _),
      fun x => (m x).trans (min_le_right _ _),rfl⟩
  exact w k s

end ClosedSimilarity.ImageRigidity

#print axioms ClosedSimilarity.ImageRigidity.Jet.D_zero
#print axioms ClosedSimilarity.ImageRigidity.Jet.normal_sq
#print axioms ClosedSimilarity.ImageRigidity.Jet.curvature
#print axioms ClosedSimilarity.ImageRigidity.Jet.zero_at_crossing
#print axioms ClosedSimilarity.ImageRigidity.Jet.square_zero
#print axioms ClosedSimilarity.ImageRigidity.Jet.energy
#print axioms ClosedSimilarity.ImageRigidity.Jet.on_orbit
#print axioms ClosedSimilarity.ImageRigidity.recover_support
