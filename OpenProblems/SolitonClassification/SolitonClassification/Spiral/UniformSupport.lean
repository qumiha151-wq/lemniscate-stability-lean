import SolitonClassification.Spiral.LocalTrajectories
import SolitonClassification.Spiral.RotatingReturn
import SolitonClassification.PhysicalGlobalExistence

/-! # A continuous global flow for the driven and frozen support equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

abbrev Vector4 := Fin 4 → ℝ
abbrev Input := ℝ × ℝ × Vector4

def driven (a b : ℝ) (Z : Vector4) : Vector4 :=
  ![Z 1,-Z 0^3/2-Z 2,b-Z 0*Z 3,a+Z 0*Z 2]

def system (Z : Input) : Input := (0,0,driven Z.1 Z.2.1 Z.2.2)

theorem regular : ContDiff ℝ 1 system := by
  refine contDiff_const.prodMk (contDiff_const.prodMk (contDiff_pi.mpr ?_))
  intro i
  fin_cases i <;> simp [driven] <;> fun_prop

theorem adjoin {f : ℝ → Vector4} (e : Solves (driven a b) f) :
    Solves system (fun s => (a,b,f s)) :=
  fun t => (hasDerivAt_const t a).prodMk ((hasDerivAt_const t b).prodMk (e t))

def F (u : PeriodicSupportProfile a b L) (s : ℝ) := -a*u.p s-b*u.q s
def G (u : PeriodicSupportProfile a b L) (s : ℝ) := a*u.q s-b*u.p s

theorem bend (u : PeriodicSupportProfile a b L) (s : ℝ) :
    HasDerivAt u.v (F u s-u.k s^3/2) s := by
  apply (u.dv s).congr_deriv
  unfold F
  ring

theorem dF (u : PeriodicSupportProfile a b L) (s : ℝ) :
    HasDerivAt (F u) (u.k s*G u s-b) s := by
  apply (((u.dp s).const_mul (-a)).sub ((u.dq s).const_mul b)).congr_deriv
  unfold G
  ring

theorem dG (u : PeriodicSupportProfile a b L) (s : ℝ) :
    HasDerivAt (G u) (a-u.k s*F u s) s := by
  apply (((u.dq s).const_mul a).sub ((u.dp s).const_mul b)).congr_deriv
  unfold F
  ring

def data (u : PeriodicSupportProfile a b L) (s : ℝ) : Vector4 :=
  ![u.k s,u.v s,-F u s,G u s]

theorem data_ode (u : PeriodicSupportProfile a b L) : Solves (driven a b) (data u) := by
  intro s
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact u.dk s
  · apply (bend u s).congr_deriv
    simp [driven,data];ring
  · apply (dF u s).neg.congr_deriv
    simp [driven,data]
  · apply (dG u s).congr_deriv
    simp [driven,data];ring

theorem recover (u : PeriodicSupportProfile a b L) (s : ℝ) :
    -a*F u s-b*G u s=(a^2+b^2)*u.p s ∧
    a*G u s-b*F u s=(a^2+b^2)*u.q s := by
  unfold F G
  constructor <;> ring

theorem pin_iff (u : PeriodicSupportProfile a b L) (e : a^2+b^2≠0) (s : ℝ) :
    Pin u s ↔ u.k s=0 ∧ F u s=0 ∧ G u s=0 := by
  constructor
  · intro p
    simp [p.inflection,F,G,p.tangent,p.normal]
  rintro ⟨k,f,g⟩
  obtain ⟨m,n⟩ := recover u s
  simp only [f,g,mul_zero,sub_zero] at m n
  exact ⟨k,(mul_eq_zero.mp m.symm).resolve_left e,(mul_eq_zero.mp n.symm).resolve_left e⟩

end

/-! ## A complete flow for all driving rates including the frozen system -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}
variable {z w : Vector4}

theorem arbitrary (a b : ℝ) (z : Vector4) :
    ∃ f : ℝ → Vector4, f 0=z ∧ Solves (driven a b) f := by
  by_cases p : a^2+b^2=0
  · have j : a=0 := by nlinarith [sq_nonneg b]
    have k : b=0 := by nlinarith [sq_nonneg a]
    subst a b
    have y : driven 0 0=GlobalSupport.rhs 0 := by
      funext v i
      fin_cases i <;> simp [driven,GlobalSupport.rhs]
    rw [y]
    exact ⟨GlobalSupport.solution 0 z, GlobalSupport.solution_zero _ _,
      GlobalSupport.solution_derivative _ _⟩
  obtain ⟨u,w⟩ := PhysicalFlow.realizes a b
    ![z 0,z 1,(a*z 2-b*z 3)/(a^2+b^2),(a*z 3+b*z 2)/(a^2+b^2)]
  have c : u.p 0=(a*z 2-b*z 3)/(a^2+b^2) := congrFun w 2
  have d : u.q 0=(a*z 3+b*z 2)/(a^2+b^2) := congrFun w 3
  refine ⟨data u,?_,data_ode u⟩
  funext i
  fin_cases i
  · exact congrFun w 0
  · exact congrFun w 1
  · simp [data,F,c,d]
    field_simp
    ring
  · simp [data,G,c,d]
    field_simp
    ring

def travel (a b : ℝ) (z : Vector4) := (arbitrary a b z).choose

@[simp] theorem travel_zero (a b : ℝ) (z : Vector4) : travel a b z 0=z :=
  (arbitrary a b z).choose_spec.1

theorem travel_d (a b : ℝ) (z : Vector4) : Solves (driven a b) (travel a b z) :=
  (arbitrary a b z).choose_spec.2

theorem unique {f : ℝ → Vector4} (p : Solves (driven a b) f) (e : f 0=z) :
    f = travel a b z := by
  have h := (adjoin p).unique (adjoin (travel_d a b z)) regular
    (by rw [e,travel_zero])
  exact congrArg (fun y : ℝ → Input => fun s => (y s).2.2) h

theorem shift {f : ℝ → Vector4} (p : Solves (driven a b) f) (t s : ℝ) :
    f (t+s) = travel a b (f t) s := by
  have d : Solves (driven a b) (fun r => f (t+r)) := by
    intro r
    apply ((p (t+r)).scomp r ((hasDerivAt_id' r).const_add t)).congr_deriv
    rw [one_smul]
  exact congrFun (unique d (by simp : f (t+0) = f t)) s

theorem travel_c : Continuous (fun p : Input × ℝ => travel p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro m
  let y (p : Input × ℝ) (s : ℝ) := (p.1.1,p.1.2.1,travel p.1.1 p.1.2.1 p.1.2.2 s)
  have d (p : Input × ℝ) : Solves system (y p) := adjoin (travel_d _ _ _)
  have h : Tendsto (fun p => y p 0) (𝓝 m) (𝓝 (y m 0)) := by
    simpa [y] using (continuous_fst.tendsto m)
  exact ((continuous_snd.comp continuous_snd).tendsto _).comp
    ((d m).limit regular (Eventually.of_forall d) h (continuous_snd.tendsto m))

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.regular
#print axioms ClosedSimilarity.Limits.Spiral.dF
#print axioms ClosedSimilarity.Limits.Spiral.dG
#print axioms ClosedSimilarity.Limits.Spiral.data_ode
#print axioms ClosedSimilarity.Limits.Spiral.pin_iff
#print axioms ClosedSimilarity.Limits.Spiral.arbitrary
#print axioms ClosedSimilarity.Limits.Spiral.travel_c
#print axioms ClosedSimilarity.Limits.Spiral.unique
#print axioms ClosedSimilarity.Limits.Spiral.shift
