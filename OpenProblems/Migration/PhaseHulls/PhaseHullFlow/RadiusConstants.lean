import PhaseHullFlow.AngularModulus

/-! # Initial lift and constants for the explicit disk -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def crosses (z : Slice P) := fun x => z.x x*deriv z.y x-z.y x*deriv z.x x

theorem cross_value (z : Slice P) (a : DifferentiableAt ℝ z.x x)
    (b : DifferentiableAt ℝ z.y x) :
    deriv z.x x = -z.y x*crosses z x ∧ deriv z.y x = z.x x*crosses z x ∧
      crosses z x ^ 2=z.angleD x := by
  have i := z.orthogonal x a b
  have j := z.unit x
  unfold crosses Slice.angleD
  refine ⟨?_,?_,?_⟩
  · linear_combination z.x x*i-deriv z.x x*j
  · linear_combination z.y x*i-deriv z.y x*j
  · linear_combination -(z.x x*deriv z.x x+z.y x*deriv z.y x)*i+
      (deriv z.x x^2+deriv z.y x^2)*j

theorem initial_arg (x y : ℝ) (i : x^2+y^2=1) :
    ∃ a,cos a=x ∧ sin a=y := by
  let z : ℂ := ⟨x,y⟩
  have j : ‖z‖=1 := by
    rw [Complex.norm_def]
    change √(x*x+y*y)=1
    rw [←sq,←sq,i,sqrt_one]
  have a : z≠0 := norm_ne_zero_iff.mp (by rw [j];exact one_ne_zero)
  exact ⟨z.arg,by rw [Complex.cos_arg a,j,div_one],by rw [Complex.sin_arg,j,div_one]⟩

def circ (P : ℝ) (f : ℝ → ℝ) := cos (f P)=cos (f 0) ∧ sin (f P)=sin (f 0)

theorem circ_change (i : circ P f) (j : g P-g 0=f P-f 0) : circ P g := by
  have h : g P = f P+(g 0-f 0) := by linarith only [j]
  have r : f 0+(g 0-f 0)=g 0 := by ring
  unfold circ
  rw [h,cos_add,sin_add,i.1,i.2,←cos_add,←sin_add,r]
  exact ⟨rfl,rfl⟩
end Angular

end

/-! ## Identification of the lifted angle without choosing a branch cut -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem fixed_zero (a : AbsolutelyContinuousOnInterval f 0 P)
    (s : ∀ᵐ x,x∈uIoc 0 P → deriv f x=0) (i : t∈Icc 0 P) : f t=f 0 := by
  have l := i.1.trans i.2
  have v : uIcc 0 t ⊆ uIcc 0 P := by
    rw [uIcc_of_le i.1,uIcc_of_le l];exact Icc_subset_Icc le_rfl i.2
  have y : uIoc 0 t ⊆ uIoc 0 P := by
    rw [uIoc_of_le i.1,uIoc_of_le l];exact Ioc_subset_Ioc le_rfl i.2
  apply sub_eq_zero.mp
  rw [←(a.mono v).integral_deriv_eq_sub]
  exact (intervalIntegral.integral_congr_ae (g:=fun _ => (0:ℝ))
    (s.mono fun x h j => h (y j))).trans intervalIntegral.integral_zero

theorem identify (z : Slice P) (a : AbsolutelyContinuousOnInterval f 0 P)
    (i : cos (f 0)=z.x 0) (j : sin (f 0)=z.y 0)
    (v : ∀ᵐ x,x∈uIoc 0 P → HasDerivAt f (crosses z x) x) (r : t∈Icc 0 P) :
    cos (f t)=z.x t ∧ sin (f t)=z.y t := by
  have c := ac_smooth a (contDiff_cos (n:=1))
  have d := ac_smooth a (contDiff_sin (n:=1))
  let B := fun x => cos (f x)*z.x x+sin (f x)*z.y x
  have h : AbsolutelyContinuousOnInterval B 0 P :=
    (c.fun_mul z.ax.1).fun_add (d.fun_mul z.ay.1)
  have y : B t=B 0 := by
    apply fixed_zero h _ r
    filter_upwards [v,z.ax.1.ae_differentiableAt,z.ay.1.ae_differentiableAt] with x k w u b
    have l := w (uIoc_subset_uIcc b)
    have m := u (uIoc_subset_uIcc b)
    obtain ⟨l₁,l₂,_⟩ := cross_value z l m
    rw [(((k b).cos.fun_mul l.hasDerivAt).fun_add ((k b).sin.fun_mul m.hasDerivAt)).deriv,
      l₁,l₂]
    ring
  unfold B at y
  rw [i,j,←sq,←sq,z.unit] at y
  have e : (cos (f t)-z.x t)^2+(sin (f t)-z.y t)^2=0 := by
    linarith only [z.unit t,Real.sin_sq_add_cos_sq (f t),y]
  constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [e,sq_nonneg (sin (f t)-z.y t),sq_nonneg (cos (f t)-z.x t)]
end Angular

end

/-! ## An initial angle with the exact angular energy -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def Matches (z : Slice P) (f : ℝ → ℝ) := ∀ t∈Icc (0:ℝ) P,cos (f t)=z.x t ∧ sin (f t)=z.y t

theorem angle (z : Slice P) :
    ∃ f,AC2 P f ∧ Matches z f ∧ circ P f ∧ slopeCost P f=Radius.turn z := by
  obtain ⟨b,s,t⟩ := initial_arg _ _ (z.unit 0)
  let f := fun x => b+∫ y in 0..x,crosses z y
  have k : IntervalIntegrable (crosses z) volume 0 P :=
    (z.ay.1.intervalIntegrable_deriv.continuousOn_mul z.ax.cont).sub
      (z.ax.1.intervalIntegrable_deriv.continuousOn_mul z.ay.cont)
  have a : (0:ℝ)∈uIcc 0 P := left_mem_uIcc
  have v : AbsolutelyContinuousOnInterval f 0 P := (ac_const _ _ _).fun_add
    (k.absolutelyContinuousOnInterval_intervalIntegral a)
  have h : ∀ᵐ x,x∈uIoc 0 P → HasDerivAt f (crosses z x) x := by
    filter_upwards [k.ae_hasDerivAt_integral] with x i l
    exact (i (uIoc_subset_uIcc l) _ a).const_add _
  have u : ∀ᵐ x,x∈uIoc 0 P → deriv f x^2=z.angleD x := by
    filter_upwards [h,z.ax.1.ae_differentiableAt,z.ay.1.ae_differentiableAt] with x i j w l
    rw [(i l).deriv]
    exact (cross_value z (j (uIoc_subset_uIcc l)) (w (uIoc_subset_uIcc l))).2.2
  have m : Matches z f := fun x i => identify z v (by simpa [f] using s) (by simpa [f] using t) h i
  have d := m P ⟨z.period.le,le_rfl⟩
  have e := m 0 ⟨le_rfl,z.period.le⟩
  refine ⟨f,⟨v,z.angle_fin.congr_ae ?_⟩,m,
    ⟨d.1.trans (z.loopX.trans e.1.symm),d.2.trans (z.loopY.trans e.2.symm)⟩,
    intervalIntegral.integral_congr_ae u⟩
  filter_upwards [ae_restrict_of_ae u,ae_restrict_mem measurableSet_uIoc] with x i j
  exact (i j).symm
end Angular

end

/-! ## Constants in the explicit common radius -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

open Angular

def diffusion (d : ℝ) := 3*mean*d^2
def exponent (M : ℝ) := min 1 (1/(4*diffusion M))
def power (d M : ℝ) := min (2*diffusion d*exponent M) (1/4)
def budget (d M T : ℝ) := √(periodAt M+allowanceTurn d M T)
def initialBound (d M T : ℝ) :=
  gaussNorm (periodAt d) (exponent M) (power d M) (1+T)*budget d M T
def constantJ (d M T : ℝ) := exp (exponent M)*initialBound d M T
def radiusScale (d M T : ℝ) := reach (periodAt d) (constantJ d M T) (power d M)
def commonRadius (d M T : ℝ) := radiusScale d M T/(12*√M)

theorem diffusion_pos (p : 0<d) : 0<diffusion d := by
  have := cycle.mean_pos
  unfold diffusion;positivity

theorem period_pos (p : 0<d) : 0<periodAt d := by
  have := cycle.mean_pos
  unfold periodAt;positivity

theorem rates (p : 0<d) (i : d≤M) :
    Rates (diffusion d) (diffusion M) (exponent M) (power d M) := by
  have a := diffusion_pos p
  have b := diffusion_pos (p.trans_le i)
  have l : 0<exponent M := by unfold exponent;positivity
  refine ⟨a,?_,l,?_,by unfold power;positivity,min_le_left _ _,min_le_right _ _⟩
  · have := cycle.mean_pos
    unfold diffusion;gcongr
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

theorem budget_bounds (p : 0<d) (i : d≤M) (j : 0<T) :
    0<budget d M T ∧ allowanceTurn d M T ≤ budget d M T ^ 2 := by
  have u := period_pos (p.trans_le i)
  have a : 0≤allowanceTurn d M T := by unfold allowanceTurn costAt;positivity
  unfold budget
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,le_add_of_nonneg_left u.le⟩

theorem constantJ_pos (p : 0<d) (i : d≤M) (j : 0<T) :
    0<constantJ d M T := mul_pos (exp_pos _) (mul_pos
      (gaussNorm_pos (period_pos p) (rates p i).pos (by positivity) _) (budget_bounds p i j).1)

theorem scale_bounds (p : 0<d) (i : d≤M) (j : 0<T) :
    0<radiusScale d M T ∧ radiusScale d M T≤1/2 ∧ radiusScale d M T≤periodAt d/8 ∧
    (radiusScale d M T)^(2*power d M)*constantJ d M T≤1 :=
  reach_bounds (period_pos p) (constantJ_pos p i j) (rates p i).power

theorem commonRadius_pos (p : 0<d) (i : d≤M) (j : 0<T) : 0<commonRadius d M T := by
  have := scale_bounds p i j |>.1
  have := p.trans_le i
  unfold commonRadius;positivity
end Radius

end

/-! ## Initial comparison on a good slice and the final scale -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

open Detector

open Disk Oscillation.Rotor
namespace Radius
open scoped Pointwise
variable {z₀ z₁ z₂ : ℂ} {R₁ : Set ℂ}

open Angular

theorem begin_angle (p : 0<d) (i : d≤M) (j : 0<T) (l : periodAt d≤P) (e : s≤T)
    (k : turn z≤allowanceTurn d M T) :
    ∃ f,Matches z f ∧ circ P f ∧ ∀ b>0,∀ ε,
      Envelope P (exponent M) (power d M) b s (initialBound d M T) (Angular.variation P f) ε s f := by
  obtain ⟨f,v,a,u,h⟩ := angle z
  obtain ⟨m,n⟩ := budget_bounds p i j
  exact ⟨f,a,u,fun b r ε => envelope_zero (rates p i) (period_pos p) l r e v m
    (h.trans_le (k.trans n)) ε⟩

def extra (d M T : ℝ) := exp (exponent M)*radiusScale d M T^(2*power d M)*T

theorem final_scale (p : 0<d) (i : d≤M) (j : 0<T)
    (l : 0<P) (e : s≤T) (y : 0≤t) (r : 0<ε) (u : b≤radiusScale d M T ^ 2)
    (a : Envelope P (exponent M) (power d M) b s (initialBound d M T) K ε t f) :
    Osc P (radiusScale d M T) (1+ε*extra d M T) f := by
  obtain ⟨m,n,_,w⟩ := scale_bounds p i j
  have v := a.osc l (rates p i).pos m (n.trans (by norm_num)) u y e r
  intro x a₁ z a₂ d₁
  refine (v x a₁ z a₂ d₁).trans ?_
  unfold extra
  unfold constantJ at w
  linarith only [w]
end Radius

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.cross_value
#print axioms MigrationGeometry.PhaseHulls.Angular.circ_change
#print axioms MigrationGeometry.PhaseHulls.Angular.identify
#print axioms MigrationGeometry.PhaseHulls.Angular.angle
#print axioms MigrationGeometry.PhaseHulls.Radius.rates
#print axioms MigrationGeometry.PhaseHulls.Radius.scale_bounds
#print axioms MigrationGeometry.PhaseHulls.Radius.commonRadius_pos
#print axioms MigrationGeometry.PhaseHulls.Radius.begin_angle
#print axioms MigrationGeometry.PhaseHulls.Radius.final_scale
