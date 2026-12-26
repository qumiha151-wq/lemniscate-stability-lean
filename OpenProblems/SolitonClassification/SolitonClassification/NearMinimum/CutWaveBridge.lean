import SolitonClassification.NearMinimum.MatchingRigidity

/-! # Launch from the radial cut, the exact half phase and cancellation of the input variation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Passage Passage.Compare
variable {d R : ℕ → ℝ} {w z w' z' : Family}
variable {σ τ q B U V K L L' θ θ' r s : ℝ} {N : ℕ → ℕ}
variable {F G F' G' : ℕ → Arc}

/-- The upper endpoint is the cube root of √2 times the exact
half-phase determined by the zero count. -/
def height := (√2*Radial.massStar)^((3:ℝ)⁻¹)
def rate (s : ℝ) := (s^((2:ℝ)/3))⁻¹
def edge (s : ℝ) := height*s^((2:ℝ)/3)
def fraction (r s : ℝ) := (1+r)/s
def power (r s : ℝ) := ((scale (time r)^2/s^((2:ℝ)/3))⁻¹)^2
def speed (s b : ℝ) := b*s^((2:ℝ)/3)

theorem height_pos : 0<height :=
  Real.rpow_pos_of_pos (mul_pos (by positivity) Radial.mass_pos) _

theorem height_cube : height^3=√2*Radial.massStar := by
  have h := Real.rpow_inv_natCast_pow
    (mul_pos (by positivity : (0:ℝ)<√2) Radial.mass_pos).le (by decide : 3≠0)
  simpa [height] using h

theorem edge_cube (i : 0≤s) : edge s^3=√2*Radial.massStar*s^2 := by
  rw [edge,mul_pow,height_cube,←Real.rpow_mul_natCast i]
  norm_num

theorem raw_edge (N : ℕ) : raw (edge (Radial.star N))=Wave.target N/2+crest := by
  have p := Radial.mass_pos
  have i : 0≤Wave.target N := by have := cycle_pos;unfold Wave.target;positivity
  rw [raw,edge_cube (Radial.star_nonneg _),Radial.star,Real.sq_sqrt (by positivity)]
  field_simp

theorem rate_pos (i : 0<s) : 0<rate s := by unfold rate;positivity

theorem rate_edge (i : 0<s) : rate s*edge s=height := by
  unfold rate edge
  field_simp

theorem rate_speed (i : 0<s) (b : ℝ) : rate s*speed s b=b := by
  unfold rate speed
  field_simp

theorem rate_power (i : 0<s) (r : ℝ) :
    power r s*rate s^2=(scale (time r))⁻¹^4 := by
  have h := (Real.rpow_pos_of_pos i ((2:ℝ)/3)).ne'
  rw [power,rate,inv_div,div_eq_mul_inv,←mul_pow,mul_right_comm,mul_inv_cancel₀ h,one_mul,inv_pow]
  ring

theorem rate_small (h : Tendsto R atTop atTop) :
    Tendsto (fun n => rate (R n)) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp h).inv_tendsto_atTop

theorem edge_long (h : Tendsto R atTop atTop) :
    Tendsto (fun n => edge (R n)) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp h).const_mul_atTop height_pos

end Cubic

end

/-! ## The driven wave from an actual cut and its tangent primitive -/

section
open Spiral PhaseOrder
namespace Cubic

open Passage Passage.Compare
variable {d R : ℕ → ℝ} {w z w' z' : Family}
variable {σ τ q B U V K L L' θ θ' r s : ℝ} {N : ℕ → ℕ}
variable {F G F' G' : ℕ → Arc}

/-- Values at a cut. The wave uses its own normalized arclength x, with
the cut at x=0. -/
structure Launch where
  k : ℝ
  P : ℝ
  B : ℝ
  a : ℝ
  z : Vector4

namespace Launch
variable (l : Launch)

def b := l.k*l.B
def drive := l.a*l.P*l.k^2
def torque := l.P*l.B*l.k^3
def curve := travel l.drive l.torque l.z
def integral (x : ℝ) := ∫ y in (0:ℝ)..x, l.curve y 0

theorem driven_law : Solves (driven l.drive l.torque) l.curve := travel_d _ _ _
theorem start : l.curve 0=l.z := travel_zero ..
theorem integral_zero : l.integral 0=0 := intervalIntegral.integral_same
theorem integral_d (x : ℝ) : HasDerivAt l.integral (l.curve x 0) x := by
  have c : Continuous (fun y => l.curve y 0) := (continuous_apply _).comp l.driven_law.cont
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

/-- Reference the oscillatory primitive to the common endpoint, so the
corrected angle is the actual tangent turn at that point. -/
def primitive (σ b t : ℝ) := ∫ s in b..t, 3*s^2*shape σ s

theorem primitive_d (σ b t : ℝ) :
    HasDerivAt (primitive σ b) (3*t^2*shape σ t) t := by
  have u : Continuous (shape σ) := continuous_iff_continuousAt.mpr fun s =>
    (shape_d σ s).continuousAt
  have c : Continuous (fun s => 3*s^2*shape σ s) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

def view (σ b : ℝ) (X : ℝ → ℝ) : Arc where
  P := l.P
  B := l.B
  a := l.a
  A t := Frame.root (l.curve (X t))/t
  W t := -Frame.along (l.curve (X t))
  Y t := Frame.across (l.curve (X t))
  J t := Frame.Jc l.drive (l.curve (X t))
  L t := l.integral (X t)-primitive σ b t

theorem view_end (σ b : ℝ) (X : ℝ → ℝ) :
    (l.view σ b X).L b=l.integral (X b) := by simp [view,primitive]

end Launch

def launch (R : ℕ → ℝ) (w : Family) (n : ℕ) : Launch :=
  ⟨rate (R n),power (w.R n) (R n),speed (R n) (w.b n),w.a n,w.terminal n⟩

def observed (R : ℕ → ℝ) (w : Family) (σ : ℝ) (X : ℕ → ℝ → ℝ) (n : ℕ) :=
  (launch R w n).view σ (edge (R n)) (X n)
def ratio (R : ℕ → ℝ) (w : Family) (n : ℕ) := fraction (w.R n) (R n)

end Cubic

end

/-! ## The radial contrast is ruled out by half-wave bounds and fixed-phase data -/

section
open Spiral PhaseOrder
namespace Cubic

open Passage Passage.Compare
variable {d R : ℕ → ℝ} {w z w' z' : Family}
variable {σ τ q B U V K L L' θ θ' r s : ℝ} {N : ℕ → ℕ}
variable {F G F' G' : ℕ → Arc}

variable {X Y X' Y' : ℕ → ℝ → ℝ}

theorem launch_power (p : Radii d w.R z.R R U) :
    Vary d (fun n => (launch R w n).P) (fun n => (launch R z n).P) 1 (-(4*U/3)) := by
  have a := p.spin_ratio.inv one_ne_zero
  have v := a.mul a
  rw [inv_one,one_mul,one_pow,inv_one,mul_neg_one,mul_one,one_mul,
    show -(2*U/3)+ -(2*U/3)= -(4*U/3) by ring] at v
  exact v.congr (Eventually.of_forall fun _ => (sq _).symm)
    (Eventually.of_forall fun _ => (sq _).symm)

structure Whole (R : ℕ → ℝ) (w : Family) (σ : ℝ) (X : ℕ → ℝ → ℝ) : Prop where
  band : Banded (rate ∘ R) (edge ∘ R) σ (observed R w σ X)
  end_W : Tendsto (fun n => (observed R w σ X n).W (edge (R n))) atTop (𝓝 0)

theorem trial (p : Aligned d R w z σ q B U K)
    (f : Whole R w σ X) (g : Whole R z σ Y)
    (h : Entry d (observed R w σ X) (observed R z σ Y)) :
    Trial height σ (rate ∘ R) (edge ∘ R) d (observed R w σ X) (observed R z σ Y) B U K := by
  have a := p.radii.far
  exact ⟨height_pos,p.left.sign,rate_small a,edge_long a,
    (a.eventually (eventually_gt_atTop 0)).mono fun _ i => ⟨rate_pos i,rate_edge i⟩,
    f.band,g.band,h,launch_power p.radii,p.speeds.scaled,p.speeds.speed,f.end_W⟩

structure ClosedPair (R : ℕ → ℝ) (w w' : Family) (σ τ : ℝ)
    (X X' : ℕ → ℝ → ℝ) : Prop where
  plus : Whole R w σ X
  minus : Whole R w' τ X'
  matched : Matches (edge ∘ R) (ratio R w) (ratio R w') w.angle w'.angle
    (observed R w σ X) (observed R w' τ X')

/-- At the actual cut scales, a nontrivial radial response contradicts
the individual wave bounds, matching and fixed-phase start limits. -/
theorem exclude (p : Contrast d R w z w' z' σ τ q B U V K θ θ' L L')
    (f : ClosedPair R w w' σ τ X X') (g : ClosedPair R z z' σ τ Y Y')
    (h : Entry d (observed R w σ X) (observed R z σ Y))
    (j : Entry d (observed R w' τ X') (observed R z' τ Y')) : False :=
  p.different (rigidity (trial p.plus f.plus g.plus h) (trial p.minus f.minus g.minus j)
    p.plus.radii.shifted p.minus.radii.shifted p.turning p.returning f.matched g.matched)

end Cubic

end

/-! ## The two inner driving coefficients have zero normalized variation -/

section
open Spiral PhaseOrder
namespace Cubic

open Passage Passage.Compare
variable {d R : ℕ → ℝ} {w z w' z' : Family}
variable {σ τ q B U V K L L' θ θ' r s : ℝ} {N : ℕ → ℕ}
variable {F G F' G' : ℕ → Arc}

variable {X Y X' Y' : ℕ → ℝ → ℝ}

def Launch.input (l : Launch) : Input := (l.drive,l.torque,l.z)
def Launch.path (l : Launch) (x : ℝ) : Input := (l.drive,l.torque,l.curve x)

theorem Launch.path_d (l : Launch) : Solves system l.path := adjoin l.driven_law
theorem Launch.path_start (l : Launch) : l.path 0=l.input := by rw [path,start,input]

theorem drive_size {n : ℕ} (i : 0<R n) (w : Family) :
    (launch R w n).drive=w.a n*(scale (w.duration n))⁻¹^4 := by
  exact (mul_assoc _ _ _).trans (congrArg (w.a n*·) (rate_power i _))

theorem torque_size {n : ℕ} (i : 0<R n) (w : Family) :
    (launch R w n).torque=w.b n*(scale (w.duration n))⁻¹^4 := by
  change power _ _*speed _ _*rate _^3=_
  rw [Family.duration,←rate_power i,pow_succ]
  have h := rate_speed i (w.b n)
  linear_combination power (w.R n) (R n)*rate (R n)^2*h

theorem input_variation {v : Vector4} (p : Aligned d R w z σ q B U K)
    (i : Inlet q (Excess.flip σ v)) :
    Vary d (fun n => (launch R w n).input) (fun n => (launch R z n).input) (0,0,v) 0 := by
  have a := launch_power p.radii
  have h := Vary.fixed d (rate_small p.radii.far)
  have j := h.mul h
  have x := (p.speeds.speed.mul a).mul j
  have y := (a.mul p.speeds.scaled).mul (j.mul h)
  simp only [zero_mul,mul_zero,add_zero] at x y
  have r : Vary d (fun n => (launch R w n).drive) (fun n => (launch R z n).drive) 0 0 := by
    simp only [Launch.drive,sq]
    exact x
  have s : Vary d (fun n => (launch R w n).torque) (fun n => (launch R z n).torque) 0 0 := by
    simp only [Launch.torque,pow_succ,pow_zero,one_mul]
    exact y
  exact r.pair (s.pair (p.terminal i))

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.raw_edge
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.rate_power
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.edge_long
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Launch.integral_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Launch.primitive_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Launch.view_end
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.launch_power
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.trial
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.exclude
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.input_variation
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.torque_size
