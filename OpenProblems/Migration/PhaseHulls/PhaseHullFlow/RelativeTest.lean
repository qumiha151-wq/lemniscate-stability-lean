import PhaseHullFlow.PhysicalGradient

/-! # Admissible comparison tests on a regular slice -/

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

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def cosine (g : ℝ → ℝ) := fun x => cos (g x)
def sine (g : ℝ → ℝ) := fun x => sin (g x)
def loss (z : Slice P) (g : ℝ → ℝ) := fun x => miss (z.x x) (z.y x) (g x)
def gx (z : Slice P) (g F : ℝ → ℝ) :=
  fun x => grad (z.x x) (cos (g x)) (g x-F x)
def gy (z : Slice P) (g F : ℝ → ℝ) :=
  fun x => grad (z.y x) (sin (g x)) (g x-F x)
def cost (z : Slice P) (g F : ℝ → ℝ) :=
  fun x => speed z x*error (z.x x) (z.y x) (g x) (F x)
def force (z : Slice P) (g F : ℝ → ℝ) :=
  fun x => speed z x*rate (z.x x) (z.y x) (g x) (F x)
def energy (z : Slice P) (g F : ℝ → ℝ) := ∫ x in 0..P,cost z g F x
def action (z : Slice P) (β : ℝ) (g F : ℝ → ℝ) :=
  -(pair P (deriv (gx z g F)) (z.velocity β z.x)+pair P (deriv (gy z g F)) (z.velocity β z.y))

structure Lens (P R : ℝ) (g F : ℝ → ℝ) : Prop where
  data : AC2 P g
  loop : circ P g
  guide : Guide P R g F

abbrev Abs (P : ℝ) (f : ℝ → ℝ) := AbsolutelyContinuousOnInterval f 0 P

variable (lens : Lens P R g F)
include lens

theorem Lens.acC : Abs P (cosine g) := ac_smooth (f:=g) lens.data.1 contDiff_cos
theorem Lens.acS : Abs P (sine g) := ac_smooth (f:=g) lens.data.1 contDiff_sin
theorem Lens.acW : Abs P (fun x => wt (g x-F x)) :=
  (ac_const _ _ _).fun_add ((ac_pow (lens.data.1.fun_sub lens.guide.reg) 2).const_mul _)
theorem Lens.acD : Abs P (fun x => dw (g x-F x)) :=
  (lens.data.1.fun_sub lens.guide.reg).const_mul _
theorem Lens.acQ (z : Slice P) : Abs P (loss z g) :=
  (ac_const _ _ _).fun_sub ((z.ax.1.fun_mul lens.acC).fun_add (z.ay.1.fun_mul lens.acS))
theorem Lens.acX (z : Slice P) : Abs P (gx z g F) := lens.acW.fun_mul (z.ax.1.fun_sub lens.acC)
theorem Lens.acY (z : Slice P) : Abs P (gy z g F) := lens.acW.fun_mul (z.ay.1.fun_sub lens.acS)
theorem Lens.acE (z : Slice P) : Abs P (cost z g F) :=
  (speed_ac z).fun_mul (lens.acW.fun_mul (lens.acQ z))
theorem Lens.acF (z : Slice P) : Abs P (force z g F) :=
  by
    have e : Abs P (fun x => -z.x x) := by
      simpa only [neg_one_mul] using z.ax.1.const_mul (-1)
    exact (speed_ac z).fun_mul ((lens.acD.fun_mul (lens.acQ z)).fun_sub (lens.acW.fun_mul
      ((e.fun_mul lens.acS).fun_add (z.ay.1.fun_mul lens.acC))))
end Relative
end Angular

end

/-! ## Seams, positivity and coercivity of the weighted angular error -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem cost_nn (z : Slice P) (g F : ℝ → ℝ) (x : ℝ) : 0≤cost z g F x :=
  mul_nonneg (speed_pos _ _).le (mul_nonneg (zero_le_one.trans (wt_one _)) (bounds (z.unit x) _).1)

theorem energy_nn (z : Slice P) (g F : ℝ → ℝ) : 0≤energy z g F :=
  intervalIntegral.integral_nonneg z.period.le fun x _ => cost_nn z g F x

theorem energy_zero (h : Matches z g) (F : ℝ → ℝ) : energy z g F=0 := by
  refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
  intro x i
  rw [uIcc_of_le z.period.le] at i
  obtain ⟨a,b⟩ := h x i
  rw [cost,error,miss,co,a,b,←sq,←sq,z.unit,sub_self,mul_zero,mul_zero]

variable (lens : Lens P R g F)
include lens

theorem Lens.loopX (z : Slice P) : gx z g F P=gx z g F 0 := by
  rw [gx,z.loopX,lens.loop.1,lens.guide.same];rfl
theorem Lens.loopY (z : Slice P) : gy z g F P=gy z g F 0 := by
  rw [gy,z.loopY,lens.loop.2,lens.guide.same];rfl
theorem Lens.loopF (z : Slice P) : force z g F P=force z g F 0 := by
  simp only [force,rate,miss,co,si,speed,z.loopU,z.loopX,z.loopY,lens.loop.1,lens.loop.2,
    lens.guide.same]

theorem Lens.coercive (w : Band z β α Λ R) :
    (∫ x in 0..P,loss z g x) ≤ R*energy z g F := by
  rw [energy,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on z.period.le
    (lens.acQ z).continuousOn.intervalIntegrable
    ((lens.acE z).continuousOn.intervalIntegrable.const_mul _)
  intro x j
  rw [cost,error,←mul_assoc,←mul_assoc]
  exact le_mul_of_one_le_left (bounds (z.unit x) _).1
    (one_le_mul_of_one_le_of_one_le (w.low x j) (wt_one _))
end Relative
end Angular

end

/-! ## Differentiation of the comparison fields -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
structure AtPoint (z : Slice P) (g F : ℝ → ℝ) (x : ℝ) : Prop extends Point z x where
  dg : HasDerivAt g (deriv g x) x
  dF : HasDerivAt F (deriv F x) x

theorem Lens.points (lens : Lens P R g F) (z : Slice P) :
    ∀ᵐ x,x∈uIoc 0 P → AtPoint z g F x := by
  filter_upwards [Relative.points z,lens.data.1.ae_differentiableAt,lens.guide.reg.ae_differentiableAt]
    with x i j k l
  exact ⟨i l,(j (uIoc_subset_uIcc l)).hasDerivAt,(k (uIoc_subset_uIcc l)).hasDerivAt⟩

variable (pt : AtPoint z g F x)
include pt

theorem AtPoint.weight :
    HasDerivAt (fun t => wt (g t-F t)) (dw (g x-F x)*(deriv g x-deriv F x)) x := by
  refine ((((pt.dg.fun_sub pt.dF).fun_pow 2).const_mul 2).const_add 1).congr_deriv ?_
  unfold dw;push_cast;ring

theorem AtPoint.dxg :
    deriv (gx z g F) x = slope (z.x x) (-z.y x) (cos (g x)) (-sin (g x))
      (g x-F x) (crosses z x) (deriv g x) (deriv F x) := by
  exact ((pt.weight.fun_mul (pt.toPoint.fx.fun_sub pt.dg.cos)).deriv).trans (by unfold slope;ring)

theorem AtPoint.dyg :
    deriv (gy z g F) x = slope (z.y x) (z.x x) (sin (g x)) (cos (g x))
      (g x-F x) (crosses z x) (deriv g x) (deriv F x) := by
  exact ((pt.weight.fun_mul (pt.toPoint.fy.fun_sub pt.dg.sin)).deriv).trans (by unfold slope;ring)

theorem AtPoint.dq :
    HasDerivAt (loss z g) (si (z.x x) (z.y x) (g x)*(crosses z x-deriv g x)) x := by
  refine (((pt.toPoint.fx.fun_mul pt.dg.cos).fun_add
    (pt.toPoint.fy.fun_mul pt.dg.sin)).const_sub 1).congr_deriv ?_
  unfold si;ring

theorem AtPoint.ds :
    HasDerivAt (fun t => si (z.x t) (z.y t) (g t))
      ((1-loss z g x)*(crosses z x-deriv g x)) x := by
  refine ((pt.toPoint.fx.neg.fun_mul pt.dg.sin).fun_add
    (pt.toPoint.fy.fun_mul pt.dg.cos)).congr_deriv ?_
  unfold loss miss co;simp only [Pi.neg_apply];ring

theorem AtPoint.df :
    deriv (force z g F) x=drive (speed z x) (deriv (speed z) x) (loss z g x)
      (si (z.x x) (z.y x) (g x)) (g x-F x) (crosses z x) (deriv g x) (deriv F x) := by
  have h := pt.toPoint.sp.fun_mul ((((pt.dg.fun_sub pt.dF).const_mul 4).fun_mul
    pt.dq).fun_sub (pt.weight.fun_mul pt.ds))
  rw [show deriv (force z g F) x=_ from h.deriv]
  unfold drive loss dw;ring
end Relative
end Angular

end

/-! ## A square-integrable support gradient for each fixed comparison -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def meter (R : ℝ) (z : Slice P) (g : ℝ → ℝ) :=
  fun x => 16*R^2*spend z x+32*deriv g x^2+16*R^2

def meterCap (P R : ℝ) (g : ℝ → ℝ) :=
  1+32*R^2+32*slopeCost P g+16*R^2*P

theorem cap_one (p : 0<P) (R : ℝ) (g : ℝ → ℝ) : 1≤meterCap P R g := by
  have z : 0≤slopeCost P g := norm_nonneg p _
  unfold meterCap
  linarith only [z,sq_nonneg R,mul_nonneg (sq_nonneg R) p.le]

theorem Size.meter_int (h : Size z d) (a : AC2 P g) (R : ℝ) :
    IntervalIntegrable (meter R z g) volume 0 P :=
  ((h.int.const_mul _).add (a.2.const_mul _)).add intervalIntegrable_const

theorem Size.meter_le (h : Size z d) (a : AC2 P g) (R : ℝ) :
    (∫ x in 0..P,meter R z g x) ≤ meterCap P R g*d := by
  unfold meter meterCap slopeCost
  rw [intervalIntegral.integral_add ((h.int.const_mul _).add (a.2.const_mul _))
    intervalIntegrable_const,intervalIntegral.integral_add (h.int.const_mul _) (a.2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have t := mul_le_mul_of_nonneg_left h.one (norm_nonneg z.period (deriv g))
  unfold normSq at *
  linarith only [t,h.one,mul_le_mul_of_nonneg_left h.bound (sq_nonneg R),
    mul_le_mul_of_nonneg_left h.one (mul_nonneg (sq_nonneg R) z.period.le)]

theorem slope_cap (a : x^2+y^2=1) (θ m n : ℝ) (h : |d|≤1/100) (j : |k|≤R) :
    slope x (-y) (cos θ) (-sin θ) d m n k^2+slope y x (sin θ) (cos θ) d m n k^2 ≤
      16*m^2+32*n^2+16*R^2 := by
  have u := slope_sq a h θ m n k
  have v := diff_pos (circ_aux a θ) m (-n)
  have b := (bounds a θ).2.1
  have e := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at e
  unfold diss diff at u
  unfold diff at v
  linarith only [u,v,e,mul_le_mul_of_nonneg_right b (sq_nonneg k),
    mul_le_mul_of_nonneg_right b (sq_nonneg n)]

theorem Lens.gradient (lens : Lens P R g F) (w : Band z β α Λ R) :
    ∀ᵐ x,x∈uIoc 0 P → deriv (gx z g F) x^2+deriv (gy z g F) x^2≤meter R z g x := by
  filter_upwards [lens.points z,lens.guide.slope] with x a b i
  have j := a i
  have y : x∈Icc 0 P := by simpa only [uIcc_of_le z.period.le] using uIoc_subset_uIcc i
  rw [j.dxg,j.dyg,meter]
  have o := w.angular j.toPoint y
  rw [←(cross_value _ j.dx j.dy).2.2] at o
  linarith only [o,slope_cap (z.unit x) (g x) (crosses z x) (deriv g x) (lens.guide.close x y) (b i)]
end Relative
end Angular

end

/-! ## Admissibility of both time observations -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem test_bound (p : 0<P) (m : Abs P f) (s : IntervalIntegrable B volume 0 P)
    (e : ∀ᵐ x,x∈uIoc 0 P → deriv f x^2≤B x) (k : (∫ x in 0..P,B x)≤d) :
    Tested P d f := by
  have v : ∀ᵐ x ∂volume.restrict (uIoc 0 P),deriv f x^2≤B x := by
    filter_upwards [ae_restrict_of_ae e,ae_restrict_mem measurableSet_uIoc] with x i j
    exact i j
  have r : IntervalIntegrable (fun x => deriv f x^2) volume 0 P := by
    apply s.mono_fun' (m.intervalIntegrable_deriv.def'.aestronglyMeasurable.pow 2)
    filter_upwards [v] with x i
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact i
  refine ⟨⟨m.intervalIntegrable_deriv,r⟩,le_trans ?_ k⟩
  apply intervalIntegral.integral_mono_ae_restrict p.le r s
  rwa [←Measure.restrict_congr_set Ioc_ae_eq_Icc,←uIoc_of_le p.le]

theorem Lens.tests (lens : Lens P R g F) (w : Band z β α Λ R) (s : Size z d) :
    Tested P (meterCap P R g*d) (gx z g F) ∧ Tested P (meterCap P R g*d) (gy z g F) := by
  have a := s.meter_int lens.data R
  have b := s.meter_le lens.data R
  exact ⟨test_bound z.period (lens.acX z) a
      ((lens.gradient w).mono fun _ h j => (le_add_of_nonneg_right (sq_nonneg _)).trans (h j)) b,
    test_bound z.period (lens.acY z) a
      ((lens.gradient w).mono fun _ h j => (le_add_of_nonneg_left (sq_nonneg _)).trans (h j)) b⟩
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Lens.acE
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Lens.acF
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.energy_zero
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Lens.coercive
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.AtPoint.df
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Lens.gradient
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Size.meter_le
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Lens.tests
