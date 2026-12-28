import PhaseHullFlow.RelativeTest

/-! # Time derivative and relative comparison in physical variables -/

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
def plane (z w : Slice P) (g F : ℝ → ℝ) :=
  pair P (gx z g F) (w.tangent w.x)+pair P (gy z g F) (w.tangent w.y)

theorem Lens.plane_formula (lens : Lens P R g F) (z w : Slice P) :
    energy w g F-plane z w g F =
      ∫ x in 0..P,speed w x*wt (g x-F x)*(1-(z.x x*w.x x+z.y x*w.y x)) := by
  have a := Sq.of_cont (lens.acX z).continuousOn
  have b := Sq.of_cont (lens.acY z).continuousOn
  have c := Sq.of_cont (w.tangent_cont w.ax)
  have d := Sq.of_cont (w.tangent_cont w.ay)
  unfold energy plane pair
  rw [←intervalIntegral.integral_add (a.prod c) (b.prod d),←intervalIntegral.integral_sub
    (lens.acE w).continuousOn.intervalIntegrable ((a.prod c).add (b.prod d))]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [tangent_val]
  unfold cost error miss co gx gy grad
  ring

theorem Lens.plane_lower (lens : Lens P R g F) (z w : Slice P) :
    plane z w g F-plane z z g F ≤ energy w g F-energy z g F := by
  have j : energy z g F-plane z z g F=0 := by
    rw [lens.plane_formula]
    apply (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    intro x _
    simp only
    rw [←sq,←sq,z.unit,sub_self,mul_zero]
  rw [←sub_eq_zero.mp j]
  apply sub_le_sub_right
  rw [←sub_nonneg,lens.plane_formula]
  apply intervalIntegral.integral_nonneg z.period.le
  intro x _
  apply mul_nonneg (mul_nonneg (speed_pos w _).le (zero_le_one.trans (wt_one _)))
  linarith only [z.unit x,w.unit x,sq_nonneg (z.x x-w.x x),sq_nonneg (z.y x-w.y x)]
end Relative
end Angular

end

/-! ## A bounded annular motion in physical time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

structure Track (a b β α Λ R : ℝ) (G : Set ℝ) (D N : ℝ → ℝ)
    (S : ℝ → Slice P) (X Y : ℝ → ℝ → ℝ) : Prop where
  motion : Motion a b β G D N S X Y
  reg : Regular a b G D S X Y
  band : ∀ t∈G,Band (S t) β α Λ R

theorem multiple (w : Clock a b G D N) (e : 1≤C) :
    Clock a b G (fun t => C*D t) (fun t => C*N t) := by
  refine ⟨w.span,w.good,w.full,fun t => one_le_mul_of_one_le_of_one_le e (w.pos _),
    w.finite.const_mul C,?_⟩
  funext t
  rw [w.primitive,intervalIntegral.integral_const_mul]

variable (run : Track a b β α Λ R G D N S X Y)
include run

theorem Track.size (i : t∈G) : Size (S t) (D t) :=
  size_at run.reg run.motion.clock i

theorem Track.support (lens : Lens P R g F) (i : s∈G) (j : t∈G) :
    -(charge P (gx (S s) g F) X s t+charge P (gy (S s) g F) Y s t) ≤
       energy (S t) g F-energy (S s) g F := by
  have m := run.motion
  have r := Ioo_subset_Icc_self (m.clock.good i)
  have z := Ioo_subset_Icc_self (m.clock.good j)
  have u := lens.acX (S s)
  have v := lens.acY (S s)
  have x := lens.loopX (S s)
  have y := lens.loopY (S s)
  unfold charge
  rw [parts u x (m.first.spatial _ z) (m.first.loop _ j) (m.tx _ j),
    parts v y (m.second.spatial _ z) (m.second.loop _ j) (m.ty _ j),
    parts u x (m.first.spatial _ r) (m.first.loop _ i) (m.tx _ i),
    parts v y (m.second.spatial _ r) (m.second.loop _ i) (m.ty _ i)]
  have k := lens.plane_lower (S s) (S t)
  unfold plane at k
  linarith only [k]
end Relative
end Angular

end

/-! ## Physical time chain rule for a fixed angular test -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem Track.trace (run : Track a b β α Λ R G D N S X Y) (lens : Lens P R g F) :
    ∃ l,Trace a b G (fun t => energy (S t) g F) (fun t => action (S t) β g F) l := by
  have p := (S 0).period
  have m := run.motion
  have c := cap_one p R g
  apply (multiple m.clock c).chain
  constructor
  intro s i
  obtain ⟨⟨u,u₁⟩,⟨v,v₁⟩⟩ := lens.tests (run.band s i) (run.size i)
  refine ⟨fun t => -(charge P (gx (S s) g F) X s t+charge P (gy (S s) g F) Y s t),
    ?_,?_,?_,?_⟩
  · exact (((m.first.observation m.clock p u).sub continuousOn_const).add
      ((m.second.observation m.clock p v).sub continuousOn_const)).neg
  · simp [charge]
  · exact (((m.first.weak s i _ u).sub_const _).fun_add
      ((m.second.weak s i _ v).sub_const _)).neg
  intro t j
  refine ⟨run.support lens i j,?_⟩
  simp only [abs_neg,←mul_sub,abs_mul,abs_of_pos (zero_lt_one.trans_le c)]
  have e := Ioo_subset_Icc_self (m.clock.good i)
  have r := Ioo_subset_Icc_self (m.clock.good j)
  apply (abs_add_le _ _).trans
  unfold charge
  linarith only [m.first.diff p u e r,m.second.diff p v e r,
    mul_le_mul_of_nonneg_left u₁ (abs_nonneg (t-s)),
    mul_le_mul_of_nonneg_left v₁ (abs_nonneg (t-s)),
    mul_le_mul_of_nonneg_right c (abs_nonneg (N t-N s))]
end Relative
end Angular

end

/-! ## Pointwise comparison at a regular physical time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def residual (z : Slice P) (β : ℝ) (g F q : ℝ → ℝ) := fun x =>
  (deriv (gx z g F) x*z.velocity β z.x x+deriv (gy z g F) x*z.velocity β z.y x)
    -deriv (force z g F) x*q x

theorem physical (lens : Lens P R g F) (w : Band z β α Λ R) (med : Medium P α Λ A)
    (j : Step P δ A f g q) (y : ∀ x∈Icc (0:ℝ) P,|coeff β z x-A x|≤ε) (L : ℝ) :
    ∀ᵐ x,x∈uIoc 0 P →
      residual z β g F q x+L*|deriv (loss z g) x| ≤
        (factorQ R (α/R)+(2/(α/R))*L^2)*loss z g x+
          R^2*|deriv (speed z) x| *loss z g x + (8/(α/R))*ε^2*spend z x := by
  filter_upwards [lens.points z,lens.guide.slope,j.law] with x r h t i
  have e := r i
  have m : x∈Icc 0 P := by simpa only [uIcc_of_le z.period.le] using uIoc_subset_uIcc i
  have b := med.band x m
  have l := div_pos med.pos w.pos
  obtain ⟨a,u,v,k⟩ := w.elliptic m b
  have n := compare (z.unit x) (lens.guide.close _ m) (g x) (crosses z x)
    (deriv g x) (deriv (speed z) x) (coeff β z x) (speed_pos z x) a l u v k (h i)
  have g₁ := absorb l (z.unit x) (g x) (crosses z x) (deriv g x) L
  have g₂ := pow_le_pow_left₀ (abs_nonneg _) (y x m) 2
  rw [sq_abs] at g₂
  have g₃ := mul_le_mul_of_nonneg_left g₂ (show 0≤(8/(α/R))*spend z x by
    unfold spend;positivity)
  rw [residual,e.dxg,e.dyg,e.df,e.dq.deriv,velocity_eq e.du,velocity_eq e.du,
    e.toPoint.fx.deriv,e.toPoint.fy.deriv,←(eq_div_iff a.ne').mp (t i)]
  rw [←e.toPoint.energy] at n
  unfold current at n
  unfold loss
  linarith only [n,g₁,g₃]
end Relative
end Angular

end

/-! ## The regular-slice comparison inequality -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

def growth (P R α : ℝ) := chargeQ P R (α/R)*R
def penalty (R α : ℝ) := 16/(α/R)
def impulse (z : Slice P) (g F q : ℝ → ℝ) := pair P (deriv q) (force z g F)

theorem growth_pos (p : 0<P) (e : 0<R) (a : 0<α) : 0<growth P R α := by
  unfold growth chargeQ factorQ;positivity

theorem Track.compare (run : Track a b β α Λ R G D N S X Y)
    (i : t∈G) (lens : Lens P R g F) (med : Medium P α Λ A)
    (j : Step P δ A f g q) (y : ∀ x∈Icc (0:ℝ) P,|coeff β (S t) x-A x|≤ε) :
    impulse (S t) g F q-action (S t) β g F ≤
      growth P R α*D t*energy (S t) g F+penalty R α*ε^2*D t := by
  let u := S t
  have h := run.size i
  have w := run.band t i
  have pp := med.per
  have a₁ := w.pos
  have a₂ := div_pos med.pos a₁
  obtain ⟨v₁,v₂⟩ := lens.tests w h
  have o := v₁.1.prod (run.motion.first.speed t i)
  have r := v₂.1.prod (run.motion.second.speed t i)
  have b := (lens.acF u).intervalIntegrable_deriv.mul_continuousOn j.flux.continuousOn
  have c : IntervalIntegrable (residual u β g F q) volume 0 P := (o.add r).sub b
  have e := one_period med.per a₂ a₁ h.one (lens.acQ u)
    (fun x _ => (bounds (u.unit x) _).1) h.rad.1 h.rad.2 c
    (h.int.const_mul (8/(α/R)*ε^2)) (physical lens w med j y _)
  have h₁ : (∫ x in 0..P,residual u β g F q x) =
      impulse u g F q-action u β g F := by
    have l := (lens.acF u).integral_mul_deriv_eq_deriv_mul j.flux
    rw [lens.loopF u,j.loop,sub_self,zero_sub] at l
    unfold residual action impulse pair
    rw [intervalIntegral.integral_sub (o.add r) b,intervalIntegral.integral_add o r,
      sub_eq_add_neg,←l,show (fun x => force u g F x*deriv q x)=(fun x => deriv q x*force u g F x)
        from funext (fun _ => mul_comm _ _)]
    unfold u;ring
  rw [h₁,intervalIntegral.integral_const_mul] at e
  refine e.trans (add_le_add ?_ ?_)
  · have v : 0≤chargeQ P R (α/R)*D t :=
      mul_nonneg (by unfold chargeQ factorQ;positivity) (zero_le_one.trans h.one)
    refine (mul_le_mul_of_nonneg_left (lens.coercive w) v).trans_eq ?_
    unfold growth;ring
  · refine (mul_le_mul_of_nonneg_left h.bound (by positivity : 0≤8/(α/R)*ε^2)).trans_eq ?_
    unfold penalty;ring
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Lens.plane_lower
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.support
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.trace
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.physical
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.compare
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.growth_pos
