import PhaseHullFlow.RelativeTrace

/-! # Transport error and angular impulse over one step -/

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
variable {S : ℝ → Slice P}

def errV (z v : Slice P) := fun x => (ux z x-ux v x)^2+(uy z x-uy v x)^2

def distV (z v : Slice P) := ∫ x in 0..P,errV z v x

theorem ux_ct (z : Slice P) : ContinuousOn (ux z) (uIcc 0 P) :=
  z.tangent_cont z.ax

theorem uy_ct (z : Slice P) : ContinuousOn (uy z) (uIcc 0 P) :=
  z.tangent_cont z.ay

theorem errV_ct (z v : Slice P) : ContinuousOn (errV z v) (uIcc 0 P) :=
  (((ux_ct z).sub (ux_ct v)).pow 2).add (((uy_ct z).sub (uy_ct v)).pow 2)

theorem distV_eq (z v : Slice P) :
    distV z v=gap P (ux z) (ux v)+gap P (uy z) (uy v) := by
  exact intervalIntegral.integral_add (((ux_ct z).sub (ux_ct v)).pow 2).intervalIntegrable
    (((uy_ct z).sub (uy_ct v)).pow 2).intervalIntegrable

theorem Track.travel (run : Track a b β α Λ R G D N S X Y)
    (i : s∈G) (j : t∈G) : distV (S s) (S t) ≤ 96*|N s-N t| := by
  have p := (S 0).period
  have m := run.motion
  have h := run.reg
  have x : Spatial P G D X (TX S) := by
    refine ⟨fun t _ => tangent_ac _ (S t).ax,?_,h.dx,m.tx⟩
    intro t _
    simp only [TX,Slice.tangent,(S t).loopX,(S t).loopU]
  have y : Spatial P G D Y (TY S) := by
    refine ⟨fun t _ => tangent_ac _ (S t).ay,?_,h.dy,m.ty⟩
    intro t _
    simp only [TY,Slice.tangent,(S t).loopY,(S t).loopU]
  rw [distV_eq,show (96:ℝ)=48+48 by norm_num,add_mul]
  exact add_le_add (x.modulus p m.clock m.first i j) (y.modulus p m.clock m.second i j)
end Relative
end Angular

end

/-! ## Tripling estimate for a change of tangent and angle -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem directions (u : x^2+y^2=1) (v : a^2+b^2=1) (l : 1≤R*r) (k : 1≤R*s) :
    (x-a)^2+(y-b)^2 ≤ R^2*((r*x-s*a)^2+(r*y-s*b)^2) := by
  have w : (r*x-s*a)^2+(r*y-s*b)^2=(r-s)^2+r*s*((x-a)^2+(y-b)^2) := by
    linear_combination (r^2-r*s)*u+(s^2-r*s)*v
  rw [w]
  linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le l k)
    (add_nonneg (sq_nonneg (x-a)) (sq_nonneg (y-b))),sq_nonneg (R*(r-s))]

theorem distance3 (a b c d : ℝ) : (a-d)^2 ≤ 3*((a-b)^2+(b-c)^2+(c-d)^2) := by
  linarith only [sq_nonneg (a-b-(b-c)),sq_nonneg (b-c-(c-d)),sq_nonneg (a-b-(c-d))]

theorem miss_three (w : Band z β α Λ R) (k : Band z₁ β α Λ R) (i : x∈Icc 0 P)
    (θ η : ℝ) :
    2*miss (z.x x) (z.y x) θ ≤
      3*(R^2*errV z z₁ x+2*miss (z₁.x x) (z₁.y x) η+2*(θ-η)^2) := by
  have r := directions (z.unit x) (z₁.unit x) (w.low _ i) (k.low _ i)
  have a := pow_le_pow_left₀ (abs_nonneg _) (abs_cos_sub_cos_le η θ) 2
  have b := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_sin_le η θ) 2
  simp only [sq_abs] at a b
  unfold errV ux uy
  simp only [tangent_val]
  linarith only [r,a,b,deviation (z.unit x) θ,deviation (z₁.unit x) η,
    distance3 (z.x x) (z₁.x x) (cos η) (cos θ),distance3 (z.y x) (z₁.y x) (sin η) (sin θ)]

theorem cost_three (w : Band z β α Λ R) (k : Band z₁ β α Λ R) (lens : Lens P R g F)
    (f B : ℝ → ℝ) (i : x∈Icc 0 P) :
    cost z g F x ≤ 6*R^2*cost z₁ f B x+6*R*(g x-f x)^2+3*R^3*errV z z₁ x := by
  have p := w.pos
  have l := (weights (lens.guide.close _ i)).1
  have y := mul_le_mul (w.ceiling x i) l (zero_le_one.trans (wt_one _)) p.le
  have u := one_le_mul_of_one_le_of_one_le (k.low x i) (wt_one (f x-B x))
  unfold cost error
  linarith only [mul_le_mul_of_nonneg_right y (bounds (z.unit x) (g x)).1,
    mul_le_mul_of_nonneg_right u (mul_nonneg p.le (bounds (z₁.unit x) (f x)).1),
    mul_le_mul_of_nonneg_left (miss_three w k i (g x) (f x)) p.le]
end Relative
end Angular

end

/-! ## Energy estimate on the interior of one implicit step -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem gap_int (i : AC2 P g) (j : AC2 P f) :
    IntervalIntegrable (fun x => (g x-f x)^2) volume 0 P :=
  ((i.cont.sub j.cont).pow 2).intervalIntegrable

theorem Track.three (run : Track a b β α Λ R G D N S X Y) (i : s∈G) (j : t∈G)
    (lens : Lens P R g F) (old : Lens P R f B) :
    energy (S s) g F ≤ 6*R^2*energy (S t) f B+6*R*gap P g f+288*R^3*|N s-N t| := by
  have w := run.band s i
  have h := w.pos
  have c := (old.acE (S t)).continuousOn.intervalIntegrable (μ:=volume)
  have m := gap_int lens.data old.data
  have z := (errV_ct (S s) (S t)).intervalIntegrable (μ:=volume)
  have e := intervalIntegral.integral_mono_on w.medium.per.le
    (lens.acE (S s)).continuousOn.intervalIntegrable
    (((c.const_mul (6*R^2)).add (m.const_mul (6*R))).add (z.const_mul (3*R^3)))
    (fun _ u => cost_three w (run.band _ j) lens f B u)
  rw [intervalIntegral.integral_add ((c.const_mul _).add (m.const_mul _)) (z.const_mul _),
    intervalIntegral.integral_add (c.const_mul _) (m.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  refine e.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (run.travel i j) (by positivity : 0≤3*R^3)).trans_eq (by ring)

theorem force_shift (z w : Slice P) (lens : Lens P R g F) :
    normSq P (fun x => force z g F x-force w g F x) ≤ 25*distV z w := by
  rw [distV,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on z.period.le
    (((lens.acF z).continuousOn.sub (lens.acF w).continuousOn).pow 2).intervalIntegrable
    ((errV_ct z w).intervalIntegrable.const_mul _)
  intro x i
  simp only [Pi.pow_apply,Pi.sub_apply,force,errV,ux,uy,tangent_val,←lin_rate]
  exact lin_sq (lens.guide.close _ i) (rad_sq (speed_pos z x).le (speed_pos w x).le
    (z.unit x) (w.unit x))
end Relative
end Angular

end

/-! ## Moving the angular impulse to a fixed physical time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem impulse_step (j : Step P δ A f g q) {F : ℝ → ℝ} (z : Slice P) :
    δ*impulse z g F q=pair P (fun x => g x-f x) (force z g F) := by
  unfold impulse pair
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [j.flow] with x a i
  rw [←mul_assoc,a i]

theorem Track.shift (run : Track a b β α Λ R G D N S X Y) (i : s∈G) (k : t∈G)
    (j : Step P δ A f g q) (lens : Lens P R g F) (e : 0<ε) :
    impulse (S t) g F q-impulse (S s) g F q ≤
      ε/δ^2*gap P g f + (2400/ε)*|N s-N t| := by
  have p := (S 0).period
  have l := j.time
  have a : Sq P (fun x => g x-f x) := Sq.of_cont (j.new.cont.sub j.old.cont)
  have c := (lens.acF (S t)).continuousOn
  have d := (lens.acF (S s)).continuousOn
  have y : Sq P (fun x => force (S t) g F x-force (S s) g F x) := Sq.of_cont (c.sub d)
  have h := Sq.young p a y (div_pos e l)
  rw [←pair_change a (Sq.of_cont c) (Sq.of_cont d),←impulse_step j,←impulse_step j,
    ←mul_sub,abs_mul,abs_of_pos l] at h
  have t₁ := (force_shift (S t) (S s) lens).trans
    (mul_le_mul_of_nonneg_left (run.travel k i) (by norm_num))
  rw [abs_sub_comm (N t)] at t₁
  rw [div_pow,show 2*(ε/δ)*(δ*|impulse (S t) g F q-impulse (S s) g F q|)=
    2*ε*|impulse (S t) g F q-impulse (S s) g F q| by field_simp] at h
  have h₁ := h.trans (add_le_add le_rfl t₁)
  apply le_of_mul_le_mul_left _ e
  rw [mul_add,←mul_assoc ε (2400/ε),mul_div_cancel₀ _ e.ne',←mul_assoc ε (ε/δ^2),
    show ε*(ε/δ^2)=ε^2/δ^2 by ring,gap]
  linarith only [h₁,mul_le_mul_of_nonneg_left
    (le_abs_self (impulse (S t) g F q-impulse (S s) g F q)) e.le,
    mul_nonneg e.le (abs_nonneg (impulse (S t) g F q-impulse (S s) g F q))]
end Relative
end Angular

end

/-! ## Cost of the angular update on its starting slice -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem angular_jump (w : Band z β α Λ R) (j : Step P δ A f g q)
    (lens : Lens P R g F) (old : Lens P R f B)
    (e : ∀ x∈Icc (0:ℝ) P,|F x-B x|≤δ*R) :
    energy z g F-energy z f B ≤ δ*impulse z g F q+3*R*gap P g f+δ*R*energy z f B := by
  have m := (lens.acE z).continuousOn.intervalIntegrable (μ:=volume)
  have n := (old.acE z).continuousOn.intervalIntegrable (μ:=volume)
  have l := (gap_int j.new j.old).const_mul (3*R)
  have a : IntervalIntegrable (fun x => (g x-f x)*force z g F x) volume 0 P :=
    ((j.new.cont.sub j.old.cont).mul (lens.acF z).continuousOn).intervalIntegrable
  rw [impulse_step j z]
  unfold energy pair gap normSq
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add a l,←intervalIntegral.integral_add (a.add l) (n.const_mul _),
    ←intervalIntegral.integral_sub m n]
  apply intervalIntegral.integral_mono_on z.period.le (m.sub n) ((a.add l).add (n.const_mul _))
  intro x i
  simp only [force,cost]
  linarith only [mul_le_mul_of_nonneg_left
    (jump (η:=f x) (z.unit x) (lens.guide.close x i) (e x i)) (speed_pos z x).le,
    mul_le_mul_of_nonneg_right (w.ceiling x i) (sq_nonneg (g x-f x))]
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.travel
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.directions
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.cost_three
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.three
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.force_shift
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.shift
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.angular_jump
