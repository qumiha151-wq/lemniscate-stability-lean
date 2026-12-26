import SolitonClassification.NearMinimum.CutStress

/-! # Positive phase velocity up to a point beyond the peak -/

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

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
variable {R : ℕ → ℝ} {B L : ℝ}

def atCut (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  run (P n) (y n) e (u n)
def reach (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (T : ℝ) (n : ℕ) :=
  span (P n) (atCut P y e u n) (u n) T
def phaseAt (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ : ℝ) (n : ℕ) :=
  phase (P n) e (atCut P y e u n) (u n) σ

namespace ArcBand
variable (d : Radial.Selected P Y W y i f v σ q u)
include d

theorem full (p : 0<T) (h : T<endTime) (a : Tendsto R atTop atTop) :
    ∃ M H L, 2≤M ∧ 0<H ∧ 0<L ∧ ∀ᶠ n in atTop, ∀ x∈Icc L (reach P y e u T n),
      Bounds M H (launch R (family P y e u) n) x := by
  obtain ⟨K,l,m⟩ := ArcBand.bound d p h
  have g := (extend d p h).pass
  have r := Radial.equivalent d.center i d.approach
  refine ⟨64*cover T,16*Excess.factor T,2*K,by linarith only [g.cover_large],
    mul_pos (by norm_num) g.factor_pos,by positivity,?_⟩
  filter_upwards [m,d.far.eventually (eventually_ge_atTop 0),a.eventually_gt_atTop 0,
    r.eventually_const_lt (by norm_num : (1:ℝ)/2<1),r.eventually_lt_const one_lt_two]
    with n j k w z v x s
  have b := placed i k w
  apply b.bounds i _ l g.factor_pos ⟨z.le,v.le⟩ j s
  change rate (R n)*speed (R n) ((P n).b)/(P n).a=(P n).b/(P n).a
  rw [rate_speed w]

theorem light (p : 0<T) (h : T<endTime) :
    ∀ᶠ n in atTop, Light (P n) e (u n) σ T := by
  obtain ⟨C,a,b⟩ := d.lower h
  filter_upwards [d.approach.eventually_lt_const p,d.slow,b] with n l m k
  exact ⟨l.le,m.2.2.1.le,fun _ j => Radial.strength _ i (a.trans_le (k _ j))⟩

theorem lit (p : 0<T) (h : T<endTime) (a : Tendsto R atTop atTop)
    (j : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1) :
    ∀ᶠ n in atTop, Lift (launch R (family P y e u) n) σ
      (reach P y e u T n) (phaseAt P y e u σ n) := by
  filter_upwards [light d p h,d.far.eventually (eventually_ge_atTop 0),
    a.eventually_gt_atTop 0,j,d.center.short.dil.eventually_const_lt zero_lt_one]
    with n l r s m g
  apply (placed i r s).lift l d.last.sign.sq g
  change (P n).a^2+(rate (R n)*speed (R n) (P n).b)^2=1
  rw [rate_speed s,m]

theorem long (p : 0<T) : Tendsto (reach P y e u T) atTop atTop := by
  have b : Tendsto (fun n => T-u n) atTop (𝓝 T) := by simpa using d.approach.const_sub T
  have a := (d.center.short.high.const_mul_atTop D_pos).atTop_mul_pos p b
  apply tendsto_atTop_mono' _ _ a
  filter_upwards [Radial.fade d.far |>.eventually_lt_const zero_lt_one,d.approach.eventually_lt_const p,
    d.far.eventually (eventually_ge_atTop 0)] with n k l r
  exact le_div_self (mul_nonneg (mul_pos D_pos (P n).Ap).le (sub_nonneg.mpr l.le))
    (Radial.shrink_pos r) k.le

end ArcBand
end Cubic

end

/-! ## A positive lower bound for the phase velocity past a fixed arclength -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}


theorem force_bounds (q : 0≤M) (m : 0<mag v) (i : lengthSq v≤M^2) :
    |v 2|≤M ∧ |along v|≤M ∧ |across v|≤M ∧
    |Frame.slope v|≤1 ∧ |Frame.shape v|≤2 := by
  have e := norm_sq m
  have f := osc m
  have c : (Frame.shape v^2/2)≤1 := le_of_sq_le_sq
    (by nlinarith only [f,sq_nonneg (Frame.slope v)]) zero_le_one
  refine ⟨le_of_sq_le_sq ?_ q,le_of_sq_le_sq ?_ q,le_of_sq_le_sq ?_ q,
    le_of_sq_le_sq ?_ zero_le_one,le_of_sq_le_sq ?_ (by norm_num)⟩ <;> rw [sq_abs]
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans i
  · linarith only [e,i,sq_nonneg (across v)]
  · linarith only [e,i,sq_nonneg (along v)]
  · linarith only [f,sq_nonneg (Frame.shape v^2/2)]
  linarith only [c]

theorem fast_factor (m : 2≤M) (i : lengthSq v≤M^2) (j : 2*M≤mag v) :
    1/2≤factor v ∧ factor v≤2 := by
  have q : 0<M := by linarith
  have p : 0<mag v := by linarith
  have a : 1≤root v := by nlinarith only [positive p,root_sq v,j,m]
  have b : 2*M≤root v^3 := by
    rw [pow_succ,root_sq]
    exact j.trans (le_mul_of_one_le_right p.le a)
  obtain ⟨u,_,_,_,w⟩ := force_bounds q.le p i
  have k : |Frame.shape v*v 2/(2*root v^3)|≤1/2 := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos two_pos (pow_pos (positive p) 3)),
      div_le_iff₀ (mul_pos two_pos (pow_pos (positive p) 3))]
    exact (mul_le_mul w u (abs_nonneg _) two_pos.le).trans (by linarith only [b])
  unfold factor
  exact ⟨by linarith only [abs_le.mp k],by linarith only [abs_le.mp k]⟩

structure Clear (M H : ℝ) (l : Launch) (x : ℝ) : Prop extends Bounds M H l x where
  size : 2≤M
  high : 0<H
  late : 2*M*H≤x

namespace Clear
variable (c : Clear M H l x)
include c

theorem large : 2*M≤mag (l.curve x) :=
  le_of_mul_le_mul_right (c.late.trans (c.linear.trans_eq (mul_comm ..))) c.high
theorem factor_bound : 1/2≤factor (l.curve x) ∧ factor (l.curve x)≤2 :=
  fast_factor c.size c.band.sq c.large

theorem speed : root (l.curve x)/4≤velocity (l.curve x) ∧
    velocity (l.curve x)≤2*root (l.curve x) := by
  have p := positive c.band.pos
  have r : 1≤√(2:ℝ) := Real.one_le_sqrt.mpr (by norm_num)
  have s : √(2:ℝ)≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have u := mul_le_mul_of_nonneg_left c.factor_bound.1 p.le
  have w := mul_le_mul_of_nonneg_left c.factor_bound.2 p.le
  unfold velocity
  rw [le_div_iff₀ (by positivity : 0<√(2:ℝ)),div_le_iff₀ (by positivity : 0<√(2:ℝ))]
  exact ⟨by linarith only [u,mul_le_mul_of_nonneg_left s p.le],
    by linarith only [w,mul_le_mul_of_nonneg_left r p.le]⟩

end Clear
end Cubic

end

/-! ## Quantitative control of the full monotone interval -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}

/-- Quantitative positivity and linear growth in the original arclength. -/
structure Stretch (M H : ℝ) (l : Launch) (σ a b : ℝ) (F : ℝ → ℝ) : Prop where
  lift : Lift l σ b F
  order : a≤b
  late : 1≤a
  clear : ∀ x∈Icc a b, Clear M H l x

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem fast : Fast l σ a b F :=
  ⟨h.lift,zero_le_one.trans h.late,h.order,fun _ i =>
    lt_of_lt_of_le (by norm_num) (h.clear _ i).factor_bound.1⟩

theorem size : 2≤M := (h.clear _ (left_mem_Icc.mpr h.order)).size
theorem pos : 0<H := (h.clear _ (left_mem_Icc.mpr h.order)).high

end Stretch
end Cubic

end

/-! ## Actual signed cuts produce overlapping regular inverse intervals -/

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
variable {R : ℕ → ℝ} {B L : ℝ}

def Flows (M H : ℝ) (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ)
    (σ S T : ℝ) (R : ℕ → ℝ) :=
  ∀ᶠ n in atTop, Stretch M H (launch R (family P y e u) n) σ S
    (reach P y e u T n) (phaseAt P y e u σ n)

theorem ArcBand.flows (d : Radial.Selected P Y W y i f v σ q u)
    (p : 0<T) (h : T<endTime) (a : Tendsto R atTop atTop)
    (j : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1) :
    ∃ M H S, 2≤M ∧ 0<H ∧ 1≤S ∧ Flows M H P y e u σ S T R := by
  obtain ⟨M,H,L,m,g,_,c⟩ := ArcBand.full d p h a
  let S := max 1 (max L (2*M*H))
  have x : 1≤S := le_max_left ..
  refine ⟨M,H,S,m,g,x,?_⟩
  filter_upwards [c,ArcBand.lit d p h a j,(ArcBand.long d p).eventually (eventually_ge_atTop S)]
    with n k l b
  refine ⟨l,b,x,?_⟩
  intro t i
  have z := max_le_iff.mp ((le_max_right 1 _).trans i.1)
  exact ⟨k t ⟨z.1,i.2⟩,m,g,z.2⟩

theorem Flows.port (a : Flows M H P y e u σ S T R) (d : Radial.Selected P Y W y i f v σ q u) :
    ∀ᶠ n in atTop, Port (P n) e (run (P n) (y n) e (u n)) (u n) σ S T := by
  filter_upwards [a,d.far.eventually_ge_atTop 0] with n h v
  exact ⟨v,h.fast.nonneg,h.fast.rise⟩

structure Wing (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ S T : ℝ)
    (N : ℕ → ℕ) : Prop extends Approach P y e u σ S T N where
  control : ∃ M H, 2≤M ∧ 0<H ∧ 1≤S ∧ Flows M H P y e u σ S T (stars N)
  long : Tendsto (reach P y e u T) atTop atTop

theorem ArcBand.wing (d : Radial.Selected P Y W y i f v σ q u)
    (p : Ray.center<T) (h : T<endTime) (a : Tendsto (stars N) atTop atTop)
    (b : Tendsto (fun n => Wave.target (N n)/(D*(P n).A)^2) atTop (𝓝 (2*Radial.massStar)))
    (j : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1) :
    ∃ S, Wing P y e u σ S T N := by
  obtain ⟨M,H,S,m,g,w,r⟩ := ArcBand.flows d (cpos.trans p) h a j
  exact ⟨S,approach b d p h (r.port d),⟨M,H,m,g,w,r⟩,ArcBand.long d (cpos.trans p)⟩

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ArcBand.full
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ArcBand.lit
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ArcBand.long
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Clear.speed
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.fast_factor
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.fast
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ArcBand.wing
