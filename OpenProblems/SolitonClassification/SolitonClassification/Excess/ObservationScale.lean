import SolitonClassification.Excess.ReturnIntegral
import SolitonClassification.Limits.LocalStress

/-! # Local rescaling at moving centers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

def spot (x R s : ℝ) := x+R*s

theorem spot_d (x R t : ℝ) : HasDerivAt (spot x R) R t :=
  (hasDerivAt_const_mul R).const_add x

section
variable (p : Profile) (x R : ℝ) (hR : 0<R)
def view : Motion where
  h := R^2
  hp := sq_pos_of_pos hR
  D := p.D
  Y t := p.X (spot x R t)/R
  T t := p.T (spot x R t)
  K t := p.c.k (spot x R t)/R
  J t := p.c.v (spot x R t)/R^2
  F t := p.c.force (spot x R t)/R
  unit t := p.c.lowBendingCurve.tangent_unit _
  dY t := by
    apply (((p.c.lowBendingCurve.curve_deriv _).scomp t (spot_d x R t)).div_const (R:ℂ)).congr_deriv
    rw [Complex.real_smul,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
    rfl
  dT t := by
    apply ((p.c.lowBendingCurve.tangent_deriv _).scomp t (spot_d x R t)).congr_deriv
    rw [Complex.ofReal_pow,Complex.ofReal_div,Complex.real_smul]
    change (R:ℂ)*((p.c.k (spot x R t):ℂ)*(Complex.I*p.T (spot x R t)))=_
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  dK t := by
    apply (((p.c.dk _).comp t (spot_d x R t)).div_const R).congr_deriv
    field_simp [hR]
  dJ t := by
    apply (((p.c.dv _).comp t (spot_d x R t)).div_const (R^2)).congr_deriv
    rw [ClosedUnitFrenetCurve.force]
    field_simp [hR]
    ring
  project t := by
    rw [Complex.ofReal_div,div_mul_eq_mul_div,div_mul_eq_mul_div,p.projection,
      ←mul_div_assoc,map_div₀,Complex.conj_ofReal]
    ring

theorem weight (t : ℝ) : (view p x R hR).w t=stress p.c (spot x R t)/R^2 := by
  apply (sq_eq_sq₀ ((view p x R hR).w_nn _) (show 0 ≤ stress p.c (spot x R t)/R^2
    from div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).mp
  rw [(view p x R hR).w_sq,div_pow (stress p.c _),Decay.stress_sq]
  dsimp only [view,Decay.S]
  field_simp [hR]


theorem load (t : ℝ) :
    p.loadAt (spot x R t)=R*‖(view p x R hR).D*(view p x R hR).Y t‖ := by
  change _=R*‖p.D*(p.X (spot x R t)/R)‖
  rw [←mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    mul_div_cancel₀ _ hR.ne']
  rfl

theorem position (t : ℝ) :
    ‖(view p x R hR).Y t‖=‖p.X (spot x R t)‖/R := by
  change ‖p.X _/(R:ℂ)‖=_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

end

end Local

end

/-! ## A common normalization for bounded and escaping centers -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

def width (p : Profile) (x : ℝ) := max 1 (max ‖p.X x‖ (√(stress p.c x)))
theorem one_le (p : Profile) (x : ℝ) : 1≤width p x := le_max_left _ _
theorem pos (p : Profile) (x : ℝ) : 0<width p x := zero_lt_one.trans_le (one_le _ _)
def inspect (p : Profile) (x : ℝ) := view p x (width p x) (pos p x)

theorem size (p : Profile) (x : ℝ) : ‖(inspect p x).Y 0‖=‖p.X x‖/width p x := by
  rw [inspect,position,spot,mul_zero,add_zero]

theorem stress_zero (p : Profile) (x : ℝ) : (inspect p x).w 0=stress p.c x/width p x^2 := by
  rw [inspect,weight,spot,mul_zero,add_zero]

theorem speed_zero (p : Profile) (x : ℝ) : (inspect p x).T 0=p.T x := by
  change p.T (spot x _ 0)=_
  rw [spot,mul_zero,add_zero]

theorem start (p : Profile) (x : ℝ) (v : ‖p.D‖≤2) : Spiral.Start (inspect p x) := by
  have h := pos p x
  have a : max ‖p.X x‖ (√(stress p.c x))≤width p x := le_max_right _ _
  refine ⟨v,?_,?_⟩
  · rw [size]
    exact (div_le_one h).mpr ((le_max_left _ _).trans a) |>.trans one_le_two
  · change (inspect p x).w 0≤_
    rw [stress_zero]
    have k := (Real.sqrt_le_iff.mp ((le_max_right _ _).trans a)).2
    exact ((div_le_one (sq_pos_of_pos h)).mpr k).trans one_le_two

theorem either (h : 1<width p x) : ‖(inspect p x).Y 0‖=1 ∨ (inspect p x).w 0=1 := by
  have v := pos p x
  rw [size,stress_zero,div_eq_iff v.ne',div_eq_iff (pow_ne_zero 2 v.ne'),one_mul,one_mul]
  have g : width p x=max ‖p.X x‖ (√(stress p.c x)) :=
    max_eq_right (le_of_not_gt fun k => h.ne (max_eq_left k.le).symm)
  rw [g]
  rcases le_total ‖p.X x‖ (√(stress p.c x)) with t|t
  · rw [max_eq_right t,Real.sq_sqrt (show 0≤stress p.c x from Real.sqrt_nonneg _)]
    exact Or.inr rfl
  · exact Or.inl (max_eq_left t).symm

def room := |Profile.radiusBound|+1
theorem room_large : 1≤room := le_add_of_nonneg_left (abs_nonneg _)
theorem room_pos : 0<room := zero_lt_one.trans_le room_large

theorem width_le (u : 1≤p.A) (x : ℝ) : width p x≤room*p.A := by
  have y := p.position_bound ((x-p.o)/p.A)
  change ‖p.X (p.o+p.A*((x-p.o)/p.A))/(p.A:ℂ)‖≤_ at y
  rw [mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p.Ap,div_le_iff₀ p.Ap] at y
  have g := le_mul_of_one_le_left p.Ap.le room_large
  refine max_le (u.trans g) (max_le (y.trans ?_) ((Real.sqrt_le_sqrt (p.peak x)).trans g))
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    p.Ap.le
end Local

end

/-! ## One bound for all scaled displacements in both directions -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

theorem deviation_of_waste (p : Profile) (g : ‖E‖=1)
    (l : s≤t) (m : t-s≤R*δ) :
    ‖p.X t-p.X s-↑(t-s)*E‖^2 ≤ 2*R*δ*waste p E s t :=
  (projection_sq p g l).trans
    (mul_le_mul_of_nonneg_right (by linarith only [m]) (waste_nn p g l))

def widthLoss (p : Profile) (x δ : ℝ) (E : ℂ) :=
  waste p E (x-width p x*δ) (x+width p x*δ)

theorem move (p : Profile) (x : ℝ) (g : ‖E‖=1) (h : |t|≤δ) :
    ‖(inspect p x).Y t-(inspect p x).Y 0-(t:ℂ)*E‖^2 ≤ 2*δ*widthLoss p x δ E := by
  let R := width p x
  let y := x+R*t
  have i : 0<R := pos _ _
  have v := (abs_nonneg _).trans h
  have a : x-R*δ≤y := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 i.le]
  have b : y≤x+R*δ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mp h).2 i.le)
  have c := mul_nonneg i.le v
  have k : ‖p.X y-p.X x-↑(y-x)*E‖^2≤2*R*δ*widthLoss p x δ E := by
    unfold widthLoss
    rcases le_total x y with z|z
    · exact (deviation_of_waste p g z (by linarith only [b] : y-x≤R*δ)).trans
        (mul_le_mul_of_nonneg_left (waste_mono p g (sub_le_self _ c) b) (by positivity))
    rw [show p.X y-p.X x-↑(y-x)*E= -(p.X x-p.X y-↑(x-y)*E) by push_cast;ring,norm_neg]
    exact (deviation_of_waste p g z (by linarith only [a] : x-y≤R*δ)).trans
      (mul_le_mul_of_nonneg_left (waste_mono p g a (le_add_of_nonneg_right c)) (by positivity))
  have e : (inspect p x).Y t-(inspect p x).Y 0-(t:ℂ)*E=
      (p.X y-p.X x-↑(y-x)*E)/(R:ℂ) := by
    change p.X y/↑R-p.X (x+R*0)/↑R-↑t*E=_
    rw [mul_zero,add_zero,show y-x=R*t by unfold y;ring,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr i.ne']
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos i,div_pow,
    div_le_iff₀ (by positivity)]
  have d : 0≤widthLoss p x δ E :=
    waste_nn p g ((sub_le_self x c).trans (le_add_of_nonneg_right c))
  have z : R≤R^2 := by nlinarith only [show 1≤R from one_le _ _]
  linarith only [k,mul_le_mul_of_nonneg_left z (mul_nonneg v d)]

end Local

end

/-! ## The straight test at an arbitrary moving center -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}

abbrev field (P : ℕ → Profile) (y : ℕ → ℝ) := fun n => inspect (P n) (y n)

/-- Observation about an arbitrary moving point. No assumption is made
on the limit of its physical distance from the similarity center. -/
structure Test (P : ℕ → Profile) (y : ℕ → ℝ) (E : ℂ) (δ : ℝ) : Prop where
  positive : 0<δ
  unit : ‖E‖=1
  gen : Tendsto (fun n => (P n).D) atTop (𝓝 1)
  straight : ∀ t, |t|≤δ →
    Tendsto (fun n => (field P y n).Y t-(field P y n).Y 0) atTop (𝓝 ((t:ℂ)*E))

theorem test_of_loss (a : 0<δ) (b : ∀ n, ‖V n‖=1) (g : Tendsto V atTop (𝓝 E))
    (h : Tendsto (fun n => (P n).D) atTop (𝓝 1))
    (u : Tendsto (fun n => widthLoss (P n) (y n) δ (V n)) atTop (𝓝 0)) :
    Test P y E δ := by
  refine ⟨a,tendsto_nhds_unique g.norm (tendsto_const_nhds.congr fun n => (b n).symm),h,?_⟩
  intro t i
  have k := (u.const_mul (2*δ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at k
  refine tendsto_of_sub_tendsto_zero _ (g.const_mul (t:ℂ)) ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ k
  refine Eventually.of_forall fun n => ?_
  have j := Real.sqrt_le_sqrt (move (P n) (y n) (b n) i)
  rw [Real.sqrt_sq (norm_nonneg _)] at j
  exact j

namespace Test
variable (f : Test P y E δ)
include f

theorem reindex (i : Tendsto φ atTop atTop) : Test (P ∘ φ) (y ∘ φ) E δ :=
  ⟨f.positive,f.unit,f.gen.comp i,fun t j => (f.straight t j).comp i⟩

theorem starts : ∀ᶠ n in atTop, Spiral.Start (field P y n) := by
  have h := f.gen.norm
  rw [norm_one] at h
  exact (h.eventually_lt_const one_lt_two).mono fun _ i => start _ _ i.le

end Test
end Local

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Local.weight
#print axioms ClosedSimilarity.Limits.Excess.Local.load
#print axioms ClosedSimilarity.Limits.Excess.Local.start
#print axioms ClosedSimilarity.Limits.Excess.Local.either
#print axioms ClosedSimilarity.Limits.Excess.Local.width_le
#print axioms ClosedSimilarity.Limits.Excess.Local.move
#print axioms ClosedSimilarity.Limits.Excess.Local.test_of_loss
