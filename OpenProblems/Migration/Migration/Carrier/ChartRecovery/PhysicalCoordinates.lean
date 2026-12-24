import Migration.Carrier.CorrectionEstimates.NonlinearSolver
import Migration.Carrier.Correction.ChartPositivity

/-! # Read the real state and identify every relative quantity on the physical half-line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ChartRecovery

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

def path (s : ℝ → State) : Path := fun t q =>
  { Y := ((s t).val .y q).re
    Yq := ((s t).val .z q).re
    Yqq := ((s t).val .zq q).re
    B := ((s t).val .b q).re
    A := ((s t).val .b 0).re
    r := ((s t).val .r q).re
    U := ((s t).val .current q).re }

theorem real_derivative {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z q) :
    HasDerivAt (fun y => (f y).re) z.re q :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt q h

theorem height_q (s : ℝ → State) (t q : ℝ) :
    HasDerivAt (fun y => (path s t y).Y) (path s t q).Yq q :=
  real_derivative (MovingDensity.dy (s t) q)

theorem slope_q (s : ℝ → State) (t q : ℝ) :
    HasDerivAt (fun y => (path s t y).Yq) (path s t q).Yqq q :=
  real_derivative (MovingDensity.dz (s t) q)

theorem density_q (s : ℝ → State) (t q : ℝ) :
    HasDerivAt (fun y => (path s t y).B) ((s t).val .bq q).re q :=
  real_derivative (MovingDensity.db (s t) q)

theorem current_q (s : ℝ → State) (t q : ℝ) :
    HasDerivAt (fun y => (path s t y).U) ((s t).val .source q).re q :=
  real_derivative (MovingDensity.di (s t) q)

theorem density_trace (s : ℝ → State) (t q : ℝ) :
    (path s t q).B-(path s t q).A=sin q*(path s t q).r := by
  have e := congrArg Complex.re (MovingDensity.state_trace (s t) q)
  simp only [Density.si,Complex.add_re,Complex.re_ofReal_mul] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

theorem slot_period (s : ℝ → State) (t : ℝ) (i : Slot) :
    Function.Periodic (fun q => ((s t).val i q).re) (2*π) :=
  fun q => congrArg Complex.re ((MovingDensity.symmetry_state (s t) i).per q)

theorem quotient_cont (s : ℝ → State) (t : ℝ) : Continuous (fun q => (path s t q).r) :=
  Complex.continuous_re.comp ((s t).val .r).continuous

end

/-! ## Retain both summands of all split coordinates -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

abbrev Pieces := SpectralData.Part → ℝ

def pieces (k : ℕ) (N : ℝ) (x : Solution) (t q : ℝ) : Pieces :=
  fun i => field k N i x t q

structure Coordinates (δ R : ℝ) (f : Pieces) (v : Step) : Prop where
  height : f .height=v.Y
  slope : f .slope=v.Yq
  density : f .density=R*v.B
  turn : f .turn=v.A
  scaled : f .scaled=δ*v.A
  second : R⁻¹*f (.second false)+f (.second true)=v.Yqq
  current : f (.current false)+R*f (.current true)=v.U
  quotient : f (.quotient false)+R*f (.quotient true)=R^2*v.r

theorem coordinates {d : ℝ → ℝ} (h : Records k N d x s) (t q : ℝ) :
    Coordinates (d t) (R (d t) q) (pieces k N x t q) (path s t q) := by
  refine ⟨congrArg Complex.re (h.height t q),congrArg Complex.re (h.slope t q),?_,
    congrArg Complex.re (h.turn t q),?_,?_,?_,?_⟩
  · exact (congrArg Complex.re (h.density t q)).trans (Complex.re_ofReal_mul _ _)
  · exact (congrArg Complex.re (h.scaled t q)).trans (Complex.re_ofReal_mul _ _)
  · have e := congrArg Complex.re (h.second t q)
    rw [Complex.add_re,← Complex.ofReal_inv,Complex.re_ofReal_mul] at e
    exact e
  · have e := congrArg Complex.re (h.current t q)
    rw [Complex.add_re,Complex.re_ofReal_mul] at e
    exact e
  · have e := congrArg Complex.re (h.quotient t q)
    rw [Complex.add_re,Complex.re_ofReal_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul] at e
    exact e

end

/-! ## Past matching of the extended profiles, including weighted residuals -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

def spanR (u : Site) := |u.s|+u.d

/-- The cutoff agrees with reciprocal sine wherever a pulse term is present.
The second alternative includes the turning points. -/
def Support (u : Site) (a : ℝ) : Prop :=
  u.s*a=1 ∨ u.b=0 ∧ u.z=0 ∧ u.zq=0 ∧ u.I=0 ∧ u.P=0

structure Matches (p : Background) (N : ℝ) (m : SlowHeat.Band) (t q : ℝ) (u : Site) : Prop where
  eps : p.eps N m t q=u.ε
  cut : Support u (p.cut N m t q)
  height : p.y N m t q=u.y
  slope : p.z N m t q=u.z
  bend : p.zq N m t q=u.zq
  density : p.b N m t q=u.b
  w : p.w N m t q=u.w
  L : p.L N m t q=u.L
  Lq : p.Lq N m t q=u.Lq
  Z : p.Z N m t q=u.Z
  bw : p.bw N m t q=u.b/u.ε
  zw : p.zw N m t q=u.z/u.ε
  iw : p.iw N m t q=u.I/u.ε
  ew : p.ew N m t q=u.E/u.ε
  pw : p.pw N m t q=u.P/u.ε
  endw : p.endw N m t q=(u.L-u.Z)/u.ε

structure AtPoint (p : Background) (J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) (t q : ℝ) (u : Site)
    : Prop extends Matches p N m t q u where
  sine : sin q=u.s
  cosine : cos q=u.c
  time : depth J κ N m t q=u.d
  square : SlowSource.squareData m J N κ t q=u.slow
  positive : 0<u.d
  mass : 0<u.M
  exp : u.ε≠0
  root : 0<u.D
  power : u.D^2=1+2*u.b

def Extension (A : Setup) (p : Background) : Prop :=
  ∀ t≤0, ∀ q, Matches p A.N A.S t q (A.input t q)

theorem past_depth (A : Setup) (b : t≤0) (q : ℝ) :
    depth A.J A.κ A.N A.S t q=A.d t :=
  A.S.thick_past _ _ _ b

theorem past_square (A : Setup) (b : t≤0) (q : ℝ) :
    SlowSource.squareData A.S A.J A.N A.κ t q=(A.input t q).slow := by
  rw [SlowSource.square_past _ _ _ _ _ b,Site.slow]
  change exp (-t/2) * ((A.input t q).Z^2-((A.input t q).last*(A.input t q).c)^2) =
    _ / exp (t/2)
  rw [neg_div,exp_neg,mul_pow,← div_eq_inv_mul]

theorem Extension.at_point (e : Extension A p) (b : t≤0) (q : ℝ) :
    AtPoint p A.J A.κ A.N A.S t q (A.input t q) :=
  ⟨e t b q,rfl,rfl,past_depth A b q,past_square A b q,A.thickness_pos t,A.mass_pos t q,
    (A.eps t q).ne',(A.metric b q).1,(A.metric b q).2⟩

end

/-! ## Physical radius, cutoff and pulse metric, including the case of vanishing sine -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
include e

theorem span : 0 < spanR u := add_pos_of_nonneg_of_pos (abs_nonneg _) e.positive

theorem width_eq : width J κ N m t q=spanR u := by
  change |sin q|+depth J κ N m t q=_
  rw [e.sine,e.time,spanR]

theorem mass_eq : massWeight J κ N m t q=u.M := by
  change sin q^2 + depth J κ N m t q ^ 2 * cos q ^ 2=_
  rw [e.sine,e.cosine,e.time,Site.M]

theorem cos_eq : relativeCos J κ N m t q=u.d/spanR u*u.c := by
  change depth J κ N m t q/width J κ N m t q*cos q=_
  rw [e.time,e.width_eq,e.cosine]

theorem mask_eq : p.mask N m t q = u.s * p.cut N m t q := by
  change sin q * p.cut N m t q=_
  rw [e.sine]

theorem inv_eq : p.localInv J κ N m t q = p.mask N m t q / spanR u := by
  change p.cut N m t q * (sin q / width J κ N m t q) = _
  rw [e.mask_eq,e.sine,e.width_eq]; ring

theorem cut_eq : p.cut N m t q * u.b = u.b/u.s := by
  rcases e.cut with y|y
  · rw [← inv_eq_of_mul_eq_one_right y,div_eq_inv_mul]
  rw [y.1,mul_zero,zero_div]

theorem mask_b : p.mask N m t q * u.b = u.b := by
  rw [e.mask_eq]
  rcases e.cut with y|y
  · rw [y,one_mul]
  rw [y.1,mul_zero]

theorem mask_z : p.mask N m t q * u.z = u.z := by
  rw [e.mask_eq]
  rcases e.cut with y|y
  · rw [y,one_mul]
  rw [y.2.1,mul_zero]

theorem mask_bend : p.mask N m t q * u.zq = u.zq := by
  rw [e.mask_eq]
  rcases e.cut with y|y
  · rw [y,one_mul]
  rw [y.2.2.1,mul_zero]

theorem slope_shift : p.slopeShift J κ N m t q=(u.z+u.L-u.d*u.c)/spanR u := by
  change p.localInv J κ N m t q * p.z N m t q +
    (width J κ N m t q)⁻¹*(p.L N m t q-depth J κ N m t q*cos q)=_
  rw [e.inv_eq,e.slope,e.width_eq,e.L,e.time,e.cosine]
  rw [div_mul_eq_mul_div,e.mask_z]
  ring

theorem pulse_root : scalarRoot p.b N m t q=u.D-1 := by
  change √(1+2*p.b N m t q)-1=_
  rw [e.density,← e.power,sqrt_sq e.root.le]

theorem pulse_field (x : Solution) : p.pulseRoot N m x t q=u.D-1 := e.pulse_root

end AtPoint

end

/-! ## Recover the physical slope, strain, turn and relative square -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

namespace AtPoint
variable (e : AtPoint p J κ N m t q u)
include e
variable (z : Coordinates u.d (spanR u) (pieces k N x t q) v)
include z

theorem read_density : rawB k J κ N m x t q = v.B := by
  change (width J κ N m t q)⁻¹ * pieces k N x t q .density=_
  rw [e.width_eq,z.density,inv_mul_cancel_left₀ e.span.ne']

theorem read_offset : p.offset k J κ N m x t q = u.offset v := by
  change p.eps N m t q * ((depth J κ N m t q)⁻¹ * pieces k N x t q .scaled)=_
  rw [e.eps,e.time,z.scaled,inv_mul_cancel_left₀ e.positive.ne',Site.offset]

theorem read_strain : p.strain k J κ N m x t q = u.strain v := by
  change p.b N m t q+p.eps N m t q * rawB k J κ N m x t q=_
  rw [e.density,e.eps,e.read_density z,Site.strain]

theorem read_shift : p.displacement k J κ N m x t q=(u.slope v-u.d*u.c)/spanR u := by
  change p.slopeShift J κ N m t q + p.eps N m t q *
    ((width J κ N m t q)⁻¹ * pieces k N x t q .slope)=_
  rw [e.slope_shift,e.eps,e.width_eq,z.slope,Site.slope]
  ring

theorem read_square : p.squareShift k J κ N m x t q=(u.speedSq v-u.M)/spanR u^2 := by
  let U := p.displacement k J κ N m x t q
  change U*U+2*(relativeCos J κ N m t q * U)=_
  dsimp only [U]
  rw [e.read_shift z,e.cos_eq,Site.speedSq,Site.M]
  ring

theorem read_relative : p.relativeSquare k J κ N m x t q = (u.speedSq v-u.M)/u.M := by
  change (width J κ N m t q ^ 2 / massWeight J κ N m t q)*p.squareShift k J κ N m x t q=_
  rw [e.width_eq,e.mass_eq,e.read_square z]
  have i := e.span
  have j := e.mass
  field_simp

theorem read_root : p.expansion k J κ N m x t q=u.metric v-1 := by
  change √(1+2*p.strain k J κ N m x t q)-1=_
  rw [e.read_strain z,Site.metric]

theorem read_average : 1+p.average k J κ N m x t q=(u.metric v+u.D)/2 := by
  change 1 + (1/2:ℝ)*(p.expansion k J κ N m x t q+p.pulseRoot N m x t q)=_
  rw [e.read_root z,e.pulse_field]; ring

theorem read_denominator : 1+p.denominator k J κ N m x t q = u.mass v/u.M := by
  let Y := p.expansion k J κ N m x t q
  let Z := p.relativeSquare k J κ N m x t q
  change 1+(Y+Z+Y*Z)=_
  dsimp only [Y,Z]
  rw [e.read_root z,e.read_relative z,Site.mass]
  have i := e.mass
  field_simp; ring

theorem read_contrast : 1+p.contrast k J κ N m x t q = u.speedRatio v := by
  change 1+((1+p.denominator k J κ N m x t q)⁻¹-1)=_
  rw [add_sub_cancel,e.read_denominator z,inv_div,Site.speedRatio]

end AtPoint

end

end ChartRecovery

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRecovery.height_q
#print axioms MigrationGeometry.Carrier.ChartRecovery.slope_q
#print axioms MigrationGeometry.Carrier.ChartRecovery.density_q
#print axioms MigrationGeometry.Carrier.ChartRecovery.current_q
#print axioms MigrationGeometry.Carrier.ChartRecovery.density_trace
#print axioms MigrationGeometry.Carrier.ChartRecovery.quotient_cont
#print axioms MigrationGeometry.Carrier.ChartRecovery.coordinates
#print axioms MigrationGeometry.Carrier.ChartRecovery.past_depth
#print axioms MigrationGeometry.Carrier.ChartRecovery.past_square
#print axioms MigrationGeometry.Carrier.ChartRecovery.Extension.at_point
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.span
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.slope_shift
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.pulse_root
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.read_density
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.read_offset
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.read_square
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.read_denominator
#print axioms MigrationGeometry.Carrier.ChartRecovery.AtPoint.read_contrast
