import SolitonClassification.Excess.PrimitiveWindow

/-! # The physical jet and central zeros on the return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

/-- The third coordinate is minus the signed normal load. -/
def jet (p : Profile) := data (p.c.centeredSupportProfile p.law)

theorem jet_solves (p : Profile) : Solves (driven p.a p.b) (jet p) := data_ode _

theorem jet_eq (p : Profile) (x : ℝ) :
    jet p x= ![p.c.k x,p.c.v x,-p.orbit.F x,p.orbit.G x] := rfl

theorem physical_load (p : Profile) (s : ℝ) :
    loadVector (jet p s)=p.D*p.X s*conj (p.T s) := by
  have x : p.arcAt ((s-p.o)/p.A)=s := by
    rw [Profile.arcAt,mul_div_cancel₀ _ p.Ap.ne'];ring
  have h := p.physical_load ((s-p.o)/p.A)
  change (↑(p.orbit.G (p.arcAt _)/p.A:ℝ):ℂ)-↑(p.c.force (p.arcAt _)/p.A:ℝ)*Complex.I=
    p.D*(p.X (p.arcAt _)/p.A)*conj (p.T (p.arcAt _)) at h
  rw [x,Complex.ofReal_div,Complex.ofReal_div] at h
  change (p.orbit.G s:ℂ)+↑(-p.orbit.F s)*Complex.I=_
  rw [p.orbit_force,Complex.ofReal_neg]
  have k := Complex.ofReal_ne_zero.mpr p.Ap.ne'
  field_simp at h
  linear_combination h

theorem load_size (p : Profile) (x : ℝ) :
    ‖loadVector (jet p x)‖=‖p.D‖*‖p.X x‖ := by
  rw [physical_load,norm_mul,RCLike.norm_conj,tangent_unit,mul_one,norm_mul]

theorem jet_shift (p : Profile) (s t : ℝ) :
    jet p (s+t)=travel p.a p.b (jet p s) t := Spiral.shift (jet_solves _) _ _

theorem jet_periodic (p : Profile) : Function.Periodic (jet p) p.c.period := by
  intro x
  have b : Function.Periodic p.orbit.G p.c.period := p.orbit.pG
  have a : Function.Periodic p.orbit.F p.c.period := p.orbit.pF
  rw [jet_eq,jet_eq,b _,a _,p.c.periodic_k _,p.c.periodic_v _]

end

/-! ## The tangential load has opposite signs at the two radial cuts -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

def core (p : Profile) := Icc (head p) (tail p)
def Mark (p : Profile) (x : ℝ) := x ∈ core p ∧ p.orbit.G x=0

theorem radial_sign (h : Short P Y W) (i : e^2=1) :
    ∀ᶠ n in atTop, 0<e*(P n).orbit.G (startTime (P n) e) := by
  let s := -(ρ/2)
  have w : s∈Ico (-(ρ/2)) 0 := ⟨le_rfl,neg_lt_zero.mpr (_root_.half_pos ρ_pos)⟩
  have k := (h.front i).straight (f:=fun _ => s) w tendsto_const_nhds
  have g := (continuous_apply 3).continuousAt.tendsto.comp k
  have b : 0<1+s := by unfold s ρ;norm_num
  filter_upwards [g.eventually_const_lt b] with n l
  let p := P n
  change 0 < (e*unit p)^3*p.orbit.G (startTime p e) at l
  rw [signed_cube i,div_mul_eq_mul_div] at l
  exact (div_pos_iff_of_pos_right (mul_pos D_pos p.Ap)).mp l

theorem opposite_signs (h : Short P Y W) :
    ∀ᶠ n in atTop, (P n).orbit.G (head (P n))<0 ∧ 0<(P n).orbit.G (tail (P n)) := by
  filter_upwards [radial_sign h (e:= -1) (by norm_num),radial_sign h (e:=1) (by norm_num)]
    with n a b
  rw [neg_one_mul,neg_pos] at a
  rw [one_mul] at b
  have l : Function.Periodic (P n).orbit.G (P n).c.period := (P n).orbit.pG
  rw [tail,l]
  exact ⟨a,b⟩

theorem exists_mark (g : Vanishing P) (h : Short P Y W) :
    ∀ᶠ n in atTop, ∃ x, Mark (P n) x := by
  filter_upwards [ordered g,opposite_signs h] with n a b
  have c : Continuous (P n).orbit.G :=
    continuous_iff_continuousAt.mpr fun s => ((P n).orbit.dG s).continuousAt
  exact intermediate_value_Icc a c.continuousOn ⟨b.1.le,b.2.le⟩

end

/-! ## No escape of a zero of the tangential load in the interior return -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

structure MarkedReturn (P : ℕ → Profile) (Y W : ℝ → ℂ) (y : ℕ → ℝ) : Prop where
  small : Vanishing P
  short : Short P Y W
  mark : ∀ n, Mark (P n) (y n)

namespace MarkedReturn
variable (g : MarkedReturn P Y W y)
include g

theorem sub (h : Tendsto φ atTop atTop) : MarkedReturn (P ∘ φ) Y W (y ∘ φ) :=
  ⟨g.small.sub h,g.short.sub h,fun n => g.mark (φ n)⟩

theorem test : Test P y (-W 0) Winding.span :=
  test_of_loss span_pos (fun n => inward_norm (P n)) (g.short.conv.value 0).neg
    g.short.conv.gen (window_loss g.small (fun n => (g.mark n).1))

theorem centered_load (n : ℕ) :
    ‖(P n).D‖*‖(Local.field P y n).Y 0‖ = |(Local.field P y n).F 0| := by
  let p := P n
  let x := y n
  have a := (g.mark n).2
  have b := load_size p x
  change ‖(p.orbit.G x:ℂ)+↑(-p.orbit.F x)*Complex.I‖=_ at b
  change p.orbit.G x=0 at a
  rw [a,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_neg,p.orbit_force] at b
  change ‖p.D‖*‖(inspect p x).Y 0‖=|p.c.force (spot x (width p x) 0)/width p x|
  rw [size,spot,mul_zero,add_zero,abs_div,abs_of_pos (pos p x),←mul_div_assoc,b]

theorem impossible {Y' W' : ℝ → ℂ} (v : Convergence (Local.field P y) Y' W') : False := by
  have f := g.test
  have m := g.short.conv.gen.norm.mul (v.point 0).norm
  rw [f.full v,norm_one,mul_one] at m
  have k := ((f.no_force v (f.vanish v)).comp (at_focus 0)).abs
  simp only [Function.comp_def,abs_zero] at k
  exact one_ne_zero (tendsto_nhds_unique (m.congr fun n => g.centered_load n) k)

end MarkedReturn

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.physical_load
#print axioms ClosedSimilarity.Limits.NearMinimum.jet_shift
#print axioms ClosedSimilarity.Limits.NearMinimum.jet_periodic
#print axioms ClosedSimilarity.Limits.NearMinimum.radial_sign
#print axioms ClosedSimilarity.Limits.NearMinimum.exists_mark
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.test
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.impossible
