import Migration.Density.Cubic
import Migration.Density.Volterra

/-! Solving the three coupled equations for arbitrary centre data. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

abbrev Triple := ℂ × ℂ × ℂ
abbrev Values := ℂ × Triple

namespace Chart

variable (w : Chart)

def input (l : ℂ) (U : ℝ → Triple) (x : ℝ) :=
  ((U x).2.2 + l*w.J x)/wm w.d x

def ratio (l : ℂ) (U : ℝ → Triple) := Cubic.lift (w.input l U)

def fields (l a : ℂ) (U : ℝ → Triple) (x : ℝ) : Triple :=
  ((U x).2.1,
   2*w.d*w.ratio l U x+l*w.G x-(w.om+1)*(U x).1,
   w.om*(wm w.d x*(a+si x*w.ratio l U x)+2*w.d*co x*(U x).2.1+l*w.P x))

theorem cin (l : ℂ) {U : ℝ → Triple} (c : Continuous U) : Continuous (w.input l U) :=
  (c.snd.snd.add (continuous_const.mul w.cj)).div w.cm w.nz

theorem cr (l : ℂ) {U : ℝ → Triple} (c : Continuous U) : Continuous (w.ratio l U) :=
  Cubic.clift (w.cin l c)

theorem cf (l a : ℂ) {U : ℝ → Triple} (c : Continuous U) : Continuous (w.fields l a U) := by
  have h := w.cr l c
  have s : Continuous si := Complex.continuous_ofReal.comp Real.continuous_sin
  have b : Continuous co := Complex.continuous_ofReal.comp Real.continuous_cos
  exact c.snd.fst.prodMk
    ((((continuous_const.mul h).add (continuous_const.mul w.cg)).sub
      (continuous_const.mul c.fst)).prodMk
    (continuous_const.mul (((w.cm.mul (continuous_const.add (s.mul h))).add
      ((continuous_const.mul b).mul c.snd.fst)).add (continuous_const.mul w.cp))))

theorem compare {u v : Triple} {D : ℝ} (h : ‖u-v‖≤D) :
    ‖u.1-v.1‖≤D ∧ ‖u.2.1-v.2.1‖≤D ∧ ‖u.2.2-v.2.2‖≤D := by
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] using h

theorem bound_r (l : ℂ) {U V : ℝ → Triple} (c : Continuous U)
    (e : Continuous V) {D x : ℝ} (p : 0≤D)
    (s : ∀ t, |t|≤|x| → ‖U t-V t‖≤D) :
    ‖w.ratio l U x-w.ratio l V x‖≤8*(D/w.d^2) := by
  have hd := w.positive
  apply Cubic.lip (w.cin l c) (w.cin l e) (by positivity)
  intro t h
  rw [input,input,←sub_div,add_sub_add_right_eq_sub,norm_div]
  exact (div_le_div_of_nonneg_right (compare (s t h)).2.2 (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left p (sq_pos_of_pos hd) (w.norm_m t).1)

end Chart

end

section

namespace Chart
open Real

variable (w : Chart)
def bound := 8/w.d^2
def speed := 1+(w.bound+‖w.om+1‖)+‖w.om‖*(w.bound+1)

theorem pb : 0<w.bound := by
  unfold bound
  have := w.positive
  positivity

theorem ps : 0<w.speed := by
  unfold speed
  have := w.pb
  positivity

theorem dsmall : ‖2*(w.d:ℂ)‖≤1 := by
  rw [norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,abs_of_pos w.positive]
  linarith [w.thin]

theorem norm_one (a b : ℂ) (h : ‖a‖≤1) : ‖a*b‖≤‖b‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem field_z {x : ℝ} {U V : ℝ → Triple} {D : ℝ} {l a : ℂ}
    (b : ‖w.ratio l U x-w.ratio l V x‖ ≤ w.bound*D)
    (h : ‖U x-V x‖≤D) :
    ‖(w.fields l a U x).2.1-(w.fields l a V x).2.1‖ ≤ (w.bound+‖w.om+1‖)*D := by
  have eq : (w.fields l a U x).2.1-(w.fields l a V x).2.1 =
      2*w.d*(w.ratio l U x-w.ratio l V x)-(w.om+1)*((U x).1-(V x).1) := by
    dsimp [fields]
    ring
  rw [eq,add_mul w.bound]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_one _ _ w.dsmall).trans b) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (compare h).1 (norm_nonneg _)

theorem field_i {x : ℝ} {U V : ℝ → Triple} {D : ℝ} {l a : ℂ}
    (b : ‖w.ratio l U x-w.ratio l V x‖ ≤ w.bound*D)
    (h : ‖U x-V x‖≤D) :
    ‖(w.fields l a U x).2.2-(w.fields l a V x).2.2‖ ≤ ‖w.om‖*(w.bound+1)*D := by
  have eq : (w.fields l a U x).2.2-(w.fields l a V x).2.2 =
      w.om*(wm w.d x*(si x*(w.ratio l U x-w.ratio l V x))+
      2*w.d*co x*((U x).2.1-(V x).2.1)) := by
    dsimp [fields]
    ring
  have hs : ‖si x‖≤1 := by rw [si,Complex.norm_real,Real.norm_eq_abs]; exact abs_sin_le_one x
  have hc : ‖co x‖≤1 := by rw [co,Complex.norm_real,Real.norm_eq_abs]; exact abs_cos_le_one x
  rw [eq,norm_mul,mul_assoc ‖w.om‖,add_mul,one_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  exact add_le_add ((norm_one _ _ (w.norm_m x).2).trans ((norm_one _ _ hs).trans b))
    ((norm_one _ _ ((norm_one _ _ w.dsmall).trans hc)).trans (compare h).2.1)

theorem lip (l a : ℂ) {U V : ℝ → Triple} (c : Continuous U)
    (e : Continuous V) {D x : ℝ} (p : 0≤D)
    (s : ∀ t, |t|≤|x| → ‖U t-V t‖≤D) :
    ‖w.fields l a U x-w.fields l a V x‖ ≤ w.speed*D := by
  have b : ‖w.ratio l U x-w.ratio l V x‖ ≤ w.bound*D := by
    refine (w.bound_r l c e p s).trans (le_of_eq ?_)
    unfold bound
    ring
  have h := s x le_rfl
  have t := w.pb
  have B := show 0≤(w.bound+‖w.om+1‖)*D by positivity
  have C := show 0≤‖w.om‖*(w.bound+1)*D by positivity
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff]
  unfold speed
  refine ⟨(compare h).2.1.trans ?_,(w.field_z (a:=a) b h).trans ?_,(w.field_i (a:=a) b h).trans ?_⟩
  all_goals linarith

end Chart

end

section

open Real

/-- A solution on the two half-intervals. All functions are defined on
the line for convenience. Only the equations on the central interval
are required. The endpoints have two-sided derivatives. -/
structure Piece (w : Chart) (l : ℂ) where
  a : ℂ
  y : ℝ → ℂ
  z : ℝ → ℂ
  I : ℝ → ℂ
  b : ℝ → ℂ
  r : ℝ → ℂ
  cy : Continuous y
  cz : Continuous z
  ci : Continuous I
  cb : Continuous b
  cr : Continuous r
  trace : ∀ x, b x=a+si x*r x
  dy : ∀ x, |x|≤π/2 → HasDerivAt y (z x) x
  dz : ∀ x, |x|≤π/2 → HasDerivAt z (2*w.d*r x+l*w.G x-(w.om+1)*y x) x
  db : ∀ x, |x|≤π/2 → HasDerivAt b ((I x+l*w.J x)/wm w.d x-2*co x*r x) x
  di : ∀ x, |x|≤π/2 → HasDerivAt I
    (w.om*(wm w.d x*b x+2*w.d*co x*z x+l*w.P x)) x

namespace Piece
variable {w : Chart} {l : ℂ}

def origin (f : Piece w l) : Values := (f.a, f.y 0, f.z 0, f.I 0)

def edge (f : Piece w l) : Values :=
  (f.z (-(π/2)), f.z (π/2), f.I (-(π/2)), f.I (π/2))

end Piece

namespace Chart
variable (w : Chart)

def problem (l a : ℂ) : Volterra.Problem Triple where
  L := π/2
  K := w.speed
  F := w.fields l a
  l := pi_div_two_pos
  k := w.ps.le
  cont := fun _ c => w.cf l a c
  lip := fun {_U _V} c e {_x _D} _ p h => w.lip l a c e p h

theorem solve_piece (l : ℂ) (p : Values) : ∃ f : Piece w l, f.origin=p := by
  obtain ⟨U,c,h,d⟩ := (w.problem l p.1).exists_solution p.2
  have ds (x : ℝ) (hx : |x|≤π/2) : HasDerivAt U (w.fields l p.1 U x) x := d x hx
  have cr := w.cr l c
  have cs : Continuous si := Complex.continuous_ofReal.comp continuous_sin
  let f : Piece w l := {
    a:=p.1
    y:=fun x => (U x).1
    z:=fun x => (U x).2.1
    I:=fun x => (U x).2.2
    b:=fun x => p.1+si x*w.ratio l U x
    r:=w.ratio l U
    cy:=c.fst
    cz:=c.snd.fst
    ci:=c.snd.snd
    cb:=continuous_const.add (cs.mul cr)
    cr:=cr
    trace:=fun x => rfl
    dy:=fun x hx => (ds x hx).fst
    dz:=fun x hx => (ds x hx).snd.fst
    db:=fun x hx => (Cubic.differentiated (w.cin l c) x hx).const_add p.1
    di:=fun x hx => (ds x hx).snd.snd }
  refine ⟨f,?_⟩
  change (p.1,(U 0).1,(U 0).2.1,(U 0).2.2)=p
  rw [h]
end Chart

end

end MigrationGeometry.Density
