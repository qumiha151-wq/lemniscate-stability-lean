import Migration.Carrier.MovingDensity.ParameterOperator

/-! # An isomorphism on the fixed domain for every thin strip and every shifted frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w a b m : ℂ} {s : State} {f : Data}

structure Params (d : ℝ) (w : ℂ) : Prop where
  pos : 0<d
  thin : d≤1/200000000
  shift : w.re=1/2

namespace Params
variable (h : Params d w)

theorem small : Params d w → d≤1/2 := fun h => h.thin.trans (by norm_num)

def chart (f : Data) : Chart :=
  ⟨d,w,f.val .G,f.val .J,f.val .P,h.pos,h.small,h.shift,
    (f.val _).continuous,(f.val _).continuous,(f.val _).continuous⟩

theorem reflection (f : Data) : (h.chart f).Symmetric :=
  ⟨symmetry_data f .G,symmetry_data f .J,symmetry_data f .P⟩

include h

theorem freq_ne : w≠0 := by
  intro e
  have j := h.shift
  simp [e] at j

theorem offset_ne : w+4≠0 := by
  intro e
  have j := congrArg Complex.re e
  norm_num [h.shift] at j

theorem mass_ne (q : ℝ) : wm d q≠0 := by
  have e : 0<mass d q := by
    unfold mass
    have := h.pos
    have r : 0<1-d^2 := by nlinarith [h.small]
    positivity
  rw [←cast_mass]
  exact_mod_cast e.ne'

end Params

theorem angular_weight (a : ℂ) (x : ℝ) :
    si x*si x + a^2*(co x*co x) = (1-a^2)*si x^2 + a^2 := by
  linear_combination a^2 * si_sq x

theorem eqG (h : system d w s=f) (q : ℝ) :
    s.val .zq q = 2*d*s.val .r q + f.val .G q - (w+1)*s.val .y q := by
  have e : rows d ((d:ℂ)^2) w w⁻¹ s .G q = f.val .G q :=
    congrArg (fun z : Data => z.val .G q) h
  rw [rowG] at e
  linear_combination e

theorem eqJ (a : Params d w) (h : system d w s=f) (q : ℝ) :
    s.val .bq q = (s.val .current q+f.val .J q)/wm d q-2*co q*s.val .r q := by
  have e : rows d ((d:ℂ)^2) w w⁻¹ s .J q = f.val .J q :=
    congrArg (fun z : Data => z.val .J q) h
  rw [rowJ,angular_weight] at e
  rw [eq_sub_iff_add_eq,eq_div_iff (a.mass_ne q),wm]
  linear_combination e

theorem eqP (a : Params d w) (h : system d w s=f) (q : ℝ) :
    s.val .source q = w*(wm d q*s.val .b q + 2*d*co q*s.val .z q + f.val .P q) := by
  have e : rows d ((d:ℂ)^2) w w⁻¹ s .P q = f.val .P q :=
    congrArg (fun z : Data => z.val .P q) h
  rw [rowP,angular_weight] at e
  apply mul_left_cancel₀ (inv_ne_zero a.freq_ne)
  rw [inv_mul_cancel_left₀ a.freq_ne,wm]
  linear_combination e

end

/-! ## Use the periodic uniqueness theorem for injectivity of the common-domain operator -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}

theorem state_ext {s t : State}
    (y : (s.val .y : ℝ → ℂ)=t.val .y) (z : (s.val .z : ℝ → ℂ)=t.val .z)
    (b : (s.val .b : ℝ → ℂ)=t.val .b) (r : (s.val .r : ℝ → ℂ)=t.val .r)
    (i : (s.val .current : ℝ → ℂ)=t.val .current) : s=t := by
  apply Subtype.ext
  funext k
  apply BoundedContinuousFunction.ext
  intro x
  cases k
  · exact congrFun y x
  · exact congrFun z x
  · rw [←(dz s x).deriv,←(dz t x).deriv,z]
  · exact congrFun b x
  · rw [←(db s x).deriv,←(db t x).deriv,b]
  · exact congrFun r x
  · exact congrFun i x
  · rw [←(di s x).deriv,←(di t x).deriv,i]

namespace Params
variable (a : Params d w)

def phase (h : system d w s=f) : Phase where
  d := d
  om := w
  a := s.val .b 0
  A := 2*s.val .b 0/(w+4)
  y := s.val .y
  z := s.val .z
  b := s.val .b
  r := s.val .r
  I := s.val .current
  G := f.val .G
  J := f.val .J
  P := f.val .P
  pos := a.pos
  small := a.small
  freq := a.freq_ne
  shift := mul_div_cancel₀ _ a.offset_ne
  trace := state_trace s
  dy := dy s
  dz x := (dz s x).congr_deriv (eqG h x)
  db x := (db s x).congr_deriv (eqJ a h x)
  di x := (di s x).congr_deriv (eqP a h x)

theorem solves (h : system d w s=f) : (a.chart f).Solves (a.phase h) :=
  ⟨rfl,rfl,rfl,rfl,rfl,(symmetry_state s .y).per,(symmetry_state s .z).per,
    (symmetry_state s .b).per,(symmetry_state s .current).per,(s.val .r).continuous⟩

include a in
theorem injective : Function.Injective (system d w) := by
  intro s t e
  have h := (a.solves e).unique (a.solves (s:=t) rfl) a.thin
  exact state_ext (congrArg Phase.y h) (congrArg Phase.z h)
    (congrArg Phase.b h) (congrArg Phase.r h) (congrArg Phase.I h)

end Params

end

/-! ## Lift a periodic solution back into the common domain -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}

theorem parity_deriv {k : ℂ} {v : ℝ → ℂ}
    (h : Parity k v) (c : Differentiable ℝ v) : Parity (-k) (deriv v) := by
  constructor
  · intro x
    rw [←deriv_comp_add_const,show (fun y => v (y+2*π)) = v from funext h.per]
  · intro x
    have e := ((c (π-x)).hasDerivAt.scomp (h:=fun y => π-y) x
      ((hasDerivAt_id' x).const_sub π))
    rw [show v ∘ (fun y => π-y) = (fun y => k*v y) from funext h.flip] at e
    have a := e.unique ((c x).hasDerivAt.const_mul k)
    simpa using congrArg Neg.neg a

def record (u : Phase) : Slot → ℝ → ℂ
  | .y => u.y
  | .z => u.z
  | .zq => deriv u.z
  | .b => u.b
  | .bq => deriv u.b
  | .r => u.r
  | .current => u.I
  | .source => deriv u.I

theorem record_parity (h : Chart.Parities u) (i : Slot) : Parity i.sign (record u i) := by
  obtain ⟨a,b,c,e,f⟩ := h
  cases i
  · exact a
  · exact b
  · simpa [Slot.sign,record] using parity_deriv b (fun x => (u.dz x).differentiableAt)
  · exact c
  · exact parity_deriv c (fun x => (u.db x).differentiableAt)
  · exact f
  · exact e
  · simpa [Slot.sign,record] using parity_deriv e (fun x => (u.di x).differentiableAt)

theorem record_cont (h : c.Solves u) (i : Slot) : Continuous (record u i) := by
  obtain ⟨_,_,g,p,j,o⟩ := h
  have a : Continuous u.y := continuous_iff_continuousAt.mpr fun x => (u.dy x).continuousAt
  have b : Continuous u.z := continuous_iff_continuousAt.mpr fun x => (u.dz x).continuousAt
  have m : Continuous u.b := continuous_iff_continuousAt.mpr fun x => (u.db x).continuousAt
  have t : Continuous u.I := continuous_iff_continuousAt.mpr fun x => (u.di x).continuousAt
  have n : Continuous (wm u.d) := by unfold wm si; fun_prop
  have v : Continuous co := by unfold co; fun_prop
  have r := o.cr
  have := c.cg
  have := c.cj
  have := c.cp
  cases i
  · exact a
  · exact b
  · rw [record,funext fun x => (u.dz x).deriv,g]
    fun_prop
  · exact m
  · rw [record,funext fun x => (u.db x).deriv,j]
    exact ((t.add c.cj).div n u.nz).sub ((continuous_const.mul v).mul r)
  · exact r
  · exact t
  · rw [record,funext fun x => (u.di x).deriv,p]
    fun_prop

theorem of_solution (h : c.Solves u) (p : Chart.Parities u) :
    ∃ s : State, ∀ i, (s.val i : ℝ → ℂ) = record u i := by
  choose B _ hb using fun i => Chart.data_bound (record_parity p i) (record_cont h i)
  let t (i : Slot) : BC := BoundedContinuousFunction.ofNormedAddCommGroup
    (record u i) (record_cont h i) (B i) (hb i)
  have e : u.b 0=u.a := by simpa [si] using u.trace 0
  refine ⟨⟨t,⟨⟨⟨⟨⟨record_parity p,?_⟩,u.dy⟩,?_⟩,?_⟩,?_⟩⟩,fun _ => rfl⟩
  · intro q
    change u.b q = u.b 0 + si q * u.r q
    rw [e,u.trace]
  · exact fun x => (u.dz x).differentiableAt.hasDerivAt
  · exact fun x => (u.db x).differentiableAt.hasDerivAt
  · exact fun x => (u.di x).differentiableAt.hasDerivAt

end

/-! ## Bounded inverse and smooth dependence for all admissible parameters -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
namespace Params
variable (a : Params d w)
include a

theorem surjective : Function.Surjective (system d w) := by
  intro f
  obtain ⟨_,u,h,p,_⟩ := (a.chart f).bounded_inverse (a.reflection f) a.thin
  obtain ⟨s,b⟩ := of_solution h p
  obtain ⟨ed,ew,g,k,j,_⟩ := h
  change u.d=d at ed
  change u.om=w at ew
  change u.G=f.val .G at g
  change u.P=f.val .P at k
  change u.J=f.val .J at j
  refine ⟨s,Subtype.ext ?_⟩
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change rows d ((d:ℂ)^2) w w⁻¹ s i x = f.val i x
  rw [←ed,←ew]
  cases i
  · rw [rowG,b,b,b,record,record,record,(u.dz x).deriv,g]
    ring
  · rw [rowJ,angular_weight,←wm,b,b,b,record,record,record,(u.db x).deriv,
      ←mul_assoc (2:ℂ),sub_add_cancel,mul_div_cancel₀ _ (u.nz x),j]
    ring
  · rw [rowP,angular_weight,←wm,b,b,b,record,record,record,(u.di x).deriv,
      inv_mul_cancel_left₀ u.freq,k]
    ring

theorem invertible : (system d w).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective (system d w)
    (LinearMap.ker_eq_bot.mpr a.injective) (LinearMap.range_eq_top.mpr a.surjective),rfl⟩

theorem right (f : Data) : system d w (inverse d w f)=f := by
  unfold inverse
  obtain ⟨e,h⟩ := a.invertible
  rw [←h,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply f

theorem left (s : State) : inverse d w (system d w s)=s := a.injective (a.right _)

theorem smooth : ContDiffAt ℂ ∞ (Function.uncurry inverse) (d,w) :=
  inverse_smooth a.freq_ne a.invertible

end Params

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.eqG
#print axioms MigrationGeometry.Carrier.MovingDensity.eqJ
#print axioms MigrationGeometry.Carrier.MovingDensity.eqP
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.solves
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.injective
#print axioms MigrationGeometry.Carrier.MovingDensity.of_solution
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.invertible
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.right
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.left
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.smooth
