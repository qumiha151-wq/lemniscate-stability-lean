import Migration.Carrier.Release.CompactifiedClock

/-! # Rotation and quartic time dilation of the localized departure -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

theorem shift_derivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E} {F₀ : E → F}
    (h : Function.Periodic F₀ v) : Function.Periodic (fderiv ℝ F₀) v := by
  intro z
  rw [← fderiv_comp_add_right,show (fun u => F₀ (u+v)) = F₀ from funext h]

theorem shift_quotient {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : P} {G : ℝ × P → E}
    (h : Function.Periodic G (0,v)) : Function.Periodic (Segment.quotient G) (0,v) := by
  intro z
  simp only [Segment.quotient,Evolution.unitAvg_interval]
  apply intervalIntegral.integral_congr
  intro t _
  have a := shift_derivative h (t*z.1,z.2)
  simp only [Prod.mk_add_mk,add_zero] at a
  simp only [Segment.radial,Prod.fst_add,Prod.snd_add,add_zero,a]

theorem shape_shift : Function.Periodic D.shape (0,2*π) := by
  apply shift_quotient
  apply shift_quotient
  intro z
  rw [show z+(0,2*π) = (z.1,z.2+2*π) by exact Prod.ext (add_zero _) rfl]
  exact profile_period D.D D.j D.X (z.1^2) D.negative D.δ z.2

theorem core_shift (r z c x : ℝ) :
    core D (r,z,c,x+2*π) = core D (r,z,c,x) := by
  have h (a : ℝ) : D.shape (a,x+2*π) = D.shape (a,x) := by
    simpa using shape_shift D (a,x)
  simp only [core,h]

end

/-! ## Six parameters for a localized cell and its physical derivatives -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

abbrev Controls := ℝ × ℝ × ℝ × ℝ
abbrev Room := Controls × ℝ × ℝ

def fastPeriod : Room := (0,0,2*π)
def slowPeriod : Room := (0,2*π,0)

def block (J : Set ℝ) (δ : ℝ) : Set Controls :=
  Icc (-δ) δ ×ˢ (Icc (-(1/4:ℝ)) (1/4) ×ˢ (Icc (0:ℝ) 1 ×ˢ J))

theorem block_compact (c : IsCompact J) (δ : ℝ) : IsCompact (block J δ) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod c))

structure Pattern {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (δ : ℝ) (F : Room → E) : Prop where
  reg : ∀ q : Room, q.1 ∈ block J δ → ContDiffAt ℝ ∞ F q
  fast : Function.Periodic F fastPeriod
  slow : Function.Periodic F slowPeriod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Room → E}

theorem Pattern.derivative (h : Pattern J δ G) : Pattern J δ (fderiv ℝ G) :=
  ⟨fun q p => (h.reg q p).fderiv_right (m:=∞) (by simp),
    shift_derivative h.fast,shift_derivative h.slow⟩

theorem Pattern.family {F : Room → ℂ} (h : Pattern J δ F) :
    Family (block J δ) F := by
  refine ⟨fun p u y x => h.reg (p,y,x) u,?_,?_⟩
  · intro p _ y x
    simpa [slowPeriod] using h.slow (p,y,x)
  intro p _ y x
  simpa [fastPeriod] using h.fast (p,y,x)

theorem Pattern.fast_eq (h : Pattern J δ G) (p : Controls) (y x : ℝ) :
    G (p,y,x+2*π) = G (p,y,x) := by simpa [fastPeriod] using h.fast (p,y,x)

theorem Pattern.slow_eq (h : Pattern J δ G) (p : Controls) (y x : ℝ) :
    G (p,y+2*π,x) = G (p,y,x) := by simpa [slowPeriod] using h.slow (p,y,x)

end

/-! ## Smooth rotation and time dilation by the slow tangent -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable (q : Room) (m : q.1 ∈ block J δ) {ζ : ℂ}

def speedScale (ζ : ℂ) := ((Complex.normSq ζ)^2)⁻¹

theorem speedScale_eq (ζ : ℂ) : speedScale ζ = (‖ζ‖^4)⁻¹ := by
  rw [speedScale,Complex.normSq_eq_norm_sq,← pow_mul]

theorem speedScale_pos (p : ζ ≠ 0) : 0 < speedScale ζ :=
  inv_pos.mpr (sq_pos_of_pos (Complex.normSq_pos.mpr p))

theorem speedScale_smooth (p : ζ ≠ 0) : ContDiffAt ℝ ∞ speedScale ζ := by
  have h : ContDiffAt ℝ ∞ Complex.normSq ζ := by
    rw [show (⇑Complex.normSq) = (fun z => z.re*z.re + z.im*z.im) from
      funext Complex.normSq_apply]
    have r := Complex.reCLM.contDiff (n:=∞) |>.contDiffAt (x:=ζ)
    have i := Complex.imCLM.contDiff (n:=∞) |>.contDiffAt (x:=ζ)
    exact (r.mul r).add (i.mul i)
  exact (h.pow 2).inv (pow_ne_zero _ (Complex.normSq_pos.mpr p).ne')

def axis (Y : ℝ → ℝ → ℂ) (q : Room) := da Y q.1.2.2.2 q.2.1

def height (D : Branch) (Y : ℝ → ℝ → ℂ) (q : Room) :=
  axis Y q * N q.2.2 *
    (core D (q.1.2.1,q.1.2.2.1,speedScale (axis Y q),q.2.2):ℂ)

include d m

theorem axis_ne : axis Y q ≠ 0 := d.regular _ m.2.2.2 _

theorem axis_smooth : ContDiffAt ℝ ∞ (axis Y) q :=
  (da_smooth (d.smooth _ m.2.2.2 q.2.1)).comp
    (f:=fun u : Room => (u.1.2.2.2,u.2.1)) q
      (contDiffAt_fst.snd.snd.snd.prodMk contDiffAt_snd.fst)

theorem height_smooth : ContDiffAt ℝ ∞ (height D Y) q := by
  have a := axis_smooth d q m
  have b := (speedScale_smooth (axis_ne d q m)).comp q a
  have c := core_smooth D q.2.2 (abs_le.mpr m.2.1) m.2.2.1
    (speedScale_pos (axis_ne d q m))
  have h : ContDiffAt ℝ ∞ (fun u : Room => N u.2.2) q :=
    contDiffAt_const.mul (T_smooth.contDiffAt.comp q contDiffAt_snd.snd)
  have u := c.comp q (contDiffAt_fst.snd.fst.prodMk
    (contDiffAt_fst.snd.snd.fst.prodMk (b.prodMk contDiffAt_snd.snd)))
  exact (a.mul h).mul (castC u)

end

/-! ## Periodic physical height on the compact block of slow variables -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

include d w in
theorem height_pattern (δ : ℝ) : Pattern J δ (height D Y) := by
  refine ⟨height_smooth D d,?_,?_⟩
  · rintro ⟨p,y,x⟩
    simp [height,axis,fastPeriod,core_shift,N,T_period x]
  rintro ⟨p,y,x⟩
  simp [height,axis,slowPeriod,w.spatial p.2.2.2 y]

def node (e r t x : ℝ) : Room := ((e,r,window t,slowTime e t),e*x,x)
def coeffTime (r t : ℝ) := ((r^2*window t^2:ℝ):ℂ)

def trace (e r : ℝ) (F : Room → ℂ) (t x : ℝ) := coeffTime r t * F (node e r t x)
def release (D : Branch) (Y : ℝ → ℝ → ℂ) (e r : ℝ) := trace e r (height D Y)

theorem in_block (s : |r| ≤ 1/4) (u : e ∈ Icc (-δ) δ) (v : t ≤ 0)
    (b : slowTime e t ∈ J) (x : ℝ) : (node e r t x).1 ∈ block J δ :=
  ⟨u,abs_le.mp s,⟨(window_pos v).le,window_le v⟩,b⟩

include d in
theorem release_value (s : |r| ≤ 1/4) (v : t ≤ 0) (b : slowTime e t ∈ J) (x : ℝ) :
    let ζ := da Y (slowTime e t) (e*x)
    release D Y e r t x =
      ζ * N x * (D.displacement r ((‖ζ‖^4)⁻¹*t) x : ℂ) := by
  intro ζ
  have k : ζ ≠ 0 := d.regular _ b _
  rw [← speedScale_eq,core_past D x s (speedScale_pos k) v]
  change coeffTime r t * (ζ * N x * (core D (r,window t,speedScale ζ,x):ℂ)) = _
  unfold coeffTime
  push_cast
  ring

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.shift_quotient
#print axioms MigrationGeometry.Carrier.Release.shape_shift
#print axioms MigrationGeometry.Carrier.Release.Pattern.family
#print axioms MigrationGeometry.Carrier.Release.height_smooth
#print axioms MigrationGeometry.Carrier.Release.height_pattern
#print axioms MigrationGeometry.Carrier.Release.release_value
